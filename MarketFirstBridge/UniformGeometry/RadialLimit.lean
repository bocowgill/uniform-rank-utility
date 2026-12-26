/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Rate
public import MarketFirstBridge.UniformGeometry.ReferenceRadial
public import MarketFirstBridge.UniformGeometry.Reduction
public import MarketFirstBridge.TargetFourUniformLaw

/-! # Uniform concentration of the product of the sums of assigned marks -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped ENNReal Topology

/-- A shaped mark event of exponentially small reference probability is absent from
every stable injection with high probability in the ordinary market. -/
theorem tendsto_exists_stable_shaped {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) (hqI : ∀ n, q n ∈ Ioo 0 1)
    {H : (n : ℕ) → Set (ℝ × AssignedPair n)} (hH : ∀ n, MeasurableSet (H n))
    {c C : ℝ} (hc : 0 < c)
    (hprob : ∀ᶠ n in atTop, ((referenceVector n).prod (referenceVector n)).real
      (referenceShape ⁻¹' H n) ≤ C * Real.exp (-c * n)) :
    Tendsto (fun n ↦ (marksProfileMeasure n (n + k n)).real
      {p | ∃ m : Matching n (n + k n),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
        assignedShape (discountedAssigned (q n) (assignedCells m p)) ∈ H n}) atTop (𝓝 0) := by
  have hlimit := (tendsto_referenceFactor_mul_exp hk hq hc).const_mul C
  rw [mul_zero] at hlimit
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hlimit
  filter_upwards [eventually_gt_atTop (0 : ℕ), hprob] with n hn hp
  have h := measure_exists_stable_shaped_le (k := k n) hn (hqI n) (hH n)
  have hfinite : referenceFactor n (k n) (q n) *
      ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H n) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    unfold referenceFactor
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))
  have hr := ENNReal.toReal_mono hfinite h
  rw [ENNReal.toReal_mul] at hr
  exact hr.trans ((mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg).trans_eq (by ring))

/-- For every nonnegative vanishing switching cost, the product of the two assigned
mark sums, divided by the number of firms, converges to one uniformly over stable
injections in markets with sublinear surplus. -/
theorem tendsto_failure_markProduct {k : ℕ → ℕ} {ε : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ failureProbability n (k n) (ε n)
      (fun p m ↦ |firmMarkSum p m * workerMarkSum p m / n - 1| ≤ δ)) atTop (𝓝 0) := by
  obtain ⟨η, hη, hηprod⟩ := rankProduct_transfer δ hδ
  obtain ⟨c, hc, hRad⟩ := reference_radial_exponential hη
  let e (n : ℕ) := ε n + ((n : ℝ) + 1)⁻¹
  let q (n : ℕ) := Real.exp (-e n)
  let H (n : ℕ) : Set (ℝ × AssignedPair n) := {z | η < |z.1 - 1|}
  have hE : Tendsto e atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop)
    simpa [e, Function.comp_def] using hlim.add hInv
  have hQ : Tendsto q atTop (𝓝 1) := by
    simpa [q, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hE.neg
  have hQI (n : ℕ) : q n ∈ Ioo 0 1 := by
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact neg_neg_of_pos (add_pos_of_nonneg_of_pos (hε n) (by positivity))
  have hH (n : ℕ) : MeasurableSet (H n) :=
    measurableSet_lt measurable_const (by fun_prop : Measurable
      (fun z : ℝ × AssignedPair n ↦ |z.1 - 1|))
  have hmark := tendsto_exists_stable_shaped hk hQ hQI hH hc
    (C := 4) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact hRad hn)
  have hinv : Tendsto (fun n ↦ (q n ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using (hQ.pow 2).inv₀ (by norm_num)
  have hnear : ∀ᶠ n in atTop, |(q n ^ 2)⁻¹ - 1| ≤ η := by
    have habs : Tendsto (fun n ↦ |(q n ^ 2)⁻¹ - 1|) atTop (𝓝 0) := by
      simpa using (hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    exact (habs.eventually_lt_const hη).mono fun _ h ↦ h.le
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hmark
  filter_upwards [hnear] with n hn
  let E : Set (MarksProfile n (n + k n)) := {p | ∃ m : Matching n (n + k n),
    MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
    assignedShape (discountedAssigned (q n) (assignedCells m p)) ∈ H n}
  have hmeas : MeasurableSet E := by
    unfold E
    apply Measurable.setOf
    refine Measurable.exists fun m ↦ (measurableSet_marksStable m (q n)).mem.and ?_
    exact ((hH n).preimage ((measurable_assignedShape n).comp
      ((measurable_discountedAssigned n (q n)).comp (measurePreserving_assignedCells m).measurable))).mem
  change _ ≤ (marksProfileMeasure n (n + k n)).real E
  rw [measureReal_def, ← (measurePreserving_profileUniformMarks n (n + k n)).measure_preimage
    hmeas.nullMeasurableSet, ← measureReal_def]
  unfold failureProbability
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_profileUniformMarks_matching_eq_exp_neg n (n + k n),
    ae_marksStable_profileUniformMarks_iff n (n + k n) (e n)] with p hmarks hstable hp
  obtain ⟨m, hm, hfail⟩ := hp
  have hεe : ε n ≤ e n := le_add_of_nonneg_right (by positivity)
  refine ⟨m, (hstable m).mpr (hm.mono hεe), ?_⟩
  change η < |(∑ i, q n * ((profileUniformMarks p i (m i)).1 : ℝ)) *
    (∑ i, q n * ((profileUniformMarks p i (m i)).2 : ℝ)) / n - 1|
  rw [← Finset.mul_sum, ← Finset.mul_sum, (hmarks m).1, (hmarks m).2]
  change η < |(q n * firmMarkSum p m) * (q n * workerMarkSum p m) / n - 1|
  by_contra! hc'
  apply hfail
  have h := hηprod _ 1 _ hn (by simpa using hη.le) hc'
  rw [mul_one, show (q n ^ 2)⁻¹ *
    ((q n * firmMarkSum p m) * (q n * workerMarkSum p m) / n) =
      firmMarkSum p m * workerMarkSum p m / n by
    have hnz := (hQI n).1.ne'
    field_simp] at h
  exact h

end MarketFirstBridge.UniformGeometry
