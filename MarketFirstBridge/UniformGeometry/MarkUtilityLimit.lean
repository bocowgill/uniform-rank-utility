/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RadialLimit
public import MarketFirstBridge.UniformGeometry.ReferenceUtility

/-! # Utility calibration against the assigned mark sums -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped Topology

private theorem logMean_normalize_exp {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    (u : Fin n → ℝ) :
    logMean (fun i ↦ (n : ℝ) * (q * Real.exp (-u i)) / ∑ j, q * Real.exp (-u j)) =
      Real.log ((n : ℝ) / ∑ i, Real.exp (-u i)) - (∑ i, u i) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum : 0 < ∑ i, Real.exp (-u i) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [logMean_normalize hn _ (fun i ↦ mul_pos hq (Real.exp_pos _))]
  unfold logMean
  simp_rw [Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Real.log_div (mul_pos hq hsum).ne' hnR.ne',
    Real.log_mul hq.ne' hsum.ne', Real.log_div hnR.ne' hsum.ne']
  field_simp
  ring

/-- The unscaled utility error relative to the mark sums is small uniformly
over stable injections in ordinary markets with sublinear surplus. -/
theorem tendsto_failure_markUtilities {k : ℕ → ℕ} {ε : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ failureProbability n (k n) (ε n) (fun p m ↦
      |Imbalanced.firmAverageUtility p m -
        (Real.log ((n : ℝ) / firmMarkSum p m) + Real.eulerMascheroniConstant)| ≤ δ ∧
      |matchedWorkerAverageUtility p m -
        (Real.log ((n : ℝ) / workerMarkSum p m) + Real.eulerMascheroniConstant)| ≤ δ))
      atTop (𝓝 0) := by
  let H (n : ℕ) : Set (ℝ × AssignedPair n) := {z |
    δ < |logMean z.2.1 + Real.eulerMascheroniConstant| ∨
    δ < |logMean z.2.2 + Real.eulerMascheroniConstant|}
  have hH (n : ℕ) : MeasurableSet (H n) := by
    unfold H
    rw [Set.ofPred_or]
    exact (measurableSet_lt measurable_const
      (((measurable_logMean n).comp (measurable_fst.comp measurable_snd)).add_const _).abs).union
      (measurableSet_lt measurable_const
        (((measurable_logMean n).comp (measurable_snd.comp measurable_snd)).add_const _).abs)
  obtain ⟨c, hc, htail⟩ := reference_utility_exponential hδ
  let e (n : ℕ) := ε n + ((n : ℝ) + 1)⁻¹
  let q (n : ℕ) := Real.exp (-e n)
  have hE : Tendsto e atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop)
    simpa [e, Function.comp_def] using hlim.add hInv
  have hQ : Tendsto q atTop (𝓝 1) := by
    simpa [q, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hE.neg
  have hQI (n : ℕ) : q n ∈ Ioo 0 1 := by
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact neg_neg_of_pos (add_pos_of_nonneg_of_pos (hε n) (by positivity))
  have hmark := tendsto_exists_stable_shaped hk hQ hQI hH hc
    (C := 8) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact htail hn)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hmark
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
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
  unfold H
  simp only [mem_ofPred_eq, assignedShape, discountedAssigned, assignedCells]
  have hf (i : Fin n) := congrFun (hmarks m).1 i
  have hw (i : Fin n) := congrFun (hmarks m).2 i
  simp_rw [hf, hw, logMean_normalize_exp hn (hQI n).1]
  change δ < |Real.log ((n : ℝ) / firmMarkSum p m) -
      Imbalanced.firmAverageUtility p m + Real.eulerMascheroniConstant| ∨
    δ < |Real.log ((n : ℝ) / workerMarkSum p m) -
      matchedWorkerAverageUtility p m + Real.eulerMascheroniConstant|
  have hh (x y z : ℝ) : |x - y + z| = |y - (x + z)| := by
    rw [show x - y + z = -(y - (x + z)) by ring, abs_neg]
  simp_rw [hh]
  simpa only [not_and_or, not_le] using hfail

end MarketFirstBridge.UniformGeometry
