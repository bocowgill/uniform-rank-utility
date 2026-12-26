/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RankTail
public import MarketFirstBridge.UniformGeometry.MarkCapLimit

/-! # Actual ranks are uniformly close to the assigned mark sums -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped Topology ENNReal

private theorem tendsto_goodMarkRankError {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) (hqI : ∀ n, q n ∈ Ioo 0 1)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 16) (b : Bool) :
    Tendsto (fun n ↦ (marksProfileMeasure n (n + k n)).real {p |
      ∃ m : Matching n (n + k n),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
          splitAssignedCells m p ∈ goodMarkRankError m b h}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hfinite⟩ := measure_exists_stable_goodMarkRankError_le hh hh'
  have ht := (tendsto_referenceFactor_mul_exp hk hq hc).const_mul (2 : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (⌈h⁻¹⌉₊),
    hk.eventually_lt_const hh] with n hn hnInv hkn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhN : 1 ≤ h * (n : ℝ) := by
    have hd : h⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnInv)
    simpa [hh.ne'] using mul_le_mul_of_nonneg_left hd hh.le
  have hhK : (k n : ℝ) ≤ h * n := (div_lt_iff₀ hnR).mp hkn |>.le
  have hBound := hfinite hn hhN hhK (hqI n) b
  have hfin : ENNReal.ofReal (2 * Real.exp (-c * (n : ℝ))) *
      referenceFactor n (k n) (q n) ≠ ⊤ := by
    unfold referenceFactor
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)))
  have hr := ENNReal.toReal_mono hfin hBound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-c * n))] at hr
  exact hr.trans_eq (by ring)

/-- Uniform relative approximation of the observed mean rank by the sum of
assigned marks, for firms or matched workers. -/
theorem tendsto_failure_rankRatio {k : ℕ → ℕ} {ε : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    Tendsto (fun n ↦ failureProbability n (k n) (ε n) (fun p m ↦
      |(if b then Imbalanced.matchedWorkerAverageRank p m else Imbalanced.firmAverageRank p m) /
        (if b then workerMarkSum p m else firmMarkSum p m) - 1| ≤ δ)) atTop (𝓝 0) := by
  let h := min (δ / 5) (1 / 16)
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have hh' : h ≤ 1 / 16 := min_le_right _ _
  have hδh : 5 * h ≤ δ := by linarith [show h ≤ δ / 5 from min_le_left _ _]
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
  have hrad := tendsto_failure_markProduct hk hε hlim (δ := 1 / 2) (by norm_num)
  have hcapF := tendsto_exists_stable_markCap hk hQ hQI (a := h / 8) (by positivity) false
  have hcapW := tendsto_exists_stable_markCap hk hQ hQI (a := h / 8) (by positivity) true
  have hrank := tendsto_goodMarkRankError hk hQ hQI hh hh' b
  have ht := ((hrad.add hcapF).add hcapW).add hrank
  simp only [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), hQ.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
    with n hn hqn
  let μ := profileMeasureWithWorkers n (n + k n)
  let ν := marksProfileMeasure n (n + k n)
  let f := @profileUniformMarks n (n + k n)
  let F : Set (Profile n (n + k n)) := {p | ∃ m : Matching n (n + k n), SwitchingCostMatching.IsStable p (ε n) m ∧
    ¬ |firmMarkSum p m * workerMarkSum p m / n - 1| ≤ 1 / 2}
  let Cap (j : Bool) : Set (MarksProfile n (n + k n)) := {p |
    ∃ m : Matching n (n + k n),
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
      (h / 8) * n ≤ ∑ i, if j then (discountedAssigned (q n) (assignedCells m p)).2 i
        else (discountedAssigned (q n) (assignedCells m p)).1 i}
  let R : Set (MarksProfile n (n + k n)) := {p |
    ∃ m : Matching n (n + k n),
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
        splitAssignedCells m p ∈ goodMarkRankError m b h}
  have hmCap (j : Bool) : MeasurableSet (Cap j) := by
    unfold Cap
    apply Measurable.setOf
    refine Measurable.exists fun m ↦ (measurableSet_marksStable m (q n)).mem.and ?_
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hS : Measurable (fun a : MarksProfile n (n + k n) ↦
          ∑ i, (discountedAssigned (q n) (assignedCells m a)).1 i) := by
        unfold discountedAssigned assignedCells
        fun_prop
      exact (measurableSet_le measurable_const hS).mem
    · have hS : Measurable (fun a : MarksProfile n (n + k n) ↦
          ∑ i, (discountedAssigned (q n) (assignedCells m a)).2 i) := by
        unfold discountedAssigned assignedCells
        fun_prop
      exact (measurableSet_le measurable_const hS).mem
  have hmR : MeasurableSet R := by
    unfold R
    apply Measurable.setOf
    exact Measurable.exists fun m ↦ (measurableSet_marksStable m (q n)).mem.and
      ((measurableSet_goodMarkRankError m b h).preimage
        (measurePreserving_splitAssignedCells m).measurable).mem
  have hf := measurePreserving_profileUniformMarks n (n + k n)
  have hpre (j : Bool) : μ.real (f ⁻¹' Cap j) = ν.real (Cap j) := by
    rw [measureReal_def, hf.measure_preimage (hmCap j).nullMeasurableSet, ← measureReal_def]
  have hRpre : μ.real (f ⁻¹' R) = ν.real R := by
    rw [measureReal_def, hf.measure_preimage hmR.nullMeasurableSet, ← measureReal_def]
  change _ ≤ μ.real F + ν.real (Cap false) + ν.real (Cap true) + ν.real R
  rw [← hpre false, ← hpre true, ← hRpre]
  unfold failureProbability
  refine (show _ ≤ μ.real (F ∪ f ⁻¹' Cap false ∪ f ⁻¹' Cap true ∪ f ⁻¹' R) from ?_).trans ?_
  swap
  · linarith [measureReal_union_le (μ := μ) F (f ⁻¹' Cap false),
      measureReal_union_le (μ := μ) (F ∪ f ⁻¹' Cap false) (f ⁻¹' Cap true),
      measureReal_union_le (μ := μ) (F ∪ f ⁻¹' Cap false ∪ f ⁻¹' Cap true) (f ⁻¹' R)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_profile_utilities_pos n (n + k n),
    ae_profileUniformMarks_matching_eq_exp_neg n (n + k n),
    ae_marksStable_profileUniformMarks_iff n (n + k n) (e n)] with p hpos hmarks hstable hp
  obtain ⟨m, hm, hfail⟩ := hp
  have hs := (hstable m).mpr (hm.mono (show ε n ≤ e n from le_add_of_nonneg_right (by positivity)))
  let d := assignedCells m (f p)
  have hx : assignedMarkSum false d = firmMarkSum p m := by
    change (∑ i, ((f p i (m i)).1 : ℝ)) = _
    rw [(hmarks m).1]
    rfl
  have hy : assignedMarkSum true d = workerMarkSum p m := by
    change (∑ i, ((f p i (m i)).2 : ℝ)) = _
    rw [(hmarks m).2]
    rfl
  by_cases hprod : (n : ℝ) / 2 ≤ firmMarkSum p m * workerMarkSum p m
  · by_cases hFcap : firmMarkSum p m ≤ h * n / 4
    · by_cases hWcap : workerMarkSum p m ≤ h * n / 4
      · right
        refine ⟨m, hs, ?_⟩
        change goodAssignedMarks h d ∧
          5 * h < |((n + rankIncrement b d (splitAssignedCells m (f p)).2) / n) / assignedMarkSum b d - 1|
        refine ⟨⟨by simpa [hx] using hFcap, by simpa [hy] using hWcap, by simpa [hx, hy] using hprod⟩, ?_⟩
        have hhpos : ∀ ij, 0 ≤ p ij := fun ij ↦ (hpos ij).le
        cases b
        · rw [hx, ← firmRankSum_eq_increment p m hhpos]
          exact hδh.trans_lt (not_le.mp hfail)
        · rw [hy, ← workerRankSum_eq_increment p m hhpos]
          exact hδh.trans_lt (not_le.mp hfail)
      · left
        right
        refine ⟨m, hs, ?_⟩
        change (h / 8) * n ≤ ∑ i, q n * ((f p i (m i)).2 : ℝ)
        rw [← Finset.mul_sum, (hmarks m).2]
        change (h / 8) * n ≤ q n * workerMarkSum p m
        have hS := (workerMarkSum_pos hn p m).le
        nlinarith [mul_le_mul_of_nonneg_right hqn.le hS]
    · left
      left
      right
      refine ⟨m, hs, ?_⟩
      change (h / 8) * n ≤ ∑ i, q n * ((f p i (m i)).1 : ℝ)
      rw [← Finset.mul_sum, (hmarks m).1]
      change (h / 8) * n ≤ q n * firmMarkSum p m
      have hS := (firmMarkSum_pos hn p m).le
      nlinarith [mul_le_mul_of_nonneg_right hqn.le hS]
  · left
    left
    left
    refine ⟨m, hm, fun hx' ↦ hprod ?_⟩
    have hl := (abs_le.mp hx').1
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf : (1 / 2 : ℝ) ≤ firmMarkSum p m * workerMarkSum p m / n := by linarith
    linarith [(le_div_iff₀ hnR).mp hf]

end MarketFirstBridge.UniformGeometry
