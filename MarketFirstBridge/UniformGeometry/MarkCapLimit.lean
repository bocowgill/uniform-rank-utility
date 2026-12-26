/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RadialLimit
public import MarketFirstBridge.UniformGeometry.MarkCaps

/-! # Both assigned mark sums are sublinear uniformly over stable assignments -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped ENNReal Topology

private theorem tendsto_factor_one {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ (referenceFactor n (k n) (q n)).toReal *
      (1 - Real.exp (-a⁻¹)) ^ n) atTop (𝓝 0) := by
  let b := 1 - Real.exp (-a⁻¹)
  have hb : b ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr ha))),
      sub_lt_self _ (Real.exp_pos _)⟩
  have hc := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  simpa only [neg_neg, Real.exp_mul, Real.exp_log hb.1, Real.rpow_natCast] using
    (tendsto_referenceFactor_mul_exp hk hq hc)

private theorem tendsto_cap_of_integral {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) (hqI : ∀ n, q n ∈ Ioo 0 1)
    {A : (n : ℕ) → Set (AssignedPair n)} (hA : ∀ n, MeasurableSet (A n))
    {a : ℝ} (ha : 0 < a)
    (hBound : ∀ n > 0, (∫⁻ z in (assignedCube n (q n) ×ˢ assignedCube n (q n)) ∩ A n,
      ENNReal.ofReal (stabilityKernel z.1 z.2) ∂(assignedVolume n).prod (assignedVolume n)) ≤
      (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
        ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n) :
    Tendsto (fun n ↦ (marksProfileMeasure n (n + k n)).real
      {p | ∃ m : Matching n (n + k n),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
        discountedAssigned (q n) (assignedCells m p) ∈ A n}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (tendsto_factor_one hk hq ha)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := (measure_exists_stable_assigned_le (k := k n) ⟨(hqI n).1, (hqI n).2.le⟩ (hA n)).trans
    (mul_le_mul_right (mul_le_mul_right (hBound n hn) _) _)
  have hb : referenceFactor n (k n) (q n) * ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n ≠ ⊤ := by
    unfold referenceFactor
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have h' : (marksProfileMeasure n (n + k n))
      {p | ∃ m : Matching n (n + k n),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
          discountedAssigned (q n) (assignedCells m p) ∈ A n} ≤
        referenceFactor n (k n) (q n) * ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n := by
    simpa only [referenceFactor, mul_assoc] using h
  have hr := ENNReal.toReal_mono hb h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr ha.le))))] at hr
  exact hr

/-- In the discounted mark representation, neither side can have a linearly large
assigned-mark sum at any stable injection with probability bounded away from zero. -/
theorem tendsto_exists_stable_markCap {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) (hqI : ∀ n, q n ∈ Ioo 0 1) {a : ℝ} (ha : 0 < a)
    (b : Bool) :
    Tendsto (fun n ↦ (marksProfileMeasure n (n + k n)).real
      {p | ∃ m : Matching n (n + k n),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) (q n) m ∧
        a * n ≤ ∑ i, if b then (discountedAssigned (q n) (assignedCells m p)).2 i
          else (discountedAssigned (q n) (assignedCells m p)).1 i}) atTop (𝓝 0) := by
  cases b
  · simpa using (tendsto_cap_of_integral hk hq hqI
      (A := fun n ↦ {z | a * n ≤ ∑ i, z.1 i})
      (fun _ ↦ measurableSet_le measurable_const (by fun_prop)) ha
      (fun n hn ↦ weightedVolume_large_firm_sum_le hn (hqI n) ha))
  · simpa using (tendsto_cap_of_integral hk hq hqI
      (A := fun n ↦ {z | a * n ≤ ∑ i, z.2 i})
      (fun _ ↦ measurableSet_le measurable_const (by fun_prop)) ha
      (fun n hn ↦ weightedVolume_large_worker_sum_le hn (hqI n) ha))

end MarketFirstBridge.UniformGeometry
