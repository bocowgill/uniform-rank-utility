/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Assignment

/-!
# The unit cube excludes linearly large mark sums

A thin interval with a large sum has a bounded reference rate. The unit
cube then requires every independent reference coordinate to be below a
fixed finite cutoff. This supplies an exponential penalty.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set StableCountSeparation
open scoped ENNReal

private theorem expMeasure_Iic {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := cdf_expMeasure_eq (r := 1) zero_lt_one a
  rw [cdf_eq_real, ite_eq_left ha, one_mul] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, h]

private theorem reference_all_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    referenceVector n {x | ∀ i, x i ≤ a} = ENNReal.ofReal (1 - Real.exp (-a)) ^ n := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [show {x : AssignedVector n | ∀ i, x i ≤ a} =
    univ.pi (fun _ : Fin n ↦ Iic a) by ext x; simp [Pi.le_def]]
  rw [referenceVector, Measure.pi_pi]
  simp [expMeasure_Iic ha]

private theorem rescaledReference_cube_le {n : ℕ} {r a : ℝ} (hr : 0 < r)
    (har : r ≤ a) (ha : 0 ≤ a) :
    rescaledReference n r {x | ∀ i, x i ≤ 1} ≤ ENNReal.ofReal (1 - Real.exp (-a)) ^ n := by
  have hset : MeasurableSet {x : AssignedVector n | ∀ i, x i ≤ 1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  rw [rescaledReference, Measure.map_apply (by fun_prop) hset]
  rw [← reference_all_le n ha]
  apply measure_mono
  intro x hx i
  have h : x i / r ≤ 1 := by
    simpa [inv_mul_eq_div] using (show r⁻¹ * x i ≤ 1 from hx i)
  exact (by simpa using (div_le_iff₀ hr).mp h : x i ≤ r).trans har

/-- Assigned firm mark sums of order (n) carry an exponentially small
factor in the kernel integral on the discounted unit cube. -/
theorem weightedVolume_large_firm_sum_le {n : ℕ} (hn : 0 < n) {q a : ℝ}
    (hq : q ∈ Ioo 0 1) (ha : 0 < a) :
    (∫⁻ z in (assignedCube n q ×ˢ assignedCube n q) ∩ {z : AssignedPair n | a * n ≤ ∑ i, z.1 i},
      ENNReal.ofReal (stabilityKernel z.1 z.2) ∂(assignedVolume n).prod (assignedVolume n)) ≤
      (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
        ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let V := (assignedVolume n).prod (assignedVolume n)
  let W (z : AssignedPair n) := ENNReal.ofReal (stabilityKernel z.1 z.2)
  let D := (assignedCube n q ×ˢ assignedCube n q) ∩ {z : AssignedPair n | a * n ≤ ∑ i, z.1 i}
  have hsum : Measurable (fun z : AssignedPair n ↦ ∑ i, z.1 i) := by fun_prop
  have hD : MeasurableSet D := ((measurableSet_assignedCube n q).prod
    (measurableSet_assignedCube n q)).inter (measurableSet_le measurable_const hsum)
  let S (j : Fin (n ^ 2 + 1)) : Set (AssignedPair n) :=
    D ∩ {z | (∑ i, z.1 i) ≤ sumBinUpper j ∧ sumBinUpper j - (∑ i, z.1 i) ≤ (n : ℝ)⁻¹}
  have hS (j : Fin (n ^ 2 + 1)) : MeasurableSet (S j) :=
    hD.inter ((measurableSet_le hsum measurable_const).inter
      (measurableSet_le (measurable_const.sub hsum) measurable_const))
  have hcover : D ⊆ ⋃ j, S j := by
    intro z hz
    have h₀ : 0 ≤ ∑ i, z.1 i := Finset.sum_nonneg fun i _ ↦ (hz.1.1 i (mem_univ i)).1
    have h₁ : (∑ i, z.1 i) ≤ n := by
      simpa using (Finset.sum_le_sum fun i _ ↦ (hz.1.1 i (mem_univ i)).2.trans hq.2.le :
        (∑ i, z.1 i) ≤ ∑ _i : Fin n, (1 : ℝ))
    obtain ⟨j, hj⟩ := exists_sumBin hn h₀ h₁
    exact mem_iUnion.mpr ⟨j, hz, hj⟩
  change (∫⁻ z in D, W z ∂V) ≤ _
  rw [← withDensity_apply _ hD]
  refine (measure_mono hcover).trans ((measure_iUnion_le S).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin (n ^ 2 + 1),
        ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
          ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n := by
      apply Finset.sum_le_sum
      intro j _
      let s := sumBinUpper j
      let r := (n : ℝ) / s
      have hs : 0 < s := by unfold s sumBinUpper; positivity
      have hr : 0 < r := by unfold r; positivity
      have hrs : r * s = n := div_mul_cancel₀ _ hs.ne'
      have hbox (z) (hz : z ∈ S j) :
          (∀ i, z.1 i ∈ Ico (0 : ℝ) 1) ∧ (∀ i, z.2 i ∈ Ico (0 : ℝ) 1) :=
        ⟨fun i ↦ ⟨(hz.1.1.1 i (mem_univ i)).1, (hz.1.1.1 i (mem_univ i)).2.trans_lt hq.2⟩,
          fun i ↦ ⟨(hz.1.1.2 i (mem_univ i)).1, (hz.1.1.2 i (mem_univ i)).2.trans_lt hq.2⟩⟩
      rw [withDensity_apply _ (hS j)]
      refine (weightedVolume_le_rescaledReference hn hr hs hrs (hS j) hbox
        (fun _ hz ↦ hz.2)).trans (mul_le_mul_right ?_ _)
      by_cases hj : a * (n : ℝ) ≤ s
      · have hra : r ≤ a⁻¹ := by
          apply (div_le_iff₀ hs).mpr
          calc
            _ = a⁻¹ * (a * n) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr ha.le)
        let A := {x : AssignedVector n | ∀ i, x i ≤ 1}
        have hsub : S j ⊆ A ×ˢ univ := fun z hz ↦
          ⟨fun i ↦ (hbox z hz).1 i |>.2.le, mem_univ _⟩
        refine (measure_mono hsub).trans ?_
        rw [Measure.prod_prod, measure_univ, mul_one]
        exact rescaledReference_cube_le hr hra (inv_nonneg.mpr ha.le)
      · have he : S j = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hj (hz.1.2.trans hz.2.1)
        simp [he]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem stabilityKernel_flip {n : ℕ} (x y : AssignedVector n) :
    stabilityKernel x y = stabilityKernel y x := by
  unfold stabilityKernel
  simp_rw [← Finset.filter_ne, Finset.prod_filter]
  rw [Finset.prod_comm]
  simp_rw [ne_comm, mul_comm (x _) (y _)]

/-- The same linear cutoff on the worker mark sum has the same upper bound. -/
theorem weightedVolume_large_worker_sum_le {n : ℕ} (hn : 0 < n) {q a : ℝ}
    (hq : q ∈ Ioo 0 1) (ha : 0 < a) :
    (∫⁻ z in (assignedCube n q ×ˢ assignedCube n q) ∩ {z : AssignedPair n | a * n ≤ ∑ i, z.2 i},
      ENNReal.ofReal (stabilityKernel z.1 z.2) ∂(assignedVolume n).prod (assignedVolume n)) ≤
      (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
        ENNReal.ofReal (1 - Real.exp (-a⁻¹)) ^ n := by
  let V := (assignedVolume n).prod (assignedVolume n)
  let D := (assignedCube n q ×ˢ assignedCube n q) ∩ {z : AssignedPair n | a * n ≤ ∑ i, z.1 i}
  let W (z : AssignedPair n) := ENNReal.ofReal (stabilityKernel z.1 z.2)
  have hmeas : MeasurableSet D := ((measurableSet_assignedCube n q).prod
    (measurableSet_assignedCube n q)).inter (measurableSet_le measurable_const (by fun_prop))
  have hW : Measurable W := by unfold W stabilityKernel; fun_prop
  have hp : MeasurePreserving (@Prod.swap (AssignedVector n) (AssignedVector n)) V V :=
    Measure.measurePreserving_swap
  have he : Prod.swap ⁻¹' D = (assignedCube n q ×ˢ assignedCube n q) ∩
      {z : AssignedPair n | a * n ≤ ∑ i, z.2 i} := by ext z; simp [D, and_comm]
  rw [← he, show (fun z : AssignedPair n ↦ ENNReal.ofReal (stabilityKernel z.1 z.2)) =
    W ∘ Prod.swap by funext z; exact congrArg ENNReal.ofReal (stabilityKernel_flip z.1 z.2)]
  change (∫⁻ z in Prod.swap ⁻¹' D, W (Prod.swap z) ∂V) ≤ _
  rw [hp.setLIntegral_comp_preimage hmeas hW]
  exact weightedVolume_large_firm_sum_le hn hq ha

end MarketFirstBridge.UniformGeometry
