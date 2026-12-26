/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountTilt
public import MarketFirstBridge.TargetFourPaperExpDensity
public import MarketFirstBridge.TargetFourPaperOrthant

/-!
# Exponential reference measures for the assigned marks

The likelihood of stability can be compared to a product of two exponential vector
densities, with the product of their rates fixed at the market size.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev AssignedVector (n : ℕ) := Fin n → ℝ

/-- Lebesgue measure on the nonnegative orthant of assigned vectors. -/
noncomputable def assignedVolume (n : ℕ) : Measure (AssignedVector n) :=
  Measure.pi fun _ ↦ volume.restrict (Ici (0 : ℝ))

noncomputable instance (n : ℕ) : SigmaFinite (assignedVolume n) := by
  unfold assignedVolume
  infer_instance

/-- Independent rate-one exponential coordinates. -/
noncomputable def referenceVector (n : ℕ) : Measure (AssignedVector n) :=
  Measure.pi fun _ ↦ expMeasure 1

instance (n : ℕ) : IsProbabilityMeasure (referenceVector n) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold referenceVector
  infer_instance

/-- Independent exponential coordinates rescaled to rate (r). -/
noncomputable def rescaledReference (n : ℕ) (r : ℝ) : Measure (AssignedVector n) :=
  (referenceVector n).map fun x i ↦ r⁻¹ * x i

instance (n : ℕ) (r : ℝ) : IsProbabilityMeasure (rescaledReference n r) := by
  unfold rescaledReference
  infer_instance

theorem rescaledReference_apply (n : ℕ) {r : ℝ} (hr : 0 < r)
    {S : Set (AssignedVector n)} (hS : MeasurableSet S) :
    rescaledReference n r S = (ENNReal.ofReal r) ^ n *
      ∫⁻ x in S, ENNReal.ofReal (Real.exp (-(r * ∑ i, x i))) ∂assignedVolume n := by
  let scale : AssignedVector n → AssignedVector n := fun x i ↦ r⁻¹ * x i
  let f : AssignedVector n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(r * ∑ i, x i)))
  have hm : Measurable scale := by unfold scale; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hscale : (assignedVolume n).map scale = (ENNReal.ofReal r) ^ n • assignedVolume n := by
    have h := TargetFour.Paper.map_orthant_mul (ι := Fin n) (inv_pos.mpr hr)
    simpa only [assignedVolume, scale, inv_inv, Fintype.card_fin] using h
  have heq (x : AssignedVector n) : f (scale x) = ENNReal.ofReal (Real.exp (-(∑ i, x i))) := by
    unfold f scale
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hbase : referenceVector n = (assignedVolume n).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-(∑ i, x i)))) :=
    (TargetFour.Paper.orthant_withDensity_exp_neg_sum (Fin n)).symm
  change Measure.map scale (referenceVector n) S = _
  rw [Measure.map_apply hm hS, hbase, withDensity_apply _ (hm hS)]
  simp_rw [← heq]
  rw [← setLIntegral_map hS hf hm, hscale, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]

/-- Density of the pair of independent exponentially tilted arrays. -/
theorem rescaledReference_prod_apply {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s = n) {S : Set (AssignedVector n × AssignedVector n)} (hS : MeasurableSet S) :
    ((rescaledReference n r).prod (rescaledReference n s)) S =
      ENNReal.ofReal ((n : ℝ) ^ n) *
        ∫⁻ z in S, ENNReal.ofReal (Real.exp (-(r * (∑ i, z.1 i) + s * ∑ i, z.2 i)))
          ∂(assignedVolume n).prod (assignedVolume n) := by
  let f (q : ℝ) (x : AssignedVector n) := ENNReal.ofReal (Real.exp (-(q * ∑ i, x i)))
  have hf (q : ℝ) : Measurable (f q) := by unfold f; fun_prop
  have hv (q : ℝ) (hq : 0 < q) : rescaledReference n q = ENNReal.ofReal q ^ n •
      (assignedVolume n).withDensity (f q) := by
    ext A hA
    rw [rescaledReference_apply n hq hA, smul_apply, withDensity_apply _ hA, smul_eq_mul]
  rw [hv r hr, hv s hs, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_pow, ← ENNReal.ofReal_mul hr.le, hrs, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    prod_withDensity (hf r) (hf s), withDensity_apply _ hS]
  simp_rw [f, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← neg_add]

/-- For assigned marks in one thin interval, the kernel mass of any event is bounded
by its probability in the corresponding exponential reference. -/
theorem weightedVolume_le_rescaledReference {n : ℕ} (hn : 0 < n) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r * s = n)
    {S : Set (AssignedVector n × AssignedVector n)} (hS : MeasurableSet S)
    (hbox : ∀ z ∈ S, (∀ i, z.1 i ∈ Ico 0 1) ∧ (∀ i, z.2 i ∈ Ico 0 1))
    (hthin : ∀ z ∈ S, (∑ i, z.1 i) ≤ s ∧ s - (∑ i, z.1 i) ≤ (n : ℝ)⁻¹) :
    ∫⁻ z in S, ENNReal.ofReal (stabilityKernel z.1 z.2)
        ∂(assignedVolume n).prod (assignedVolume n) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
        ((rescaledReference n r).prod (rescaledReference n s)) S := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) ^ n := pow_pos hnR _
  rw [rescaledReference_prod_apply hr hs hrs hS, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hnp.le), div_mul_cancel₀ _ hnp.ne',
    ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_mono (by fun_prop)
  intro z hz
  obtain ⟨hx, hy⟩ := hbox z hz
  obtain ⟨ha, hb⟩ := hthin z hz
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (stabilityKernel_le_exp_tilt
    (fun i ↦ (hx i).1) (fun i ↦ (hx i).2) (fun i ↦ (hy i).1) (fun i ↦ (hy i).2) hr.le hrs ha hb)

/-- On a balanced reference event with controlled sums and sums of squares, the same
density comparison gives a lower bound on the stability kernel mass. -/
theorem rescaledReference_le_weightedVolume {n : ℕ} {r M K : ℝ}
    (hr : 0 < r) (hrn : r ^ 2 = n) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {S : Set (AssignedVector n × AssignedVector n)} (hS : MeasurableSet S)
    (hscore : ∀ z ∈ S, (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧
      (∀ i j, z.1 i * z.2 j ≤ 1 / 2))
    (hsum : ∀ z ∈ S, |(∑ i, z.1 i) - r| ≤ M ∧ |(∑ i, z.2 i) - r| ≤ M)
    (hsq : ∀ z ∈ S, (∑ i, z.1 i ^ 2) ≤ K ∧ (∑ i, z.2 i ^ 2) ≤ K) :
    ENNReal.ofReal (Real.exp ((n : ℝ) - M ^ 2 - 2 * K ^ 2) / (n : ℝ) ^ n) *
      ((rescaledReference n r).prod (rescaledReference n r)) S ≤
        ∫⁻ z in S, ENNReal.ofReal (stabilityKernel z.1 z.2)
          ∂(assignedVolume n).prod (assignedVolume n) := by
  have hnR : 0 < (n : ℝ) := by rw [← hrn]; positivity
  have hnp : 0 < (n : ℝ) ^ n := pow_pos hnR _
  rw [rescaledReference_prod_apply hr hr (by simpa only [sq] using hrn) hS, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hnp.le), div_mul_cancel₀ _ hnp.ne',
    ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_mono (by unfold stabilityKernel; fun_prop)
  intro z hz
  obtain ⟨hx, hy, hxy⟩ := hscore z hz
  obtain ⟨ha, hb⟩ := hsum z hz
  obtain ⟨hc, hd⟩ := hsq z hz
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := exp_le_stabilityKernel_mul_exp hrn hM hK hx hy hxy ha hb hc hd
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_add] using h

end MarketFirstBridge.StableCountSeparation
