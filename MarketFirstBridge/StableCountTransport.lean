/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountReference
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Transfer of bad assigned-mark events through the stability density -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory Set
open scoped ENNReal

abbrev AssignedPair (n : ℕ) := AssignedVector n × AssignedVector n

/-- Coordinates on the assigned arrays that govern the conditional rectangle mean. -/
noncomputable def assignedShape {n : ℕ} (z : AssignedPair n) : ℝ × AssignedPair n :=
  ((∑ i, z.1 i) * (∑ i, z.2 i) / n,
    fun i ↦ (n : ℝ) * z.1 i / ∑ j, z.1 j,
    fun i ↦ (n : ℝ) * z.2 i / ∑ j, z.2 j)

/-- The corresponding coordinates calculated from two arrays of rate-one exponentials. -/
noncomputable def referenceShape {n : ℕ} (z : AssignedPair n) : ℝ × AssignedPair n :=
  ((∑ i, z.1 i) * (∑ i, z.2 i) / (n : ℝ) ^ 2,
    fun i ↦ (n : ℝ) * z.1 i / ∑ j, z.1 j,
    fun i ↦ (n : ℝ) * z.2 i / ∑ j, z.2 j)

theorem measurable_assignedShape (n : ℕ) : Measurable (assignedShape (n := n)) := by
  unfold assignedShape
  fun_prop

theorem measurable_referenceShape (n : ℕ) : Measurable (referenceShape (n := n)) := by
  unfold referenceShape
  fun_prop

private theorem assignedShape_rescale {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s = n) (z : AssignedPair n) :
    assignedShape (fun i ↦ r⁻¹ * z.1 i, fun i ↦ s⁻¹ * z.2 i) = referenceShape z := by
  unfold assignedShape referenceShape
  simp_rw [← Finset.mul_sum]
  have hn : 0 < (n : ℝ) := hrs ▸ mul_pos hr hs
  congr 1
  · rw [show r⁻¹ * (∑ i, z.1 i) * (s⁻¹ * ∑ i, z.2 i) =
      (∑ i, z.1 i) * (∑ i, z.2 i) * (r * s)⁻¹ by
        rw [mul_inv]; ring, hrs, ← div_eq_mul_inv, div_div, sq]
  · congr 1
    · funext i
      rw [← mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
    · funext i
      rw [← mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero hs.ne')]

/-- The reference probability of a shaped event is independent of the particular rate split. -/
theorem rescaledReference_prod_shape {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s = n) {H : Set (ℝ × AssignedPair n)} (hH : MeasurableSet H) :
    ((rescaledReference n r).prod (rescaledReference n s)) (assignedShape ⁻¹' H) =
      ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H) := by
  let f (q : ℝ) (x : AssignedVector n) (i : Fin n) := q⁻¹ * x i
  have hm (q : ℝ) : Measurable (f q) := by unfold f; fun_prop
  change ((Measure.map (f r) (referenceVector n)).prod
    (Measure.map (f s) (referenceVector n))) (assignedShape ⁻¹' H) = _
  rw [Measure.map_prod_map _ _ (hm r) (hm s),
    Measure.map_apply ((hm r).prodMap (hm s)) (hH.preimage (measurable_assignedShape n))]
  congr 1
  ext z
  change assignedShape (fun i ↦ r⁻¹ * z.1 i, fun i ↦ s⁻¹ * z.2 i) ∈ H ↔ referenceShape z ∈ H
  rw [assignedShape_rescale hr hs hrs z]

/-- Upper endpoint of an interval of width \(1/n\) for the sum of marks. -/
noncomputable def sumBinUpper {n : ℕ} (j : Fin (n ^ 2 + 1)) : ℝ := (j.val + 1 : ℝ) / n

theorem exists_sumBin {n : ℕ} (hn : 0 < n) {A : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A ≤ n) :
    ∃ j : Fin (n ^ 2 + 1), A ≤ sumBinUpper j ∧ sumBinUpper j - A ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let k : ℕ := ⌊A * (n : ℝ)⌋₊
  have hk₀ : (k : ℝ) ≤ A * n := Nat.floor_le (mul_nonneg hA₀ hn'.le)
  have hk₁ : A * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n ^ 2 := by
    have hk := hk₀.trans (mul_le_mul_of_nonneg_right hA₁ hn'.le)
    rw [← sq] at hk
    exact_mod_cast hk
  refine ⟨⟨k, Nat.lt_succ_iff.mpr hkn⟩, (le_div_iff₀ hn').mpr hk₁.le, ?_⟩
  change ((k : ℝ) + 1) / n - A ≤ (n : ℝ)⁻¹
  rw [sub_le_iff_le_add, div_le_iff₀ hn']
  rw [add_mul, inv_mul_cancel₀ hn'.ne']
  linarith

/-- The raw kernel mass on a shaped event in a bounded cube is controlled by one common
reference probability. Summing over the thin intervals costs at most \(n^2+1\). -/
theorem weightedVolume_shape_le {n : ℕ} (hn : 0 < n)
    {C : Set (AssignedPair n)} (hC : MeasurableSet C)
    (hbox : ∀ z ∈ C, (∀ i, z.1 i ∈ Ico 0 1) ∧ (∀ i, z.2 i ∈ Ico 0 1))
    {H : Set (ℝ × AssignedPair n)} (hH : MeasurableSet H) :
    (∫⁻ z in C ∩ assignedShape ⁻¹' H, ENNReal.ofReal (stabilityKernel z.1 z.2)
      ∂(assignedVolume n).prod (assignedVolume n)) ≤
      (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
        ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let V := (assignedVolume n).prod (assignedVolume n)
  let W (z : AssignedPair n) := ENNReal.ofReal (stabilityKernel z.1 z.2)
  have hW : Measurable W := by unfold W stabilityKernel; fun_prop
  let D := C ∩ assignedShape ⁻¹' H
  have hD : MeasurableSet D := hC.inter (hH.preimage (measurable_assignedShape n))
  let S (j : Fin (n ^ 2 + 1)) : Set (AssignedPair n) :=
    D ∩ {z | (∑ i, z.1 i) ≤ sumBinUpper j ∧ sumBinUpper j - (∑ i, z.1 i) ≤ (n : ℝ)⁻¹}
  have hS (j : Fin (n ^ 2 + 1)) : MeasurableSet (S j) := by
    apply hD.inter
    have hsum : Measurable (fun z : AssignedPair n ↦ ∑ i, z.1 i) := by fun_prop
    exact (measurableSet_le hsum measurable_const).inter
      (measurableSet_le (measurable_const.sub hsum) measurable_const)
  have hcover : D ⊆ ⋃ j, S j := by
    intro z hz
    have hb := (hbox z hz.1).1
    have h₁ : (∑ i, z.1 i) ≤ n := by
      simpa using (Finset.sum_le_sum fun i _ ↦ (hb i).2.le :
        (∑ i, z.1 i) ≤ ∑ _ : Fin n, (1 : ℝ))
    obtain ⟨j, h⟩ := exists_sumBin hn (Finset.sum_nonneg (fun i _ ↦ (hb i).1)) h₁
    exact mem_iUnion.mpr ⟨j, hz, h⟩
  change (∫⁻ z in D, W z ∂V) ≤ _
  rw [← withDensity_apply _ hD]
  refine ((measure_mono hcover).trans (measure_iUnion_le S)).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin (n ^ 2 + 1),
        ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
          ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H) := by
      apply Finset.sum_le_sum
      intro j _
      let s := sumBinUpper j
      let r := (n : ℝ) / s
      have hs : 0 < s := by unfold s sumBinUpper; positivity
      have hr : 0 < r := by unfold r; positivity
      have hrs : r * s = n := div_mul_cancel₀ _ hs.ne'
      rw [withDensity_apply _ (hS j)]
      refine (weightedVolume_le_rescaledReference hn hr hs hrs (hS j)
        (fun z hz ↦ hbox z hz.1.1) (fun _ hz ↦ hz.2)).trans ?_
      rw [← rescaledReference_prod_shape hr hs hrs hH]
      have hsub : S j ⊆ assignedShape ⁻¹' H := fun _ hz ↦ hz.1.2
      exact mul_le_mul_right (a := _) (measure_mono hsub)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end MarketFirstBridge.StableCountSeparation
