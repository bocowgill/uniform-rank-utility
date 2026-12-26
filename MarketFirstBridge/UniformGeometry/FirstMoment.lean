/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Assignment
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The first moment for a shaped event

The comparison to rate-one exponential reference vectors controls the
probability of an exceptional stable injection in the original market.
The union bound includes all choices of the vacancy set.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped ENNReal

theorem card_matchings (n k : ℕ) :
    Fintype.card (Matching n (n + k)) = n.factorial * (n + k).choose k := by
  simp only [Matching, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.choose_symm_add]

/-- The first-moment comparison factor for the discounted marks. -/
noncomputable def referenceFactor (n k : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ↑(Fintype.card (Matching n (n + k))) *
    ((ENNReal.ofReal q⁻¹ ^ n * ENNReal.ofReal q⁻¹ ^ n) *
      (↑(n ^ 2 + 1 : ℕ) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n)))

/-- The probability that any stable injection violates a shaped condition is
bounded by the reference probability times the first-moment factor. -/
theorem measure_exists_stable_shaped_le {n k : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo 0 1) {H : Set (ℝ × AssignedPair n)} (hH : MeasurableSet H) :
    marksProfileMeasure n (n + k)
      {p | ∃ m : Matching n (n + k),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        assignedShape (discountedAssigned q (assignedCells m p)) ∈ H} ≤
      referenceFactor n k q *
        ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H) := by
  let E (m : Matching n (n + k)) : Set (MarksProfile n (n + k)) :=
    {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
      assignedShape (discountedAssigned q (assignedCells m p)) ∈ H}
  let C := assignedCube n q ×ˢ assignedCube n q
  have hC : MeasurableSet C := (measurableSet_assignedCube n q).prod (measurableSet_assignedCube n q)
  have hbox (z) (hz : z ∈ C) :
      (∀ i, z.1 i ∈ Ico (0 : ℝ) 1) ∧ (∀ i, z.2 i ∈ Ico (0 : ℝ) 1) :=
    ⟨fun i ↦ ⟨(hz.1 i (mem_univ i)).1, (hz.1 i (mem_univ i)).2.trans_lt hq.2⟩,
      fun i ↦ ⟨(hz.2 i (mem_univ i)).1, (hz.2 i (mem_univ i)).2.trans_lt hq.2⟩⟩
  have he : {p | ∃ m : Matching n (n + k),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        assignedShape (discountedAssigned q (assignedCells m p)) ∈ H} = ⋃ m, E m := by
    ext p
    simp [E]
  rw [he]
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Matching n (n + k),
        (ENNReal.ofReal q⁻¹ ^ n * ENNReal.ofReal q⁻¹ ^ n) *
          (↑(n ^ 2 + 1 : ℕ) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) *
            ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H)) := by
      apply Finset.sum_le_sum
      intro m _
      exact (measure_stable_assigned_le_integral m ⟨hq.1, hq.2.le⟩
        (hH.preimage (measurable_assignedShape n))).trans
        (mul_le_mul_right (weightedVolume_shape_le hn hC hbox hH) _)
    _ = _ := by simp [referenceFactor, nsmul_eq_mul, mul_assoc]

/-- The fixed-injection bound summed over all injections. This version leaves
the assigned-mark integral explicit. -/
theorem measure_exists_stable_assigned_le {n k : ℕ} {q : ℝ}
    (hq : q ∈ Ioc 0 1) {A : Set (AssignedPair n)} (hA : MeasurableSet A) :
    marksProfileMeasure n (n + k)
      {p | ∃ m : Matching n (n + k),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        discountedAssigned q (assignedCells m p) ∈ A} ≤
      ↑(Fintype.card (Matching n (n + k))) *
        ((ENNReal.ofReal q⁻¹ ^ n * ENNReal.ofReal q⁻¹ ^ n) *
          ∫⁻ z in (assignedCube n q ×ˢ assignedCube n q) ∩ A,
            ENNReal.ofReal (stabilityKernel z.1 z.2) ∂(assignedVolume n).prod (assignedVolume n)) := by
  let E (m : Matching n (n + k)) : Set (MarksProfile n (n + k)) :=
    {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
      discountedAssigned q (assignedCells m p) ∈ A}
  have he : {p | ∃ m : Matching n (n + k),
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        discountedAssigned q (assignedCells m p) ∈ A} = ⋃ m, E m := by
    ext p
    simp [E]
  rw [he]
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun m _ ↦ measure_stable_assigned_le_integral m hq hA).trans_eq
    (by simp [nsmul_eq_mul])

end MarketFirstBridge.UniformGeometry
