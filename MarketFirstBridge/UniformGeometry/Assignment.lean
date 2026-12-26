/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountAssignedCoordinates

/-!
# The assigned-mark bound for an arbitrary injection

Nonblocking factors from unmatched workers are at most one. Dropping
these factors leaves the stability kernel from the balanced calculation,
regardless of which workers the injection matches.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory Set SwitchingCostMatching TargetFour StableCountSeparation
open scoped ENNReal

/-- Off-assignment cells whose worker is matched, indexed by both assigned firms. -/
def matchedOffCells {n w : ℕ} (m : Matching n w) :
    (Σ i : Fin n, {j : Fin n // j ≠ i}) ↪ OffAssignment m where
  toFun e := ⟨(e.1, m e.2), fun h ↦ e.2.property (m.injective h)⟩
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := congrArg (fun e : OffAssignment m ↦ e.val.1) h
    subst i'
    have hj : j = j' := Subtype.ext
      (m.injective (congrArg (fun e : OffAssignment m ↦ e.val.2) h))
    rw [hj]

/-- The conditional probability of stability is bounded by the off-diagonal
matched-worker kernel, for any number of vacancies. -/
theorem offAssignment_product_le {n w : ℕ} (m : Matching n w)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (d : Fin n → MarksCell) :
    (∏ e : OffAssignment m, marksCellMeasure (noBlockCell m q d e)) ≤
      ENNReal.ofReal (stabilityKernel (discountedAssigned q d).1 (discountedAssigned q d).2) := by
  classical
  let f (e : OffAssignment m) := marksCellMeasure (noBlockCell m q d e)
  let e := matchedOffCells m
  calc
    (∏ i : OffAssignment m, f i) ≤ ∏ i ∈ Finset.univ.map e, f i := by
      exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
        (fun _ _ ↦ zero_le) (fun _ _ _ ↦ prob_le_one)
    _ = ∏ i, ∏ j : {j : Fin n // j ≠ i}, f (e ⟨i, j⟩) := by
      rw [Finset.prod_map, Fintype.prod_sigma]
    _ = _ := by
      have h (i : Fin n) (j : {j : Fin n // j ≠ i}) :
          f (e ⟨i, j⟩) = ENNReal.ofReal (1 - q * (d i).1.val * (q * (d j).2.val)) := by
        rw [show f (e ⟨i, j⟩) = ENNReal.ofReal (marksCellMeasure.real
          (noBlockCell m q d (e ⟨i, j⟩))) from
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
        rw [measureReal_noBlockCell_matched m q d (e ⟨i, j⟩) hq j rfl]
        congr 1
        change 1 - q ^ 2 * (d i).1.val * (d j).2.val = _
        ring
      have hfactor (i j : Fin n) : 0 ≤ 1 - q * (d i).1.val * (q * (d j).2.val) := by
        have hi := (d i).1.property
        have hj := (d j).2.property
        have hqi := (mul_le_of_le_one_left hi.1 hq.2).trans hi.2
        have hqj := (mul_le_of_le_one_left hj.1 hq.2).trans hj.2
        exact sub_nonneg.mpr ((mul_le_of_le_one_left (mul_nonneg hq.1 hj.1) hqi).trans hqj)
      unfold stabilityKernel discountedAssigned
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Finset.prod_nonneg
        (fun _ _ ↦ hfactor _ _))]
      apply Finset.prod_congr rfl
      intro i _
      simp_rw [h]
      change (∏ j : {j : Fin n // j ≠ i},
        ENNReal.ofReal (1 - q * (d i).1.val * (q * (d j).2.val))) = _
      have hsub : (Finset.univ : Finset (Fin n)).subtype (fun j ↦ j ≠ i) = Finset.univ := by
        ext j
        simp
      rw [← hsub, Finset.prod_subtype_eq_prod_filter
        (fun j ↦ ENNReal.ofReal (1 - q * (d i).1.val * (q * (d j).2.val))),
        ← Finset.filter_ne, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hfactor i j)]
      simp only [ne_comm]

/-- An assigned-mark event for a fixed injection has mass bounded by the balanced
kernel integral on the discounted cube. -/
theorem measure_stable_assigned_le_integral {n w : ℕ} (m : Matching n w)
    {q : ℝ} (hq : q ∈ Ioc 0 1) {A : Set (AssignedPair n)} (hA : MeasurableSet A) :
    marksProfileMeasure n w
      {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        discountedAssigned q (assignedCells m p) ∈ A} ≤
      (ENNReal.ofReal q⁻¹ ^ n * ENNReal.ofReal q⁻¹ ^ n) *
        ∫⁻ z in (assignedCube n q ×ˢ assignedCube n q) ∩ A,
          ENNReal.ofReal (stabilityKernel z.1 z.2) ∂(assignedVolume n).prod (assignedVolume n) := by
  let D := discountedAssigned (n := n) q
  let F (z : AssignedPair n) := ENNReal.ofReal (stabilityKernel z.1 z.2)
  have hD := measurable_discountedAssigned n q
  have hF : Measurable F := by unfold F stabilityKernel; fun_prop
  change marksProfileMeasure n w
    {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
      assignedCells m p ∈ D ⁻¹' A} ≤ _
  rw [marksProfileMeasure_stable_assignedCells_eq_lintegral m q (D ⁻¹' A) (hD hA)]
  calc
    _ ≤ ∫⁻ d in D ⁻¹' A, F (D d) ∂Measure.pi (fun _ : Fin n ↦ marksCellMeasure) :=
      lintegral_mono fun d ↦ offAssignment_product_le m ⟨hq.1.le, hq.2⟩ d
    _ = _ := by
      rw [← setLIntegral_map hA hF hD, map_discountedAssigned n hq.1,
        Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
        Measure.restrict_restrict hA, inter_comm]

end MarketFirstBridge.UniformGeometry
