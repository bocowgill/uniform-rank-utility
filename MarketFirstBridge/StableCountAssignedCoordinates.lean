/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.TargetFourAssignmentLaw
public import MarketFirstBridge.StableCountTransport

/-! # The law of the discounted assigned marks -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- The cube for one side's assigned marks, after discounting. -/
def assignedCube (n : ℕ) (a : ℝ) : Set (AssignedVector n) :=
  univ.pi fun _ ↦ Icc 0 a

theorem measurableSet_assignedCube (n : ℕ) (a : ℝ) :
    MeasurableSet (assignedCube n a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private theorem map_cube (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi (fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1))).map
      (fun x i ↦ a * x i) =
      (ENNReal.ofReal a⁻¹ ^ n) • (assignedVolume n).restrict (assignedCube n a) := by
  let f : AssignedVector n → AssignedVector n := fun x i ↦ a * x i
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' assignedCube n a = assignedCube n 1 := by
    ext x
    change (∀ i ∈ (univ : Set (Fin n)), 0 ≤ a * x i ∧ a * x i ≤ a) ↔
      ∀ i ∈ (univ : Set (Fin n)), 0 ≤ x i ∧ x i ≤ 1
    have hle (y : ℝ) : a * y ≤ a ↔ y ≤ 1 := by
      constructor
      · intro h
        exact le_of_mul_le_mul_left (by simpa using h : a * y ≤ a * 1) ha
      · intro h
        simpa using mul_le_mul_of_nonneg_left h ha.le
    simp [mul_nonneg_iff_of_pos_left ha, hle]
  have hrest : Measure.pi (fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)) =
      (assignedVolume n).restrict (assignedCube n 1) := by
    unfold assignedVolume assignedCube
    rw [Measure.restrict_pi_pi]
    simp [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ hx ↦ hx.1)]
  rw [hrest, ← hpre, ← Measure.restrict_map hf (measurableSet_assignedCube n a)]
  have hscale := TargetFour.Paper.map_orthant_mul (ι := Fin n) ha
  change (Measure.map f (assignedVolume n)).restrict (assignedCube n a) = _
  rw [show Measure.map f (assignedVolume n) = (ENNReal.ofReal a⁻¹ ^ n) • assignedVolume n by
    simpa only [Fintype.card_fin, f, assignedVolume] using hscale, Measure.restrict_smul]

/-- Discount the marks on an array of assigned cells. -/
def discountedAssigned {n : ℕ} (a : ℝ) (u : Fin n → MarksCell) : AssignedPair n :=
  (fun i ↦ a * (u i).1.val, fun i ↦ a * (u i).2.val)

theorem measurable_discountedAssigned (n : ℕ) (a : ℝ) :
    Measurable (discountedAssigned (n := n) a) := by unfold discountedAssigned; fun_prop

theorem map_discountedAssigned (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi (fun _ : Fin n ↦ marksCellMeasure)).map (discountedAssigned a) =
      (ENNReal.ofReal a⁻¹ ^ n * ENNReal.ofReal a⁻¹ ^ n) •
        ((assignedVolume n).prod (assignedVolume n)).restrict
          (assignedCube n a ×ˢ assignedCube n a) := by
  let μ : Measure (Fin n → unitInterval) := Measure.pi fun _ ↦ volume
  let ν : Measure (AssignedVector n) := Measure.pi fun _ ↦ volume.restrict (Icc 0 1)
  let coeMarks (x : Fin n → unitInterval) (i : Fin n) : ℝ := (x i).val
  have hcoe : MeasurePreserving coeMarks μ ν :=
    measurePreserving_pi _ _ fun _ ↦ unitInterval.measurePreserving_subtypeVal
  have hsplit : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval (Fin n))
      (Measure.pi fun _ : Fin n ↦ marksCellMeasure) (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have h := (hcoe.prod hcoe).comp hsplit
  let disc (x : AssignedVector n) (i : Fin n) := a * x i
  have hd : Measurable disc := by unfold disc; fun_prop
  change Measure.map (Prod.map disc disc ∘ (Prod.map coeMarks coeMarks ∘
    MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval (Fin n))) _ = _
  rw [← Measure.map_map (hd.prodMap hd) h.measurable, h.map_eq, ← Measure.map_prod_map _ _ hd hd]
  have hm : Measure.map disc ν = _ := map_cube n ha
  rw [hm, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← Measure.prod_restrict]

end MarketFirstBridge.StableCountSeparation
