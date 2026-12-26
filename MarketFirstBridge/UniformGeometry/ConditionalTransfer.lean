/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RankMeans
public import MarketFirstBridge.UniformGeometry.FirstMoment

/-!
# From conditional probabilities to a uniform market bound

A tail bound for every assigned array is multiplied by the stability
probability before integration. The finite union then covers all stable
injections in the market.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set TargetFour SwitchingCostMatching StableCountSeparation
open scoped ENNReal

/-- The no-block rectangles form a measurable event in the joint assigned
and unassigned coordinates. -/
theorem measurableSet_jointNoBlock {n w : ℕ} (m : Matching n w) (q : ℝ) :
    MeasurableSet {z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) |
      ∀ e, z.2 e ∈ noBlockCell m q z.1 e} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  change MeasurableSet {z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) |
    ((z.2 e).1 : ℝ) < q * (z.1 e.val.1).1 ∧
      ∀ i, m i = e.val.2 → ((z.2 e).2 : ℝ) < q * (z.1 i).2}ᶜ
  apply MeasurableSet.compl
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter (MeasurableSet.iInter fun i ↦ ?_)
  by_cases hi : m i = e.val.2
  · simpa only [hi, true_implies] using
      (measurableSet_lt (by fun_prop) (by fun_prop) :
        MeasurableSet {z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) |
          ((z.2 e).2 : ℝ) < q * (z.1 i).2})
  · simp [hi]

private theorem stable_split_iff {n w : ℕ} (m : Matching n w) (q : ℝ) (p : MarksProfile n w) :
    MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ↔
      ∀ e, (splitAssignedCells m p).2 e ∈ noBlockCell m q (splitAssignedCells m p).1 e := by
  constructor
  · intro hs e hb
    exact hs e.val.1 e.val.2 e.property hb.1
      (fun k hk ↦ by simpa only [splitAssignedCells, assignedCells, hk] using hb.2 k hk)
  · intro hs i j hij hx hy
    refine hs ⟨(i, j), hij⟩ ⟨hx, ?_⟩
    intro k hk
    simpa only [splitAssignedCells, assignedCells, hk] using (hy k hk)

/-- For a fixed injection a conditional tail bound is weighted by its stability
probability when transferred to the unconditional market. -/
theorem measure_stable_split_le {n w : ℕ} (m : Matching n w) {q : ℝ} (hq : q ∈ Ioo 0 1)
    {B : Set ((Fin n → MarksCell) × (OffAssignment m → MarksCell))}
    (hB : MeasurableSet B) {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (hBound : ∀ d, (Measure.pi fun e : OffAssignment m ↦
      ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)) (Prod.mk d ⁻¹' B) ≤ v) :
    marksProfileMeasure n w {p |
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        splitAssignedCells m p ∈ B} ≤
      v * marksProfileMeasure n w {p |
        MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m} := by
  let E : Set ((Fin n → MarksCell) × (OffAssignment m → MarksCell)) :=
    B ∩ {z | ∀ e, z.2 e ∈ noBlockCell m q z.1 e}
  have hE : MeasurableSet E := hB.inter (measurableSet_jointNoBlock m q)
  have hp : splitAssignedCells m ⁻¹' E = {p |
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        splitAssignedCells m p ∈ B} := by
    ext p
    simp only [E, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    exact and_comm.trans ((stable_split_iff m q p).symm.and Iff.rfl)
  have hs : {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m} =
      {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        assignedCells m p ∈ univ} := by ext p; simp
  rw [← hp, (measurePreserving_splitAssignedCells m).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE, hs,
    marksProfileMeasure_stable_assignedCells_eq_lintegral m q univ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_const_mul' _ _ hv]
  apply lintegral_mono
  intro d
  change (Measure.pi fun _ : OffAssignment m ↦ marksCellMeasure) (Prod.mk d ⁻¹' E) ≤
    v * ∏ e : OffAssignment m, marksCellMeasure (noBlockCell m q d e)
  rw [show Prod.mk d ⁻¹' E = (Prod.mk d ⁻¹' B) ∩ univ.pi (noBlockCell m q d) by
    ext z; simp [E]]
  rw [restrict_offAssignment_apply m q d (hB.preimage measurable_prodMk_left)
    (noBlockCell_measure_ne_zero hq d), mul_comm v]
  exact mul_le_mul_right (hBound d) _

/-- The conditional comparison summed over all possible stable injections. -/
theorem measure_exists_stable_split_le {n k : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ∈ Ioo 0 1)
    {B : (m : Matching n (n + k)) → Set ((Fin n → MarksCell) × (OffAssignment m → MarksCell))}
    (hB : ∀ m, MeasurableSet (B m)) {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (hBound : ∀ m d, (Measure.pi fun e : OffAssignment m ↦
      ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)) (Prod.mk d ⁻¹' B m) ≤ v) :
    marksProfileMeasure n (n + k) {p | ∃ m : Matching n (n + k),
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        splitAssignedCells m p ∈ B m} ≤ v * referenceFactor n k q := by
  let E (m : Matching n (n + k)) : Set (MarksProfile n (n + k)) := {p |
    MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
      splitAssignedCells m p ∈ B m}
  have hEq : {p | ∃ m : Matching n (n + k),
      MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
        splitAssignedCells m p ∈ B m} = ⋃ m, E m := by ext p; simp [E]
  rw [hEq]
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Matching n (n + k), v * ((ENNReal.ofReal q⁻¹ ^ n * ENNReal.ofReal q⁻¹ ^ n) *
        (↑(n ^ 2 + 1 : ℕ) * ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n))) := by
      apply Finset.sum_le_sum
      intro m _
      refine (measure_stable_split_le m hq (hB m) hv (hBound m)).trans ?_
      apply mul_le_mul_right
      have h := measure_stable_assigned_le_integral m ⟨hq.1, hq.2.le⟩
        (A := univ) MeasurableSet.univ
      simp only [mem_univ, and_true, inter_univ] at h
      refine h.trans (mul_le_mul_right ?_ _)
      let C := assignedCube n q ×ˢ assignedCube n q
      have hC : MeasurableSet C :=
        (measurableSet_assignedCube n q).prod (measurableSet_assignedCube n q)
      have hbox (z) (hz : z ∈ C) :
          (∀ i, z.1 i ∈ Ico (0 : ℝ) 1) ∧ (∀ i, z.2 i ∈ Ico (0 : ℝ) 1) :=
        ⟨fun i ↦ ⟨(hz.1 i (mem_univ i)).1, (hz.1 i (mem_univ i)).2.trans_lt hq.2⟩,
          fun i ↦ ⟨(hz.2 i (mem_univ i)).1, (hz.2 i (mem_univ i)).2.trans_lt hq.2⟩⟩
      simpa only [preimage_univ, inter_univ, measure_univ, mul_one] using
        (weightedVolume_shape_le (H := univ) hn hC hbox MeasurableSet.univ)
    _ = _ := by
      simp only [referenceFactor, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [mul_assoc, mul_left_comm]

end MarketFirstBridge.UniformGeometry
