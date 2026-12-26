/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.TargetFourUniformLaw
public import MarketFirstBridge.UniformGeometry.RankSumBounds
public import MarketFirstBridge.UniformGeometry.Statement

/-! # Identifying partner rank with the sum of off-assignment comparisons -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory Set SwitchingCostMatching TargetFour

/-- Number of off-assignment beats, with the assigned partner's unit rank
contribution excluded on both sides. -/
noncomputable def rankIncrement {n w : ℕ} {m : Matching n w} (b : Bool)
    (d : Fin n → MarksCell) (z : OffAssignment m → MarksCell) : ℝ :=
  ∑ e : OffAssignment m, (if b then workerBeat d e else firmBeat d e).indicator
    (1 : MarksCell → ℝ) (z e)

theorem measurable_rankIncrement {n w : ℕ} (m : Matching n w) (b : Bool) :
    Measurable (fun z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) ↦
      rankIncrement b z.1 z.2) := by
  classical
  unfold rankIncrement
  apply Finset.measurable_fun_sum
  intro e _
  simp only [indicator_apply, Pi.one_apply]
  apply Measurable.ite _ measurable_const measurable_const
  cases b
  · change MeasurableSet {z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) |
      z.2 e ∈ firmBeat z.1 e}
    unfold firmBeat
    simp only [mem_prod, mem_Iic, mem_univ, and_true]
    exact measurableSet_le (by fun_prop) (by fun_prop)
  · change MeasurableSet {z : (Fin n → MarksCell) × (OffAssignment m → MarksCell) |
      z.2 e ∈ workerBeat z.1 e}
    by_cases h : ∃ k, m k = e.val.2
    · simp_rw [workerBeat_of_matched _ e h.choose_spec, mem_prod, mem_Iic, mem_univ, true_and]
      exact measurableSet_le (by fun_prop) (by fun_prop)
    · simp [workerBeat_of_unmatched _ e h]

/-- Firm rank is one plus the number of competitors on the lower-mark side
of the assigned firm's mark, summed over the firms. -/
theorem firmRankSum_eq_increment {n w : ℕ} (p : Profile n w) (m : Matching n w)
    (hp : ∀ ij, 0 ≤ p ij) :
    (Imbalanced.firmRankSum p m : ℝ) = n + rankIncrement false (assignedCells m
      (profileUniformMarks p)) (splitAssignedCells m (profileUniformMarks p)).2 := by
  classical
  let f (i : Fin n) (j : Fin w) : ℝ :=
    if p (false, i, m i) ≤ p (false, i, j) then 1 else 0
  have hcast : (Imbalanced.firmRankSum p m : ℝ) = ∑ i, ∑ j, f i j := by
    simp only [Imbalanced.firmRankSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p (false, i, m i) ≤ p (false, i, j) <;> simp [f, h]
  rw [hcast]
  unfold rankIncrement
  rw [← (offCellEquiv m).sum_comp, Fintype.sum_sigma]
  have hEq (i : Fin n) (j : {j : Fin w // j ≠ m i}) :
      (firmBeat (assignedCells m (profileUniformMarks p)) (offCellEquiv m ⟨i, j⟩)).indicator
        (1 : MarksCell → ℝ) ((splitAssignedCells m (profileUniformMarks p)).2
          (offCellEquiv m ⟨i, j⟩)) = f i j := by
    simp only [firmBeat, offCellEquiv, splitAssignedCells, assignedCells, profileUniformMarks,
      indicator_apply, mem_prod, mem_Iic, mem_univ, and_true, Pi.one_apply, f]
    change (if (uniformMark (p (false, i, j)) : ℝ) ≤ uniformMark (p (false, i, m i))
      then (1 : ℝ) else 0) = _
    rw [coe_uniformMark_of_nonneg (hp _), coe_uniformMark_of_nonneg (hp _)]
    simp only [Real.exp_le_exp, neg_le_neg_iff]
  simp only [Bool.false_eq_true, ↓reduceIte, hEq]
  have hsum (i : Fin n) : ∑ j : {j : Fin w // j ≠ m i}, f i j =
      ∑ j ∈ Finset.univ.erase (m i), f i j := by
    have he : (Finset.univ : Finset (Fin w)).subtype (fun j ↦ j ≠ m i) = Finset.univ := by
      ext j
      simp
    rw [← he, Finset.sum_subtype_eq_sum_filter (f i), ← Finset.filter_ne]
    simp only [ne_comm]
  simp only [hsum]
  have hdiag (i : Fin n) : f i (m i) = 1 := by simp [f]
  have hs (i : Fin n) : (∑ j, f i j) = 1 + ∑ j ∈ Finset.univ.erase (m i), f i j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (m i)), hdiag, add_comm]
  calc
    _ = ∑ i : Fin n, (1 + ∑ j ∈ Finset.univ.erase (m i), f i j) :=
      Finset.sum_congr rfl fun i _ ↦ hs i
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Worker rank is counted only for matched workers, hence vacancy cells
contribute zero to the corresponding sum of comparisons. -/
theorem workerRankSum_eq_increment {n w : ℕ} (p : Profile n w) (m : Matching n w)
    (hp : ∀ ij, 0 ≤ p ij) :
    (Imbalanced.matchedWorkerRankSum p m : ℝ) = n + rankIncrement true
      (assignedCells m (profileUniformMarks p)) (splitAssignedCells m (profileUniformMarks p)).2 := by
  classical
  let P := profileUniformMarks p
  let d := assignedCells m P
  let z := (splitAssignedCells m P).2
  let f (i k : Fin n) : ℝ := if p (true, k, m k) ≤ p (true, i, m k) then 1 else 0
  let B (e : OffAssignment m) := (workerBeat d e).indicator (1 : MarksCell → ℝ) (z e)
  let E := Finset.univ.map (matchedOffCells m)
  have he : (∑ e : OffAssignment m, B e) = ∑ e ∈ E, B e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have h : ¬∃ i, m i = e.val.2 := by
      rintro ⟨i, hi⟩
      have hn : i ≠ e.val.1 := fun h ↦ e.property (h ▸ hi).symm
      exact he (Finset.mem_map.mpr ⟨⟨e.val.1, i, hn⟩, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl hi)⟩)
    simp [B, workerBeat_of_unmatched d e h]
  have hB (i : Fin n) (j : {j : Fin n // j ≠ i}) : B (matchedOffCells m ⟨i, j⟩) = f i j := by
    rw [show B (matchedOffCells m ⟨i, j⟩) =
      (workerBeat d (matchedOffCells m ⟨i, j⟩)).indicator (1 : MarksCell → ℝ)
        (z (matchedOffCells m ⟨i, j⟩)) from rfl, workerBeat_of_matched d _ (k := j) rfl]
    simp only [z, d, P, f, matchedOffCells, splitAssignedCells, assignedCells, profileUniformMarks,
      indicator_apply, mem_prod, mem_Iic, mem_univ, true_and, Pi.one_apply]
    change (if (uniformMark (p (true, i, m j)) : ℝ) ≤ uniformMark (p (true, j, m j))
      then (1 : ℝ) else 0) = _
    rw [coe_uniformMark_of_nonneg (hp _), coe_uniformMark_of_nonneg (hp _)]
    simp only [Real.exp_le_exp, neg_le_neg_iff]
  have hcast : (Imbalanced.matchedWorkerRankSum p m : ℝ) = ∑ k, ∑ i, f i k := by
    simp only [Imbalanced.matchedWorkerRankSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p (true, k, m k) ≤ p (true, i, m k) <;> simp [f, h]
  change (Imbalanced.matchedWorkerRankSum p m : ℝ) = n + ∑ e : OffAssignment m, B e
  rw [he, sum_matchedOff, hcast]
  simp_rw [hB, sum_ne_subtype, ← Finset.filter_ne, Finset.sum_filter]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0) =
      ∑ j : Fin n, ∑ i : Fin n, if i ≠ j then f i j else 0 := Finset.sum_comm
  rw [hswap]
  have hrow (j : Fin n) : (∑ i, f i j) = 1 + ∑ i, if i ≠ j then f i j else 0 := by
    have hmask := (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ i ≠ j) (f := fun i ↦ f i j)).symm
    rw [hmask, show Finset.univ.filter (fun i : Fin n ↦ i ≠ j) = Finset.univ.erase j by ext i; simp]
    conv_lhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp [f, add_comm]
  calc
    _ = ∑ j : Fin n, (1 + ∑ i, if i ≠ j then f i j else 0) :=
      Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = _ := by simp [Finset.sum_add_distrib]

end MarketFirstBridge.UniformGeometry
