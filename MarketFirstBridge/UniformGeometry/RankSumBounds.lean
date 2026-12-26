/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RankMeans

/-! # Summing the conditional rank bounds over all unassigned cells -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set TargetFour SwitchingCostMatching

def offCellEquiv {n w : ℕ} (m : Matching n w) :
    (Σ i : Fin n, {j : Fin w // j ≠ m i}) ≃ OffAssignment m where
  toFun e := ⟨(e.1, e.2), e.2.property⟩
  invFun e := ⟨e.val.1, ⟨e.val.2, e.property⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

theorem sum_matchedOff {n w : ℕ} {m : Matching n w} (f : OffAssignment m → ℝ) :
    ∑ e ∈ Finset.univ.map (matchedOffCells m), f e =
      ∑ i : Fin n, ∑ j : {j : Fin n // j ≠ i}, f (matchedOffCells m ⟨i, j⟩) := by
  rw [Finset.sum_map, Fintype.sum_sigma]

theorem sum_ne_subtype {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j : {j : Fin n // j ≠ i}, f j) = ∑ j ∈ Finset.univ.erase i, f j := by
  classical
  have h : (Finset.univ : Finset (Fin n)).subtype (fun j ↦ j ≠ i) = Finset.univ := by
    ext j
    simp
  rw [← h, Finset.sum_subtype_eq_sum_filter f, ← Finset.filter_ne]
  simp only [ne_comm]

private theorem sum_offDiagonal_snd {n : ℕ} (y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y j) = (↑(n - 1) : ℝ) * ∑ j, y j := by
  classical
  simp_rw [← Finset.filter_ne, Finset.sum_filter]
  rw [Finset.sum_comm]
  have he (j : Fin n) : (∑ i : Fin n, if i ≠ j then y j else 0) =
      (↑(n - 1) : ℝ) * y j := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun i : Fin n ↦ i ≠ j) = Finset.univ.erase j by ext i; simp,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [he, ← Finset.mul_sum]

private theorem sum_offDiagonal_fst {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, x i) = (↑(n - 1) : ℝ) * ∑ i, x i := by
  simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

private theorem sum_offDiagonal_mul_le {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * y j) ≤ (∑ i, x i) * ∑ j, y j := by
  simp_rw [← Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ hy j) (hx i)

/-- Mean of the firm rank increments under the product conditional law. -/
noncomputable def firmRankMean {n w : ℕ} {m : Matching n w} (q : ℝ) (d : Fin n → MarksCell) : ℝ :=
  ∑ e : OffAssignment m, (ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)).real
    (firmBeat d e)

/-- Mean of the worker rank increments under the product conditional law. -/
noncomputable def workerRankMean {n w : ℕ} {m : Matching n w} (q : ℝ) (d : Fin n → MarksCell) : ℝ :=
  ∑ e : OffAssignment m, (ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)).real
    (workerBeat d e)

/-- The conditional means differ from market size times the mark sums only
by the vacancy contribution and the mass of the removed rectangles. -/
theorem conditional_rank_mean_bounds {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) :
    let x : Fin n → ℝ := fun i ↦ (d i).1
    let y : Fin n → ℝ := fun i ↦ (d i).2
    let S := ∑ i, x i
    let T := ∑ i, y i
    (↑(n - 1) : ℝ) * S - q ^ 2 * S * T ≤ firmRankMean (m := m) q d ∧
      firmRankMean (m := m) q d ≤ (↑(w - 1) : ℝ) * S ∧
    (↑(n - 1) : ℝ) * T - q ^ 2 * S * T ≤ workerRankMean (m := m) q d ∧
      workerRankMean (m := m) q d ≤ (↑(n - 1) : ℝ) * T := by
  classical
  let x (i : Fin n) : ℝ := (d i).1
  let y (i : Fin n) : ℝ := (d i).2
  let F (e : OffAssignment m) :=
    (ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)).real (firmBeat d e)
  let W (e : OffAssignment m) :=
    (ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)).real (workerBeat d e)
  let E := Finset.univ.map (matchedOffCells m)
  have hF (e : OffAssignment m) : F e ≤ x e.val.1 := by
    by_cases h : ∃ k, m k = e.val.2
    · exact (conditional_rank_cell_matched hq d e h.choose_spec).1.2
    · exact (conditional_rank_cell_vacancy hq d e h).1.2
  have hW : (∑ e : OffAssignment m, W e) = ∑ e ∈ E, W e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    apply (conditional_rank_cell_vacancy hq d e _).2
    rintro ⟨k, hk⟩
    have hk' : k ≠ e.val.1 := by
      rintro rfl
      exact e.property hk.symm
    apply he
    exact Finset.mem_map.mpr ⟨⟨e.val.1, k, hk'⟩, Finset.mem_univ _,
      Subtype.ext (Prod.ext rfl hk)⟩
  have harea := sum_offDiagonal_mul_le (x := x) (y := y)
    (fun i ↦ (d i).1.property.1) (fun i ↦ (d i).2.property.1)
  simp_rw [← Finset.mul_sum] at harea
  have hfBound : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i - q ^ 2 * x i * y j)) ≥
      (↑(n - 1) : ℝ) * (∑ i, x i) - q ^ 2 * (∑ i, x i) * ∑ j, y j := by
    simp_rw [Finset.sum_sub_distrib, sum_offDiagonal_fst, mul_assoc, ← Finset.mul_sum]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left harea (sq_nonneg _)) _
  have hwBound : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (y j - q ^ 2 * x i * y j)) ≥
      (↑(n - 1) : ℝ) * (∑ j, y j) - q ^ 2 * (∑ i, x i) * ∑ j, y j := by
    simp_rw [Finset.sum_sub_distrib, sum_offDiagonal_snd, mul_assoc, ← Finset.mul_sum]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left harea (sq_nonneg _)) _
  change _ ≤ ∑ e, F e ∧ (∑ e, F e) ≤ _ ∧ _ ≤ ∑ e, W e ∧ (∑ e, W e) ≤ _
  refine ⟨hfBound.trans ?_, ?_, hwBound.trans ?_, ?_⟩
  · refine (show _ ≤ ∑ e ∈ E, F e from ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        fun _ _ _ ↦ ENNReal.toReal_nonneg)
    rw [sum_matchedOff]
    apply Finset.sum_le_sum
    intro i _
    rw [← sum_ne_subtype]
    exact Finset.sum_le_sum fun j _ ↦
      (conditional_rank_cell_matched hq d (matchedOffCells m ⟨i, j⟩) (k := j) rfl).1.1
  · refine (Finset.sum_le_sum fun e _ ↦ hF e).trans_eq ?_
    rw [← (offCellEquiv m).sum_comp (fun e ↦ x e.val.1), Fintype.sum_sigma]
    simp_rw [show ∀ (i : Fin n) (j : {j : Fin w // j ≠ m i}),
        x ((offCellEquiv m) ⟨i, j⟩).val.1 = x i from fun _ _ ↦ rfl,
      Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  · rw [hW, sum_matchedOff]
    apply Finset.sum_le_sum
    intro i _
    rw [← sum_ne_subtype]
    exact Finset.sum_le_sum fun j _ ↦
      (conditional_rank_cell_matched hq d (matchedOffCells m ⟨i, j⟩) (k := j) rfl).2.1
  · rw [hW, sum_matchedOff, ← sum_offDiagonal_snd]
    apply Finset.sum_le_sum
    intro i _
    rw [← sum_ne_subtype]
    exact Finset.sum_le_sum fun j _ ↦
      (conditional_rank_cell_matched hq d (matchedOffCells m ⟨i, j⟩) (k := j) rfl).2.2

end MarketFirstBridge.UniformGeometry
