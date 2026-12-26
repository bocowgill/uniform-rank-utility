/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Assignment
public import MarketFirstBridge.UniformGeometry.Conditional

/-! # Conditional rank means for a fixed stable injection -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set TargetFour SwitchingCostMatching

private def scaleMark {q : ℝ} (hq : q ∈ Ioo 0 1) (x : unitInterval) : unitInterval :=
  ⟨q * x.val, mul_nonneg hq.1.le x.property.1,
    (mul_le_of_le_one_left x.property.1 hq.2.le).trans x.property.2⟩

private theorem scaleMark_lt_one {q : ℝ} (hq : q ∈ Ioo 0 1) (x : unitInterval) :
    ((scaleMark hq x : unitInterval) : ℝ) < 1 := by
  change q * x.val < 1
  exact (mul_le_of_le_one_right hq.1.le x.property.2).trans_lt hq.2

private theorem scaleMark_le {q : ℝ} (hq : q ∈ Ioo 0 1) (x : unitInterval) :
    scaleMark hq x ≤ x :=
  mul_le_of_le_one_left x.property.1 hq.2.le

private theorem noBlock_eq_matched {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) (e : OffAssignment m) {k : Fin n} (hk : m k = e.val.2) :
    noBlockCell m q d e =
      (Iio (scaleMark hq (d e.val.1).1) ×ˢ Iio (scaleMark hq (d k).2))ᶜ := by
  ext z
  have h : (∀ i, m i = e.val.2 → (z.2 : ℝ) < q * (d i).2) ↔
      (z.2 : ℝ) < q * (d k).2 := by
    refine ⟨fun hz ↦ hz k hk, fun hz i hi ↦ ?_⟩
    obtain rfl : i = k := m.injective (hi.trans hk.symm)
    exact hz
  change (¬ ((z.1 : ℝ) < q * (d e.val.1).1 ∧
    ∀ i, m i = e.val.2 → (z.2 : ℝ) < q * (d i).2)) ↔
      ¬ ((z.1 : ℝ) < q * (d e.val.1).1 ∧ (z.2 : ℝ) < q * (d k).2)
  rw [h]

private theorem noBlock_eq_vacancy {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) (e : OffAssignment m) (hk : ¬ ∃ k, m k = e.val.2) :
    noBlockCell m q d e =
      (Iio (scaleMark hq (d e.val.1).1) ×ˢ (univ : Set unitInterval))ᶜ := by
  ext z
  have hn : ∀ i, m i ≠ e.val.2 := not_exists.mp hk
  change (¬ ((z.1 : ℝ) < q * (d e.val.1).1 ∧
    ∀ i, m i = e.val.2 → (z.2 : ℝ) < q * (d i).2)) ↔
      ¬ ((z.1 : ℝ) < q * (d e.val.1).1 ∧ True)
  simp [hn]

/-- Each off-assignment nonblocking set has positive mass at a discount strictly below one. -/
theorem noBlockCell_measure_ne_zero {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) (e : OffAssignment m) :
    marksCellMeasure (noBlockCell m q d e) ≠ 0 := by
  have hsub : Ici (scaleMark hq (d e.val.1).1) ×ˢ (univ : Set unitInterval) ⊆ noBlockCell m q d e :=
    fun _ hz hbad ↦ not_lt_of_ge hz.1 hbad.1
  have hpos : 0 < marksCellMeasure.real (Ici (scaleMark hq (d e.val.1).1) ×ˢ
      (univ : Set unitInterval)) := by
    rw [marksCellMeasure, measureReal_prod_prod, probReal_univ, mul_one,
      show Ici (scaleMark hq (d e.val.1).1) = (Iio (scaleMark hq (d e.val.1).1))ᶜ from
        (compl_Iio).symm,
      probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, unitInterval.volume_Iio,
      ENNReal.toReal_ofReal (scaleMark hq (d e.val.1).1).property.1]
    exact sub_pos.mpr (scaleMark_lt_one hq _)
  have h := measureReal_mono (μ := marksCellMeasure) hsub
  exact fun hz ↦ (not_le_of_gt hpos) (h.trans (by simp [measureReal_def, hz]))

/-- An off-assignment edge contributes one to firm rank when its mark beats
or ties the assigned mark. Exponential utility ties have probability zero. -/
def firmBeat {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell) (e : OffAssignment m) :
    Set MarksCell :=
  Iic (d e.val.1).1 ×ˢ univ

/-- An off-assignment edge contributes to worker rank only for a matched worker. -/
noncomputable def workerBeat {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell)
    (e : OffAssignment m) : Set MarksCell := by
  classical
  exact if h : ∃ k, m k = e.val.2 then univ ×ˢ Iic (d h.choose).2 else ∅

theorem measurableSet_firmBeat {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell)
    (e : OffAssignment m) : MeasurableSet (firmBeat d e) :=
  measurableSet_Iic.prod MeasurableSet.univ

theorem measurableSet_workerBeat {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell)
    (e : OffAssignment m) : MeasurableSet (workerBeat d e) := by
  unfold workerBeat
  split
  · exact MeasurableSet.univ.prod measurableSet_Iic
  · exact MeasurableSet.empty

theorem workerBeat_of_matched {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell)
    (e : OffAssignment m) {k : Fin n} (hk : m k = e.val.2) :
    workerBeat d e = univ ×ˢ Iic (d k).2 := by
  classical
  let h : ∃ i, m i = e.val.2 := ⟨k, hk⟩
  rw [workerBeat, dite_eq_left h, m.injective (h.choose_spec.trans hk.symm)]

theorem workerBeat_of_unmatched {n w : ℕ} {m : Matching n w} (d : Fin n → MarksCell)
    (e : OffAssignment m) (hk : ¬ ∃ k, m k = e.val.2) :
    workerBeat d e = ∅ := by
  classical
  rw [workerBeat, dite_eq_right hk]

/-- The two conditional beat probabilities in a matched off-assignment cell.
The lower bounds subtract the same rectangle area. -/
theorem conditional_rank_cell_matched {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) (e : OffAssignment m) {k : Fin n} (hk : m k = e.val.2) :
    let x : ℝ := (d e.val.1).1
    let y : ℝ := (d k).2
    let μ := ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)
    μ.real (firmBeat d e) ∈ Icc (x - q ^ 2 * x * y) x ∧
      μ.real (workerBeat d e) ∈ Icc (y - q ^ 2 * x * y) y := by
  dsimp
  rw [noBlock_eq_matched hq d e hk, firmBeat, workerBeat_of_matched d e hk]
  let a := scaleMark hq (d e.val.1).1
  let b := scaleMark hq (d k).2
  have hb : (b : ℝ) < 1 := scaleMark_lt_one hq _
  have ha : (a : ℝ) ≤ 1 := a.property.2
  have hab : (a : ℝ) * b < 1 :=
    (mul_le_of_le_one_left b.property.1 ha).trans_lt hb
  have he : (a : ℝ) * b = q ^ 2 * (d e.val.1).1.val * (d k).2.val := by
    change (q * (d e.val.1).1.val) * (q * (d k).2.val) = _
    ring
  have h := matchedCell_beatProbabilities (d e.val.1).1 (d k).2 a b
    (scaleMark_le hq _) (scaleMark_le hq _) hab
  dsimp at h
  rw [he] at h
  exact h

/-- Worker rank receives no increment from a vacancy cell, and the firm beat
probability is bounded above by the assigned mark. -/
theorem conditional_rank_cell_vacancy {n w : ℕ} {m : Matching n w} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (d : Fin n → MarksCell) (e : OffAssignment m) (hk : ¬ ∃ k, m k = e.val.2) :
    let μ := ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)
    μ.real (firmBeat d e) ∈ Icc 0 ((d e.val.1).1 : ℝ) ∧
      μ.real (workerBeat d e) = 0 := by
  dsimp
  rw [noBlock_eq_vacancy hq d e hk, firmBeat, workerBeat_of_unmatched d e hk, measureReal_empty]
  exact ⟨vacancyCell_beatProbability _ _ (scaleMark_le hq _) (scaleMark_lt_one hq _), rfl⟩

end MarketFirstBridge.UniformGeometry
