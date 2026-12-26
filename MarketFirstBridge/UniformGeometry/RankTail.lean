/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Bernoulli
public import MarketFirstBridge.UniformGeometry.ConditionalTransfer
public import MarketFirstBridge.UniformGeometry.RankCounts
public import MarketFirstBridge.UniformGeometry.RankErrorArithmetic

/-! # Uniform first-moment bound for relative rank errors on the good mark region -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- Sum of assigned marks on the chosen side. -/
noncomputable def assignedMarkSum {n : ℕ} (b : Bool) (d : Fin n → MarksCell) : ℝ :=
  ∑ i, if b then (d i).2.val else (d i).1.val

theorem measurable_assignedMarkSum (n : ℕ) (b : Bool) :
    Measurable (assignedMarkSum (n := n) b) := by
  cases b <;> unfold assignedMarkSum <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem assignedMarkSum_nonneg {n : ℕ} (b : Bool) (d : Fin n → MarksCell) :
    0 ≤ assignedMarkSum b d := by
  unfold assignedMarkSum
  cases b
  · exact Finset.sum_nonneg fun i _ ↦ (d i).1.property.1
  · exact Finset.sum_nonneg fun i _ ↦ (d i).2.property.1

/-- The assigned region used to apply the conditional rank concentration. -/
def goodAssignedMarks {n : ℕ} (h : ℝ) (d : Fin n → MarksCell) : Prop :=
  assignedMarkSum false d ≤ h * n / 4 ∧
    assignedMarkSum true d ≤ h * n / 4 ∧
      (n : ℝ) / 2 ≤ assignedMarkSum false d * assignedMarkSum true d

theorem measurableSet_goodAssignedMarks (n : ℕ) (h : ℝ) :
    MeasurableSet {d : Fin n → MarksCell | goodAssignedMarks h d} := by
  unfold goodAssignedMarks
  rw [Set.ofPred_and, Set.ofPred_and]
  exact (measurableSet_le (measurable_assignedMarkSum n false) measurable_const).inter
    ((measurableSet_le (measurable_assignedMarkSum n true) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_assignedMarkSum n false).mul
        (measurable_assignedMarkSum n true))))

/-- A rank error event in the split assigned and unassigned coordinates. -/
def goodMarkRankError {n w : ℕ} (m : Matching n w) (b : Bool) (h : ℝ) :
    Set ((Fin n → MarksCell) × (OffAssignment m → MarksCell)) :=
  {z | goodAssignedMarks h z.1 ∧
    5 * h < |((n + rankIncrement b z.1 z.2) / n) / assignedMarkSum b z.1 - 1|}

theorem measurableSet_goodMarkRankError {n w : ℕ} (m : Matching n w) (b : Bool) (h : ℝ) :
    MeasurableSet (goodMarkRankError m b h) := by
  unfold goodMarkRankError
  rw [Set.ofPred_and]
  refine ((measurableSet_goodAssignedMarks n h).preimage measurable_fst).inter ?_
  exact measurableSet_lt measurable_const
    (((((measurable_rankIncrement m b).const_add _).div_const _).div
      ((measurable_assignedMarkSum n b).comp measurable_fst)).sub_const _).abs

private theorem rank_mean_cutoffs {n k : ℕ} {m : Matching n (n + k)} {q h : ℝ}
    (hn : 0 < n) (hq : q ∈ Ioo 0 1) (hh : 0 < h) (hh' : h ≤ 1 / 16)
    (hN : 1 ≤ h * n) (hK : (k : ℝ) ≤ h * n)
    (d : Fin n → MarksCell) (hd : goodAssignedMarks h d) (b : Bool) :
    let μ := if b then workerRankMean (m := m) q d else firmRankMean (m := m) q d
    let S := assignedMarkSum b d
    1 / S ≤ h ∧ (n : ℝ) / 2 ≤ μ ∧ (1 - 2 * h) * ((n : ℝ) * S) ≤ μ ∧
      μ ≤ (1 + h) * ((n : ℝ) * S) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnk : 1 ≤ n + k := by omega
  have hμ := conditional_rank_mean_bounds (m := m) hq d
  simp only [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_sub hnk, Nat.cast_add, Nat.cast_one] at hμ
  have hS : 0 ≤ assignedMarkSum false d := assignedMarkSum_nonneg _ _
  have hT : 0 ≤ assignedMarkSum true d := assignedMarkSum_nonneg _ _
  cases b
  · have hhi : firmRankMean (m := m) q d ≤ (n + (k : ℝ)) * assignedMarkSum false d := by
      refine hμ.2.1.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hS
    exact rank_mean_arithmetic hnR (Nat.cast_nonneg k) hS hT ⟨hq.1.le, hq.2.le⟩ hh hh'
      hN hK hd.2.1 hd.2.2 hμ.1 hhi
  · have hhi : workerRankMean (m := m) q d ≤ (n + (k : ℝ)) * assignedMarkSum true d := by
      refine hμ.2.2.2.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT
    have hlo : (n - 1) * assignedMarkSum true d -
        q ^ 2 * assignedMarkSum true d * assignedMarkSum false d ≤ workerRankMean (m := m) q d := by
      rw [mul_right_comm]
      exact hμ.2.2.1
    exact rank_mean_arithmetic hnR (Nat.cast_nonneg k) hT hS ⟨hq.1.le, hq.2.le⟩ hh hh'
      hN hK hd.1 (by simpa only [mul_comm] using hd.2.2) hlo hhi

/-- On the good mark region the probability of any rank error is bounded by
the fixed-injection Chernoff rate times the expected-count upper factor. -/
theorem measure_exists_stable_goodMarkRankError_le {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 16) :
    ∃ c > (0 : ℝ), ∀ {n k : ℕ}, 0 < n → 1 ≤ h * n → (k : ℝ) ≤ h * n →
      ∀ {q : ℝ}, q ∈ Ioo 0 1 → ∀ b : Bool,
        marksProfileMeasure n (n + k) {p | ∃ m : Matching n (n + k),
          MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) q m ∧
            splitAssignedCells m p ∈ goodMarkRankError m b h} ≤
              ENNReal.ofReal (2 * Real.exp (-c * n)) * referenceFactor n k q := by
  obtain ⟨a, ha, htail⟩ := sum_independent_indicators_tail hh
  refine ⟨a / 2, by positivity, fun {n k} hn hN hK {q} hq b ↦ ?_⟩
  apply measure_exists_stable_split_le hn hq (fun m ↦ measurableSet_goodMarkRankError m b h)
    ENNReal.ofReal_ne_top
  intro m d
  let ν (e : OffAssignment m) := ProbabilityTheory.cond marksCellMeasure (noBlockCell m q d e)
  let : ∀ e, IsProbabilityMeasure (ν e) :=
    fun e ↦ cond_isProbabilityMeasure (noBlockCell_measure_ne_zero hq d e)
  by_cases hd : goodAssignedMarks h d
  · let A (e : OffAssignment m) := if b then workerBeat d e else firmBeat d e
    let μ := if b then workerRankMean (m := m) q d else firmRankMean (m := m) q d
    have hA (e : OffAssignment m) : MeasurableSet (A e) := by
      cases b
      · exact measurableSet_firmBeat d e
      · exact measurableSet_workerBeat d e
    have hsum : ∑ e, (ν e).real (A e) = μ := by cases b <;> rfl
    have hb := htail ν A hA
    dsimp only at hb
    rw [hsum] at hb
    have hs := rank_mean_cutoffs (m := m) hn hq hh hh' hN hK d hd b
    have hsp : 0 < assignedMarkSum b d := by
      have hprod := hd.2.2
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      cases b <;> apply lt_of_le_of_ne (assignedMarkSum_nonneg _ _) <;>
        intro he <;> rw [← he] at hprod <;> simp at hprod <;> linarith
    have hsub : Prod.mk d ⁻¹' goodMarkRankError m b h ⊆
        {z | h * μ < |rankIncrement b d z - μ|} := by
      intro z hz
      change goodAssignedMarks h d ∧
        5 * h < |((n + rankIncrement b d z) / n) / assignedMarkSum b d - 1| at hz
      by_contra hz'
      change ¬ h * μ < |rankIncrement b d z - μ| at hz'
      exact (not_lt_of_ge (rank_error_arithmetic (Nat.cast_pos.mpr hn) hsp hh hh'
        hs.1 hs.2.2.1 hs.2.2.2 (not_lt.mp hz'))) hz.2
    have hmass : (Measure.pi ν).real (Prod.mk d ⁻¹' goodMarkRankError m b h) ≤
        2 * Real.exp (-(a / 2) * n) := by
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hb.trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hμ : (n : ℝ) / 2 ≤ μ := hs.2.1
      nlinarith [mul_le_mul_of_nonneg_left hμ ha.le]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi ν) _)]
    exact ENNReal.ofReal_le_ofReal hmass
  · have he : Prod.mk d ⁻¹' goodMarkRankError m b h = ∅ := by
      ext z
      simp [goodMarkRankError, hd]
    simp [he]

end MarketFirstBridge.UniformGeometry
