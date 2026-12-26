/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.ImbalancedExistence
public import MarketFirstBridge.Probability

/-!
# Ranks and utilities for injective matchings

Worker ranks are averaged over matched workers. Worker cardinal utility is averaged over
the entire worker population, with utility zero for each unmatched worker.
All definitions reuse `SwitchingCostMatching.Profile`, `Matching`, and `SwitchingCostMatching.IsStable`.
-/

@[expose] public section

namespace MarketFirstBridge.Imbalanced

open MeasureTheory SwitchingCostMatching
open scoped BigOperators

open scoped Classical in
/-- The finite set of injections stable at the given switching cost. -/
noncomputable def stableMatchings {n w : ℕ} (p : Profile n w) (ε : ℝ) :
    Finset (Matching n w) :=
  Finset.univ.filter fun m ↦ SwitchingCostMatching.IsStable p ε m

@[simp]
theorem mem_stableMatchings {n w : ℕ} (p : Profile n w) (ε : ℝ) (m : Matching n w) :
    m ∈ stableMatchings p ε ↔ SwitchingCostMatching.IsStable p ε m := by
  classical
  simp [stableMatchings]

/-- The stable set is nonempty when there are more workers and the cost is nonnegative. -/
theorem stableMatchings_nonempty {n w : ℕ} (p : Profile n w) (hcard : n < w)
    {ε : ℝ} (hε : 0 ≤ ε) : (stableMatchings p ε).Nonempty := by
  obtain ⟨m, hm⟩ := exists_isStable p hcard hε
  exact ⟨m, (mem_stableMatchings p ε m).mpr hm⟩

open scoped Classical in
/-- Firm total rank among all workers, including the assigned worker in each rank. -/
noncomputable def firmRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin w, if p (false, i, m i) ≤ p (false, i, j) then 1 else 0

open scoped Classical in
/-- Total rank over matched workers. Each matched worker `m i` ranks all firms. -/
noncomputable def matchedWorkerRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℕ :=
  ∑ i : Fin n, ∑ k : Fin n, if p (true, i, m i) ≤ p (true, k, m i) then 1 else 0

open scoped Classical in
/-- Assigned utility of worker `j`, with zero for an unmatched worker. -/
noncomputable def workerRealizedUtility {n w : ℕ} (p : Profile n w) (m : Matching n w)
    (j : Fin w) : ℝ :=
  ∑ i : Fin n, if m i = j then p (true, i, j) else 0

/-- A matched worker receives the utility of the assigned firm. -/
theorem workerRealizedUtility_at {n w : ℕ} (p : Profile n w) (m : Matching n w) (i : Fin n) :
    workerRealizedUtility p m (m i) = p (true, i, m i) := by
  classical
  simp [workerRealizedUtility, m.injective.eq_iff]

/-- An unmatched worker receives the specified outside utility zero. -/
theorem workerRealizedUtility_of_unmatched {n w : ℕ} (p : Profile n w) (m : Matching n w)
    (j : Fin w) (hj : j ∉ Set.range m) : workerRealizedUtility p m j = 0 := by
  classical
  have hi (i : Fin n) : m i ≠ j := fun h ↦ hj ⟨i, h⟩
  simp [workerRealizedUtility, hi]

/-- Total worker utility is the sum over assigned pairs; unmatched workers contribute zero. -/
theorem sum_workerRealizedUtility {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    ∑ j, workerRealizedUtility p m j = ∑ i, p (true, i, m i) := by
  classical
  unfold workerRealizedUtility
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Firm average rank over the `n` firms. -/
noncomputable def firmAverageRank {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  (firmRankSum p m : ℝ) / n

/-- Worker average rank over the `n` matched workers. -/
noncomputable def matchedWorkerAverageRank {n w : ℕ} (p : Profile n w)
    (m : Matching n w) : ℝ :=
  (matchedWorkerRankSum p m : ℝ) / n

/-- Mean assigned firm utility over all firms. -/
noncomputable def firmAverageUtility {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  (∑ i : Fin n, p (false, i, m i)) / n

/-- Mean worker utility over all `w` workers, including unmatched workers at utility zero. -/
noncomputable def workerAverageUtility {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  (∑ j : Fin w, workerRealizedUtility p m j) / w

theorem workerAverageUtility_eq_sum {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    workerAverageUtility p m = (∑ i : Fin n, p (true, i, m i)) / w := by
  unfold workerAverageUtility
  rw [sum_workerRealizedUtility]

/-- The larger of the two sides' average ranks, with worker ranks over matched workers. -/
noncomputable def rankCompromise {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  max (firmAverageRank p m) (matchedWorkerAverageRank p m)

/-- The smaller of the two population-average utilities, normalized by $\log n$. -/
noncomputable def utilityCompromise {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  min (firmAverageUtility p m / Real.log n) (workerAverageUtility p m / Real.log n)

/-- Every firm counts its assigned worker in its rank. -/
theorem le_firmRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    n ≤ firmRankSum p m := by
  classical
  unfold firmRankSum
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        1 = if p (false, i, m i) ≤ p (false, i, m i) then 1 else 0 := by simp
        _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin w ↦
            if p (false, i, m i) ≤ p (false, i, j) then (1 : ℕ) else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (m i))

/-- Every matched worker counts its assigned firm in its rank. -/
theorem le_matchedWorkerRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    n ≤ matchedWorkerRankSum p m := by
  classical
  unfold matchedWorkerRankSum
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        1 = if p (true, i, m i) ≤ p (true, i, m i) then 1 else 0 := by simp
        _ ≤ _ := Finset.single_le_sum
          (f := fun k : Fin n ↦
            if p (true, i, m i) ≤ p (true, k, m i) then (1 : ℕ) else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem one_le_firmAverageRank {n w : ℕ} (p : Profile n w) (m : Matching n w) (hn : 0 < n) :
    1 ≤ firmAverageRank p m := by
  unfold firmAverageRank
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  simpa using (Nat.cast_le.mpr (le_firmRankSum p m) : (n : ℝ) ≤ firmRankSum p m)

theorem one_le_matchedWorkerAverageRank {n w : ℕ} (p : Profile n w) (m : Matching n w)
    (hn : 0 < n) : 1 ≤ matchedWorkerAverageRank p m := by
  unfold matchedWorkerAverageRank
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  simpa using (Nat.cast_le.mpr (le_matchedWorkerRankSum p m) :
    (n : ℝ) ≤ matchedWorkerRankSum p m)

theorem one_le_rankCompromise {n w : ℕ} (p : Profile n w) (m : Matching n w) (hn : 0 < n) :
    1 ≤ rankCompromise p m :=
  (one_le_firmAverageRank p m hn).trans (le_max_left _ _)

theorem measurableSet_isStable (n w : ℕ) (ε : ℝ) (m : Matching n w) :
    MeasurableSet {p : Profile n w | SwitchingCostMatching.IsStable p ε m} := by
  apply Measurable.setOf
  unfold SwitchingCostMatching.IsStable SwitchingCostMatching.IsBlockingPair
  fun_prop (disch := exact measurable_pi_apply _)

theorem measurable_firmRankSum (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ firmRankSum p m) := by
  classical
  unfold firmRankSum
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const

theorem measurable_matchedWorkerRankSum (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ matchedWorkerRankSum p m) := by
  classical
  unfold matchedWorkerRankSum
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun k _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const

theorem measurable_rankCompromise (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ rankCompromise p m) :=
  ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ) / n)).comp
    (measurable_firmRankSum n w m)).max
    ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ) / n)).comp
      (measurable_matchedWorkerRankSum n w m))

theorem measurable_firmAverageUtility (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ firmAverageUtility p m) := by
  unfold firmAverageUtility
  exact (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_pi_apply (false, i, m i)).div measurable_const

theorem measurable_workerAverageUtility (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ workerAverageUtility p m) := by
  simp_rw [workerAverageUtility_eq_sum]
  exact (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_pi_apply (true, i, m i)).div measurable_const

theorem measurable_utilityCompromise (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ utilityCompromise p m) :=
  ((measurable_firmAverageUtility n w m).div measurable_const).min
    ((measurable_workerAverageUtility n w m).div measurable_const)

end MarketFirstBridge.Imbalanced
