/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Model

/-!
# Elementary properties of the within-market fraction

The stable set and ranks use the balanced switching-cost model of Pittel and Rudov,
https://doi.org/10.1007/s00182-026-01016-x. These finite identities do not assume the
market-first limit proposed in this package.
-/

@[expose] public section

namespace MarketFirstBridge

open SwitchingCostMatching
open scoped BigOperators

variable {n : ℕ} (p : Profile n n) (ε t : ℝ)

@[simp]
theorem mem_stableMatchings (M : PerfectMatching n) :
    M ∈ stableMatchings p ε ↔ SwitchingCostMatching.IsStable p ε M.toEmbedding := by
  classical
  simp [stableMatchings]

@[simp]
theorem mem_goodStableMatchings (M : PerfectMatching n) :
    M ∈ goodStableMatchings p ε t ↔
      SwitchingCostMatching.IsStable p ε M.toEmbedding ∧ (firmRankSum p M : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
  classical
  simp [goodStableMatchings]

theorem goodStableMatchings_subset :
    goodStableMatchings p ε t ⊆ stableMatchings p ε := by
  classical
  exact Finset.filter_subset _ _

theorem goodStableCount_le_stableCount : goodStableCount p ε t ≤ stableCount p ε :=
  Finset.card_le_card (goodStableMatchings_subset p ε t)

theorem withinMarketProbability_nonneg : 0 ≤ withinMarketProbability p ε t := by
  unfold withinMarketProbability
  positivity

theorem withinMarketProbability_le_one : withinMarketProbability p ε t ≤ 1 := by
  unfold withinMarketProbability
  by_cases h : stableCount p ε = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
    exact_mod_cast goodStableCount_le_stableCount p ε t

/-- The count identity also holds with the totalized zero-denominator convention. -/
theorem stableCount_mul_withinMarketProbability :
    (stableCount p ε : ℝ) * withinMarketProbability p ε t = goodStableCount p ε t := by
  unfold withinMarketProbability
  by_cases h : stableCount p ε = 0
  · have hgood : goodStableCount p ε t = 0 := by
      have := goodStableCount_le_stableCount p ε t
      omega
    simp [h, hgood]
  · have hreal : (stableCount p ε : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- The count ratio is the uniform finite average of the cutoff indicator. -/
theorem withinMarketProbability_eq_expect :
    withinMarketProbability p ε t =
      𝔼 M ∈ stableMatchings p ε,
        if (firmRankSum p M : ℝ) ≤ (n : ℝ) ^ (1 + t) then (1 : ℝ) else 0 := by
  classical
  simp only [withinMarketProbability, goodStableCount, goodStableMatchings,
    stableCount, Finset.expect_eq_sum_div_card, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The assigned worker contributes one to every firm's rank. -/
theorem le_firmRankSum (M : PerfectMatching n) : n ≤ firmRankSum p M := by
  classical
  unfold firmRankSum
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        if p (false, i, M i) ≤ p (false, i, j) then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        1 = if p (false, i, M i) ≤ p (false, i, M i) then 1 else 0 := by simp
        _ ≤ ∑ j : Fin n, if p (false, i, M i) ≤ p (false, i, j) then 1 else 0 :=
          Finset.single_le_sum
            (f := fun j : Fin n ↦
              if p (false, i, M i) ≤ p (false, i, j) then (1 : ℕ) else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (M i))

theorem firmRankSum_le (M : PerfectMatching n) : firmRankSum p M ≤ n * n := by
  classical
  unfold firmRankSum
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split <;> omega
    _ = n * n := by simp

theorem switchingCost_nonneg (hn : 2 ≤ n) : 0 ≤ switchingCost n := by
  unfold switchingCost
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

end MarketFirstBridge
