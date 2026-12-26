/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import FormalConjecturesForMathlib.Combinatorics.SwitchingCostMatching
public import Mathlib

/-!
# Stable-outcome counts and firm ranks in a balanced market

This file uses the balanced specialization of `SwitchingCostMatching`. The model comes from
Pittel and Rudov, *Stable matchings under relaxed random preferences*,
https://doi.org/10.1007/s00182-026-01016-x. The market-first limit proposed in this package is
our own sharpening of their uniform-stable-partner question in §3.
-/

@[expose] public section

namespace MarketFirstBridge

open SwitchingCostMatching
open scoped BigOperators

/-- A perfect matching in a balanced market. -/
abbrev PerfectMatching (n : ℕ) := Equiv.Perm (Fin n)

open scoped Classical in
/-- All perfect matchings stable in the realized market at the given switching cost. -/
noncomputable def stableMatchings {n : ℕ} (p : Profile n n) (ε : ℝ) :
    Finset (PerfectMatching n) :=
  Finset.univ.filter fun M ↦ SwitchingCostMatching.IsStable p ε M.toEmbedding

open scoped Classical in
/-- The sum of one-based firm partner ranks. The assigned worker is included in each rank.
Weak comparisons agree with the existing rank convention; ties have probability zero. -/
noncomputable def firmRankSum {n : ℕ} (p : Profile n n) (M : PerfectMatching n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if p (false, i, M i) ≤ p (false, i, j) then 1 else 0

open scoped Classical in
/-- Stable matchings with average firm rank at most $n^t$, for positive $n$. -/
noncomputable def goodStableMatchings {n : ℕ} (p : Profile n n) (ε t : ℝ) :
    Finset (PerfectMatching n) :=
  (stableMatchings p ε).filter fun M ↦ (firmRankSum p M : ℝ) ≤ (n : ℝ) ^ (1 + t)

/-- The number of stable matchings in the realized market. -/
noncomputable def stableCount {n : ℕ} (p : Profile n n) (ε : ℝ) : ℕ :=
  (stableMatchings p ε).card

/-- The number of stable matchings satisfying the firm-rank cutoff. -/
noncomputable def goodStableCount {n : ℕ} (p : Profile n n) (ε t : ℝ) : ℕ :=
  (goodStableMatchings p ε t).card

/-- The fraction of stable matchings satisfying the firm-rank cutoff in one realized market.
Division in `ℝ` makes the value zero if the stable set is empty. -/
noncomputable def withinMarketProbability {n : ℕ} (p : Profile n n) (ε t : ℝ) : ℝ :=
  (goodStableCount p ε t : ℝ) / (stableCount p ε : ℝ)

/-- The fixed cost sequence $\varepsilon_n = \log n/(6\sqrt n)$. -/
noncomputable def switchingCost (n : ℕ) : ℝ :=
  Real.log n / (6 * Real.sqrt n)

end MarketFirstBridge
