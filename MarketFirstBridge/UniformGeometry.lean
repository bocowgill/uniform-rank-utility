/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RankLimit
public import MarketFirstBridge.UniformGeometry.MarkUtilityLimit

/-!
# Uniform rank and utility laws for stable assignments

In a market with independent rate-one exponential utilities, sublinear
worker surplus, and vanishing nonnegative switching costs, both laws
hold simultaneously over all stable injections in an ordinary random
market. Both worker-side means average over the matched workers.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory SwitchingCostMatching
open scoped Topology

private theorem failureProbability_and {n k : ℕ} {ε : ℝ}
    (P Q : Profile n (n + k) → Matching n (n + k) → Prop) :
    failureProbability n k ε (fun p m ↦ P p m ∧ Q p m) ≤
      failureProbability n k ε P + failureProbability n k ε Q := by
  classical
  unfold failureProbability
  have he : {p : Profile n (n + k) | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧ ¬ (P p m ∧ Q p m)} =
      {p | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧ ¬ P p m} ∪
      {p | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧ ¬ Q p m} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_and_or, and_or_left, exists_or]
  rw [he]
  exact measureReal_union_le _ _

private theorem tendsto_failure_and {k : ℕ → ℕ} {ε : ℕ → ℝ}
    {P Q : (n : ℕ) → Profile n (n + k n) → Matching n (n + k n) → Prop}
    (hP : Tendsto (fun n ↦ failureProbability n (k n) (ε n) (P n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n ↦ failureProbability n (k n) (ε n) (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ failureProbability n (k n) (ε n) (fun p m ↦ P n p m ∧ Q n p m))
      atTop (𝓝 0) := by
  have ht := hP.add hQ
  rw [add_zero] at ht
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ failureProbability_and (P n) (Q n)) ht

/-- The product of the two mean partner ranks, divided by the number of firms,
converges to one uniformly over stable injections in probability. -/
theorem uniformRankProduct : UniformRankProductLaw := by
  intro k ε hk hε hlim δ hδ
  apply tendsto_rankProductFailure_of_rankEstimates _ hδ
  intro η hη
  exact tendsto_failure_and (tendsto_failure_rankRatio hk hε hlim hη false)
    (tendsto_failure_and (tendsto_failure_rankRatio hk hε hlim hη true)
      (tendsto_failure_markProduct hk hε hlim hη))

/-- Each side's average assigned utility is calibrated by its mean rank,
with vanishing additive error uniformly over stable injections in probability. -/
theorem uniformUtilityCalibration : UniformUtilityCalibrationLaw := by
  intro k ε hk hε hlim δ hδ
  apply tendsto_utilityCalibrationFailure_of_utilityEstimates _ hδ
  intro η hη
  exact tendsto_failure_and (tendsto_failure_rankRatio hk hε hlim hη false)
    (tendsto_failure_and (tendsto_failure_rankRatio hk hε hlim hη true)
      (tendsto_failure_markUtilities hk hε hlim hη))

end MarketFirstBridge.UniformGeometry
