/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Basic

/-!
# The market-first probability

Finite stable-outcome counts and their ratio are measurable. The market-first experiment
integrates the within-market ratio under the ordinary independent exponential profile law.
The definitions use the model of Pittel and Rudov, https://doi.org/10.1007/s00182-026-01016-x.
-/

@[expose] public section

namespace MarketFirstBridge

open Filter MeasureTheory SwitchingCostMatching

/-- Stability of any fixed perfect matching is a measurable event. -/
theorem measurableSet_isStable (n : ℕ) (ε : ℝ) (M : PerfectMatching n) :
    MeasurableSet {p : Profile n n | SwitchingCostMatching.IsStable p ε M.toEmbedding} := by
  apply Measurable.setOf
  unfold SwitchingCostMatching.IsStable SwitchingCostMatching.IsBlockingPair
  fun_prop (disch := exact measurable_pi_apply _)

/-- The total firm rank in a fixed perfect matching is measurable. -/
theorem measurable_firmRankSum (n : ℕ) (M : PerfectMatching n) :
    Measurable (fun p : Profile n n ↦ firmRankSum p M) := by
  classical
  unfold firmRankSum
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const

/-- The firm-rank cutoff in a fixed perfect matching is measurable. -/
theorem measurableSet_rankCutoff (n : ℕ) (t : ℝ) (M : PerfectMatching n) :
    MeasurableSet {p : Profile n n | (firmRankSum p M : ℝ) ≤ (n : ℝ) ^ (1 + t)} := by
  apply Measurable.setOf
  exact (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ) ≤ (n : ℝ) ^ (1 + t))).comp
    (measurable_firmRankSum n M)

/-- The number of stable matchings is measurable. -/
theorem measurable_stableCount (n : ℕ) (ε : ℝ) :
    Measurable (fun p : Profile n n ↦ stableCount p ε) := by
  classical
  unfold stableCount stableMatchings
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun M _ ↦
    Measurable.ite (measurableSet_isStable n ε M) measurable_const measurable_const

/-- The number of stable matchings satisfying the cutoff is measurable. -/
theorem measurable_goodStableCount (n : ℕ) (ε t : ℝ) :
    Measurable (fun p : Profile n n ↦ goodStableCount p ε t) := by
  classical
  unfold goodStableCount goodStableMatchings stableMatchings
  simp only [Finset.filter_filter, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun M _ ↦ Measurable.ite
    ((measurableSet_isStable n ε M).inter (measurableSet_rankCutoff n t M))
    measurable_const measurable_const

/-- The fraction of good stable matchings is measurable as a function of the profile. -/
theorem measurable_withinMarketProbability (n : ℕ) (ε t : ℝ) :
    Measurable (fun p : Profile n n ↦ withinMarketProbability p ε t) := by
  unfold withinMarketProbability
  exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
    (measurable_goodStableCount n ε t)).div
    ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
      (measurable_stableCount n ε))

/-- The within-market fraction is integrable under the ordinary profile law. -/
theorem integrable_withinMarketProbability (n : ℕ) (ε t : ℝ) :
    Integrable (fun p : Profile n n ↦ withinMarketProbability p ε t)
      (profileMeasureWithWorkers n n) := by
  refine Integrable.of_bound (measurable_withinMarketProbability n ε t).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (withinMarketProbability_nonneg p ε t)]
  exact withinMarketProbability_le_one p ε t

/-- Draw a market first, then choose a stable matching uniformly within that market.
The value is the probability of average firm partner rank at most $n^t$, for positive $n$.
The within-market contribution is zero if its stable set is empty. -/
noncomputable def marketFirstProbability (n : ℕ) (ε t : ℝ) : ℝ :=
  ∫ p, withinMarketProbability p ε t ∂profileMeasureWithWorkers n n

/-- The probability in the explicit vanishing-cost sequence. -/
noncomputable def rankProbability (n : ℕ) (t : ℝ) : ℝ :=
  marketFirstProbability n (switchingCost n) t

/-- The market-first probability is nonnegative. -/
theorem marketFirstProbability_nonneg (n : ℕ) (ε t : ℝ) :
    0 ≤ marketFirstProbability n ε t := by
  exact integral_nonneg fun p ↦ withinMarketProbability_nonneg p ε t

/-- The market-first probability is at most one. -/
theorem marketFirstProbability_le_one (n : ℕ) (ε t : ℝ) :
    marketFirstProbability n ε t ≤ 1 := by
  have h := integral_mono (integrable_withinMarketProbability n ε t)
    (integrable_const (1 : ℝ)) (fun p ↦ withinMarketProbability_le_one p ε t)
  simpa [marketFirstProbability] using h

end MarketFirstBridge
