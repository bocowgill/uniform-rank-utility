/-
Copyright 2026 The Market First Bridge Contributors.
The switching-cost model includes material Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential

/-!
# Uniform rank and utility laws for stable assignments

The definitions use Mathlib alone. The two proof holes are intentional
and reserved for the Challenge export.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace SwitchingCostMatching

/-- The two utilities for each firm-worker pair. `false` indexes the firm and `true` the worker. -/
abbrev Profile (n : ℕ) (w : ℕ := n + 1) := (Bool × Fin n × Fin w) → ℝ

/-- A matching assigns every firm a distinct worker. -/
abbrev Matching (n : ℕ) (w : ℕ := n + 1) := Fin n ↪ Fin w

/-- A pair blocks if the firm gains more than the switching cost and the worker either has no
partner or gains more than the switching cost. -/
def IsBlockingPair {n w : ℕ} (p : Profile n w) (ε : ℝ) (m : Matching n w) (i : Fin n)
    (j : Fin w) : Prop :=
  j ≠ m i ∧ p (false, i, m i) + ε < p (false, i, j) ∧
    ∀ k, m k = j → p (true, k, j) + ε < p (true, i, j)

/-- A matching is stable at cost $\varepsilon$ if no pair blocks at that cost. -/
def IsStable {n w : ℕ} (p : Profile n w) (ε : ℝ) (m : Matching n w) : Prop :=
  ∀ i j, ¬ IsBlockingPair p ε m i j

/-- The law of independent rate-one exponential utilities. -/
noncomputable def profileMeasureWithWorkers (n w : ℕ) : Measure (Profile n w) :=
  Measure.pi fun _ ↦ expMeasure 1

end SwitchingCostMatching

namespace MarketFirstBridge.Imbalanced

open SwitchingCostMatching

open scoped Classical in
/-- Firm total rank among all workers, including the assigned worker in each rank. -/
noncomputable def firmRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin w, if p (false, i, m i) ≤ p (false, i, j) then 1 else 0

open scoped Classical in
/-- Total rank over matched workers. Each matched worker `m i` ranks all firms. -/
noncomputable def matchedWorkerRankSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℕ :=
  ∑ i : Fin n, ∑ k : Fin n, if p (true, i, m i) ≤ p (true, k, m i) then 1 else 0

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

end MarketFirstBridge.Imbalanced

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory SwitchingCostMatching
open scoped Topology

/-- Average assigned worker utility over the matched workers. -/
noncomputable def matchedWorkerAverageUtility {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    ℝ :=
  (∑ i : Fin n, p (true, i, m i)) / n

/-- Mean rank product divided by the number of firms. -/
noncomputable def rankProduct {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  Imbalanced.firmAverageRank p m * Imbalanced.matchedWorkerAverageRank p m / n

/-- Absolute error in the firm-side utility calibration. -/
noncomputable def firmUtilityError {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  |Imbalanced.firmAverageUtility p m -
    (Real.log ((n : ℝ) / Imbalanced.firmAverageRank p m) + Real.eulerMascheroniConstant)|

/-- Absolute error in the matched-worker utility calibration. -/
noncomputable def workerUtilityError {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  |matchedWorkerAverageUtility p m -
    (Real.log ((n : ℝ) / Imbalanced.matchedWorkerAverageRank p m) + Real.eulerMascheroniConstant)|

/-- Probability that some stable injection has a rank-product error above the tolerance. -/
noncomputable def rankProductFailure (n k : ℕ) (ε δ : ℝ) : ℝ :=
  (profileMeasureWithWorkers n (n + k)).real
    {p | ∃ m : Matching n (n + k), IsStable p ε m ∧ δ < |rankProduct p m - 1|}

/-- Probability that some stable injection has utility error above the tolerance on either side. -/
noncomputable def utilityCalibrationFailure (n k : ℕ) (ε δ : ℝ) : ℝ :=
  (profileMeasureWithWorkers n (n + k)).real
    {p | ∃ m : Matching n (n + k), IsStable p ε m ∧
      (δ < firmUtilityError p m ∨ δ < workerUtilityError p m)}

/-- The rank-product law uniformly over all stable injections. -/
def UniformRankProductLaw : Prop :=
  ∀ (k : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) →
    (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
    ∀ δ > 0, Tendsto (fun n ↦ rankProductFailure n (k n) (ε n) δ) atTop (𝓝 0)

/-- The two utility calibrations, in raw utility units, uniformly over all stable injections. -/
def UniformUtilityCalibrationLaw : Prop :=
  ∀ (k : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) →
    (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
    ∀ δ > 0, Tendsto (fun n ↦ utilityCalibrationFailure n (k n) (ε n) δ) atTop (𝓝 0)

end MarketFirstBridge.UniformGeometry

namespace UniformGeometryRegistry

open MarketFirstBridge.UniformGeometry

/-- Uniform rank-product law for ordinary exponential markets with sublinear worker surplus. -/
theorem uniformRankProduct : UniformRankProductLaw := by
  sorry

/-- Uniform utility calibration for both sides, averaging over matched workers on the worker side. -/
theorem uniformUtilityCalibration : UniformUtilityCalibrationLaw := by
  sorry

end UniformGeometryRegistry
