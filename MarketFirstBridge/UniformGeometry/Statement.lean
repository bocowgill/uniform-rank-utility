/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.ImbalancedModel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Uniform rank and utility laws for stable matchings

The market contains `n` firms and `n + k n` workers. Both worker-side means
are over the matched workers. The probability is over the ordinary random
market, and failure means that even one stable injection violates the bound.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory SwitchingCostMatching
open scoped Topology

/-- Average assigned worker utility over the matched workers. -/
noncomputable def matchedWorkerAverageUtility {n w : ℕ} (p : Profile n w) (m : Matching n w) :
    ℝ :=
  (∑ i : Fin n, p (true, i, m i)) / n

theorem measurable_matchedWorkerAverageUtility (n w : ℕ) (m : Matching n w) :
    Measurable (fun p : Profile n w ↦ matchedWorkerAverageUtility p m) := by
  unfold matchedWorkerAverageUtility
  exact (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_pi_apply (true, i, m i)).div measurable_const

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
    {p | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧ δ < |rankProduct p m - 1|}

/-- Probability that some stable injection has utility error above the tolerance on either side. -/
noncomputable def utilityCalibrationFailure (n k : ℕ) (ε δ : ℝ) : ℝ :=
  (profileMeasureWithWorkers n (n + k)).real
    {p | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧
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
