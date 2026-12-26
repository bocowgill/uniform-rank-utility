/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Calibration

/-!
# Reduction of the two uniform laws to assigned-mark estimates

This module proves the implication at the level of market probabilities.
The input estimates must hold for every stable assignment in the same
market. They are formulated as probabilities of the corresponding failure
events, without changing the law on markets.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory SwitchingCostMatching
open scoped Topology

/-- The three relative estimates sufficient for the rank-product law. -/
def rankEstimates {n w : ℕ} (p : Profile n w) (m : Matching n w) (η : ℝ) : Prop :=
  |Imbalanced.firmAverageRank p m / firmMarkSum p m - 1| ≤ η ∧
  |Imbalanced.matchedWorkerAverageRank p m / workerMarkSum p m - 1| ≤ η ∧
  |firmMarkSum p m * workerMarkSum p m / n - 1| ≤ η

/-- The mark-sum estimates sufficient for the cardinal law on both sides. -/
def utilityEstimates {n w : ℕ} (p : Profile n w) (m : Matching n w) (η : ℝ) : Prop :=
  |Imbalanced.firmAverageRank p m / firmMarkSum p m - 1| ≤ η ∧
  |Imbalanced.matchedWorkerAverageRank p m / workerMarkSum p m - 1| ≤ η ∧
  |Imbalanced.firmAverageUtility p m -
      (Real.log ((n : ℝ) / firmMarkSum p m) + Real.eulerMascheroniConstant)| ≤ η ∧
  |matchedWorkerAverageUtility p m -
      (Real.log ((n : ℝ) / workerMarkSum p m) + Real.eulerMascheroniConstant)| ≤ η

/-- The market probability of any stable assignment failing a finite-market test. -/
noncomputable def failureProbability (n k : ℕ) (ε : ℝ)
    (good : Profile n (n + k) → Matching n (n + k) → Prop) : ℝ :=
  (profileMeasureWithWorkers n (n + k)).real
    {p | ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m ∧ ¬ good p m}

theorem failureProbability_nonneg (n k : ℕ) (ε : ℝ)
    (good : Profile n (n + k) → Matching n (n + k) → Prop) :
    0 ≤ failureProbability n k ε good :=
  ENNReal.toReal_nonneg

theorem failureProbability_mono {n k : ℕ} {ε : ℝ}
    {good better : Profile n (n + k) → Matching n (n + k) → Prop}
    (h : ∀ p m, better p m → good p m) :
    failureProbability n k ε good ≤ failureProbability n k ε better := by
  unfold failureProbability
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro p ⟨m, hstab, hfail⟩
  exact ⟨m, hstab, fun hb ↦ hfail (h p m hb)⟩

/-- If the three rank estimates hold uniformly in probability, the observed rank product
converges uniformly in probability to one. -/
theorem tendsto_rankProductFailure_of_rankEstimates {k : ℕ → ℕ} {ε : ℕ → ℝ}
    (h : ∀ η > 0, Tendsto (fun n ↦ failureProbability n (k n) (ε n)
      (fun p m ↦ rankEstimates p m η)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ rankProductFailure n (k n) (ε n) δ) atTop (𝓝 0) := by
  obtain ⟨η, hη, hbound⟩ := rankProduct_transfer δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ (h η hη)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have heq : rankProductFailure n (k n) (ε n) δ =
      failureProbability n (k n) (ε n) (fun p m ↦ |rankProduct p m - 1| ≤ δ) := by
    simp only [rankProductFailure, failureProbability, not_le]
  rw [heq]
  apply failureProbability_mono
  intro p m he
  have hf := (firmMarkSum_pos hn p m).ne'
  have hw := (workerMarkSum_pos hn p m).ne'
  have hh := hbound _ _ _ he.1 he.2.1 he.2.2
  convert hh using 2
  unfold rankProduct
  field_simp

/-- If the rank-to-mark and mark-to-utility estimates hold uniformly in probability, both
utility calibrations hold uniformly in probability. -/
theorem tendsto_utilityCalibrationFailure_of_utilityEstimates {k : ℕ → ℕ} {ε : ℕ → ℝ}
    (h : ∀ η > 0, Tendsto (fun n ↦ failureProbability n (k n) (ε n)
      (fun p m ↦ utilityEstimates p m η)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ utilityCalibrationFailure n (k n) (ε n) δ) atTop (𝓝 0) := by
  obtain ⟨η, hη, hbound⟩ := utility_transfer δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ (h η hη)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have heq : utilityCalibrationFailure n (k n) (ε n) δ =
      failureProbability n (k n) (ε n)
        (fun p m ↦ firmUtilityError p m ≤ δ ∧ workerUtilityError p m ≤ δ) := by
    simp only [utilityCalibrationFailure, failureProbability, not_and_or, not_le]
  rw [heq]
  apply failureProbability_mono
  intro p m he
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨hbound hn' (firmMarkSum_pos hn p m)
      (zero_lt_one.trans_le (Imbalanced.one_le_firmAverageRank p m hn)) he.1 he.2.2.1,
    hbound hn' (workerMarkSum_pos hn p m)
      (zero_lt_one.trans_le (Imbalanced.one_le_matchedWorkerAverageRank p m hn)) he.2.1 he.2.2.2⟩

end MarketFirstBridge.UniformGeometry
