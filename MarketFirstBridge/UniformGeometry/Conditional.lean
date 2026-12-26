/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.RankCell

/-!
# Conditioning the unassigned cells on stability

The event is rectangular once the assigned cells are fixed. The
conditional law on that rectangle factors into independent cell laws.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set TargetFour SwitchingCostMatching
open scoped ENNReal

/-- Normalizing a finite product of restricted probability measures gives the
product of the individual conditional laws. -/
theorem restrict_pi_eq_prod_cond {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ι → Set Ω) (hm : ∀ i, μ i (S i) ≠ 0) :
    (Measure.pi μ).restrict (univ.pi S) =
      (∏ i, μ i (S i)) • Measure.pi (fun i ↦ cond (μ i) (S i)) := by
  classical
  let : ∀ i, IsProbabilityMeasure (cond (μ i) (S i)) :=
    fun i ↦ cond_isProbabilityMeasure (hm i)
  rw [Measure.restrict_pi_pi]
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (hm i) (measure_ne_top _ _), one_mul]

/-- On a fixed assignment's off-diagonal array, rank deviations can be bounded
under independent nonblocking cell laws, then integrated with the probability
of the rectangle. -/
theorem restrict_offAssignment_apply {n w : ℕ} (m : Matching n w) (q : ℝ)
    (d : Fin n → MarksCell) {A : Set (OffAssignment m → MarksCell)} (hA : MeasurableSet A)
    (hm : ∀ e : OffAssignment m, marksCellMeasure (noBlockCell m q d e) ≠ 0) :
    (Measure.pi fun _ : OffAssignment m ↦ marksCellMeasure)
      (A ∩ univ.pi (noBlockCell m q d)) =
        (∏ e : OffAssignment m, marksCellMeasure (noBlockCell m q d e)) *
          (Measure.pi fun e : OffAssignment m ↦ cond marksCellMeasure (noBlockCell m q d e)) A := by
  rw [← Measure.restrict_apply hA,
    restrict_pi_eq_prod_cond (fun _ : OffAssignment m ↦ marksCellMeasure) _ hm,
    smul_apply, smul_eq_mul]

end MarketFirstBridge.UniformGeometry
