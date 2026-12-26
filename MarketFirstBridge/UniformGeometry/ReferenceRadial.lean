/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Calibration
public import MarketFirstBridge.StableCountExponentialTail
public import MarketFirstBridge.StableCountTransport

/-! # Exponential concentration of the reference mark product -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory Set StableCountSeparation
open scoped ENNReal

/-- The product of the average reference marks on the two sides concentrates at one. -/
theorem reference_radial_exponential {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 0 < n →
      ((referenceVector n).prod (referenceVector n)).real
          {z | δ < |(referenceShape z).1 - 1|} ≤ 4 * Real.exp (-c * n) := by
  obtain ⟨η, hη, hstable⟩ := rankProduct_transfer δ hδ
  let h := min η 1
  have hh : h ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hη zero_lt_one, min_le_right _ _⟩
  refine ⟨h ^ 2 / 8, by positivity, fun {n} hn ↦ ?_⟩
  let μ := referenceVector n
  let A := {v : AssignedVector n | h < |(∑ i, v i) / n - 1|}
  have hsub : {z : AssignedPair n | δ < |(referenceShape z).1 - 1|} ⊆
      (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    intro z hz
    by_contra hnmem
    have hside : |(∑ i, z.1 i) / n - 1| ≤ h ∧ |(∑ i, z.2 i) / n - 1| ≤ h := by
      simpa only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, A, mem_ofPred_eq,
        not_lt] using hnmem
    have hh₁ : h ≤ η := min_le_left _ _
    have hc := hstable _ _ 1 (hside.1.trans hh₁) (hside.2.trans hh₁)
      (by simpa using hη.le)
    rw [mul_one, div_mul_div_comm, ← sq] at hc
    exact (not_lt_of_ge hc) hz
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2⟩
  have hmass := referenceVector_bad_mean hn hh'
  calc
    _ ≤ (μ.prod μ).real (A ×ˢ univ) + (μ.prod μ).real (univ ×ˢ A) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ = μ.real A + μ.real A := by
      rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, one_mul]
    _ ≤ _ := by
      rw [show -(h ^ 2 / 8) * (n : ℝ) = -(n : ℝ) * h ^ 2 / 8 by ring]
      linarith [show μ.real A ≤ _ from hmass]

end MarketFirstBridge.UniformGeometry
