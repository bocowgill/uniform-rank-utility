/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# An exponential envelope for the assigned-score kernel

For nonnegative assigned scores below one, the off-diagonal product is bounded by
`exp (9 / 8 - (∑ i, q i) * ∑ i, r i)`. The quadratic term in the logarithmic bound
controls the diagonal contribution through Cauchy–Schwarz.
-/

@[expose] public section

namespace MarketFirstBridge.DeficitBound

open scoped BigOperators

private theorem log_one_sub_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log (1 - z) ≤ -z - z ^ 2 / 2 := by
  have hp : 0 < 1 - z := sub_pos.mpr hz1
  have hd : 0 < 2 - z := by linarith
  have h := Real.le_log_one_add_of_nonneg (div_nonneg hz0 hp.le)
  have he : 1 + z / (1 - z) = (1 - z)⁻¹ := by field_simp; ring
  rw [he, Real.log_inv] at h
  have hr : 2 * (z / (1 - z)) / (z / (1 - z) + 2) = 2 * z / (2 - z) := by
    field_simp [hp.ne', hd.ne']
    ring
  rw [hr] at h
  have ht : z + z ^ 2 / 2 ≤ 2 * z / (2 - z) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg hz0 (sq_nonneg z)]
  linarith

private theorem offDiagonalSum {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, a i * b j) =
      (∑ i, a i) * (∑ i, b i) - ∑ i, a i * b i := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- A uniform exponential envelope for the off-diagonal assigned-score product. -/
theorem offDiagonalProduct_le_exp {n : ℕ} (q r : Fin n → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (1 - q i * r j)) ≤
      Real.exp (9 / 8 - (∑ i, q i) * ∑ i, r i) := by
  have hqr : ∀ i j, q i * r j < 1 := by
    intro i j
    calc
      q i * r j ≤ q i * 1 := mul_le_mul_of_nonneg_left (hr1 j).le (hq0 i)
      _ < 1 := by simpa using hq1 i
  have hpos : ∀ i j, 0 < 1 - q i * r j := fun i j ↦ sub_pos.mpr (hqr i j)
  apply (Real.log_le_iff_le_exp (Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ hpos i j)).mp
  rw [Real.log_prod (fun i _ ↦ (Finset.prod_pos fun j _ ↦ hpos i j).ne')]
  simp_rw [Real.log_prod (fun j _ ↦ (hpos _ j).ne')]
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
        (-(q i * r j) - (q i * r j) ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact log_one_sub_le (mul_nonneg (hq0 i) (hr0 j)) (hqr i j)
    _ ≤ _ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q r
      have hdiag : (∑ i, q i ^ 2 * r i ^ 2) ≤ ∑ i, q i * r i := by
        apply Finset.sum_le_sum
        intro i _
        have hz0 := mul_nonneg (hq0 i) (hr0 i)
        have hz1 := (hqr i i).le
        nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [offDiagonalSum]
      simp_rw [mul_pow]
      rw [offDiagonalSum]
      nlinarith [sq_nonneg ((∑ i, q i * r i) - 3 / 2)]

end MarketFirstBridge.DeficitBound
