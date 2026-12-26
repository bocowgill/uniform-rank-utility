/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.DeficitBound
public import Mathlib.Tactic

/-!
# Bounds for the stability kernel under exponential densities

An interval of width (1/n) for the sum of the assigned firm marks admits a product
exponential comparison. The rates have product (n). This works for every interval in
the cube, including the interval at zero.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

/-- Stability probability conditional on the discounted assigned marks. -/
def stabilityKernel {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (1 - x i * y j)

theorem stabilityKernel_nonneg {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    0 ≤ stabilityKernel x y := by
  apply Finset.prod_nonneg
  intro i _
  exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr
    ((mul_le_of_le_one_left (hy j).1 (hx i).2).trans (hy j).2)

private theorem exp_neg_sub_two_sq_le_one_sub {z : ℝ} (h : z ≤ 1 / 2) :
    Real.exp (-z - 2 * z ^ 2) ≤ 1 - z := by
  have hp : 0 < 1 - z := by linarith
  apply (Real.le_log_iff_exp_le hp).mp
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have hl : (1 - z)⁻¹ - 1 ≤ z + 2 * z ^ 2 := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
  linarith

/-- A lower envelope using the sums and the sums of squares of the assigned marks. -/
theorem exp_lower_bound_le_stabilityKernel {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i j, x i * y j ≤ 1 / 2) :
    Real.exp (-(∑ i, x i) * (∑ j, y j) - 2 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2)) ≤
      stabilityKernel x y := by
  calc
    _ = ∏ i, ∏ j, Real.exp (-(x i * y j) - 2 * (x i * y j) ^ 2) := by
      simp_rw [← Real.exp_sum, mul_pow, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      ring
    _ ≤ ∏ i, ∏ j ∈ Finset.univ.erase i, Real.exp (-(x i * y j) - 2 * (x i * y j) ^ 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro i _
      refine Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.erase_subset _ _) (fun _ _ ↦
        Real.exp_nonneg _) ?_
      intro j _ _
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg (hx i) (hy j), sq_nonneg (x i * y j)]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro i _
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun j _ ↦
        exp_neg_sub_two_sq_le_one_sub (hxy i j)

/-- In a thin interval for the firm sum, the stability kernel is bounded by a constant
times the product exponential weight. -/
theorem stabilityKernel_le_exp_tilt {n : ℕ} {x y : Fin n → ℝ} {r s : ℝ}
    (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i < 1)
    (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∀ i, y i < 1)
    (hr : 0 ≤ r) (hrs : r * s = n)
    (hs : (∑ i, x i) ≤ s) (hwidth : s - (∑ i, x i) ≤ (n : ℝ)⁻¹) :
    stabilityKernel x y ≤ Real.exp ((n : ℝ) + 17 / 8) *
      Real.exp (-(r * (∑ i, x i) + s * ∑ j, y j)) := by
  have hy : (∑ j, y j) ≤ n := by
    simpa using (Finset.sum_le_sum fun j _ ↦ (hy₁ j).le :
      (∑ j : Fin n, y j) ≤ ∑ _j : Fin n, (1 : ℝ))
  have hypos : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun _ _ ↦ hy₀ _
  have hbudget : (s - ∑ i, x i) * (∑ j, y j) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul hwidth hy hypos (inv_nonneg.mpr hnn.le)
      _ = 1 := inv_mul_cancel₀ hnn.ne'
  calc
    stabilityKernel x y ≤ Real.exp (9 / 8 - (∑ i, x i) * ∑ j, y j) :=
      DeficitBound.offDiagonalProduct_le_exp x y hx₀ hx₁ hy₀ hy₁
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hrow := mul_le_mul_of_nonneg_left hs hr
      linarith [show (s - ∑ i, x i) * (∑ j, y j) =
        s * (∑ j, y j) - (∑ i, x i) * (∑ j, y j) by ring]

/-- The lower estimate on a rectangle in the two tilted sum coordinates. -/
theorem exp_le_stabilityKernel_mul_exp {n : ℕ} {x y : Fin n → ℝ} {r M K : ℝ}
    (hrn : r ^ 2 = n) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i j, x i * y j ≤ 1 / 2)
    (hxs : |(∑ i, x i) - r| ≤ M) (hys : |(∑ i, y i) - r| ≤ M)
    (hx2 : (∑ i, x i ^ 2) ≤ K) (hy2 : (∑ i, y i ^ 2) ≤ K) :
    Real.exp ((n : ℝ) - M ^ 2 - 2 * K ^ 2) ≤
      stabilityKernel x y * Real.exp (r * ((∑ i, x i) + ∑ j, y j)) := by
  have hprod : ((∑ i, x i) - r) * ((∑ i, y i) - r) ≤ M ^ 2 := by
    calc
      _ ≤ |((∑ i, x i) - r) * ((∑ i, y i) - r)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, sq]
        exact mul_le_mul hxs hys (abs_nonneg _) hM
  have hsquares : (∑ i, x i ^ 2) * (∑ i, y i ^ 2) ≤ K ^ 2 := by
    rw [sq]
    exact mul_le_mul hx2 hy2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hK
  calc
    _ ≤ Real.exp (-(∑ i, x i) * (∑ j, y j) - 2 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2)) *
          Real.exp (r * ((∑ i, x i) + ∑ j, y j)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [show ((∑ i, x i) - r) * ((∑ i, y i) - r) =
        (∑ i, x i) * (∑ i, y i) - r * ((∑ i, x i) + ∑ i, y i) + r ^ 2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_lower_bound_le_stabilityKernel hx hy hxy)
      (Real.exp_nonneg _)

end MarketFirstBridge.StableCountSeparation
