/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Deterministic bounds passing from conditional rank means to rank ratios -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

/-- The finite-market cutoffs make the conditional mean large enough for an
exponential concentration bound, and make its relative error negligible. -/
theorem rank_mean_arithmetic {N K S T q μ h : ℝ} (hN : 0 < N) (_hK : 0 ≤ K)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (hh' : h ≤ 1 / 16) (hNinv : 1 ≤ h * N) (hKn : K ≤ h * N)
    (hTcap : T ≤ h * N / 4) (hprod : N / 2 ≤ S * T)
    (hlo : (N - 1) * S - q ^ 2 * S * T ≤ μ)
    (hhi : μ ≤ (N + K) * S) :
    1 / S ≤ h ∧ N / 2 ≤ μ ∧ (1 - 2 * h) * (N * S) ≤ μ ∧ μ ≤ (1 + h) * (N * S) := by
  have hSpos : 0 < S := by
    by_contra! hhS
    have : S = 0 := le_antisymm hhS hS
    simp [this] at hprod
    linarith
  have hSlarge : 2 ≤ h * S := by
    have hb := mul_le_mul_of_nonneg_left hTcap hS
    have hf : N * 2 ≤ N * (h * S) := by linarith
    exact le_of_mul_le_mul_left hf hN
  have hSone : 1 ≤ S := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc.le hh.le
    linarith
  have hq2 : q ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hq.2 hq.1]
  have hb : q ^ 2 * S * T ≤ S * T := by
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hq2 (mul_nonneg hS hT)
  have hb' : S * T ≤ S * (h * N / 4) := mul_le_mul_of_nonneg_left hTcap hS
  have hlow : (1 - 2 * h) * (N * S) ≤ μ := by
    have := mul_le_mul_of_nonneg_right hNinv hS
    have := mul_nonneg hh.le (mul_nonneg hN.le hS)
    linarith
  have hhigh : μ ≤ (1 + h) * (N * S) := by
    have := mul_le_mul_of_nonneg_right hKn hS
    linarith
  refine ⟨(div_le_iff₀ hSpos).mpr (by linarith), ?_, hlow, hhigh⟩
  have hc₁ : (1 / 2 : ℝ) ≤ 1 - 2 * h := by linarith
  have hc₂ : N ≤ N * S := by simpa using mul_le_mul_of_nonneg_left hSone hN.le
  linarith [mul_le_mul hc₁ hc₂ hN.le (show 0 ≤ 1 - 2 * h by linarith)]

/-- A small Chernoff error in the rank increments and a small mean error give
a small relative error in the actual rank. -/
theorem rank_error_arithmetic {N S μ X h : ℝ} (hN : 0 < N) (hS : 0 < S)
    (hh : 0 < h) (hh' : h ≤ 1 / 16)
    (hInv : 1 / S ≤ h) (hlo : (1 - 2 * h) * (N * S) ≤ μ)
    (hhi : μ ≤ (1 + h) * (N * S)) (hX : |X - μ| ≤ h * μ) :
    |((N + X) / N) / S - 1| ≤ 5 * h := by
  have hpos : 0 < N * S := mul_pos hN hS
  have hterm : h * μ ≤ (2 * h) * (N * S) := by
    have hμ : μ ≤ 2 * (N * S) := hhi.trans
      (mul_le_mul_of_nonneg_right (by linarith) hpos.le)
    have hhμ := mul_le_mul_of_nonneg_left hμ hh.le
    linarith
  obtain ⟨hXL, hXU⟩ := abs_le.mp hX
  have hunit : N ≤ h * (N * S) := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hInv) hN.le
    linarith
  have hlower : (1 - 5 * h) * (N * S) ≤ N + X := by
    have := mul_nonneg hh.le hpos.le
    linarith
  have hupper : N + X ≤ (1 + 5 * h) * (N * S) := by
    have := mul_nonneg hh.le hpos.le
    linarith
  rw [div_div]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [(le_div_iff₀ hpos).mpr hlower]
  · linarith [(div_le_iff₀ hpos).mpr hupper]

end MarketFirstBridge.UniformGeometry
