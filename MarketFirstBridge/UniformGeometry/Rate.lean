/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.FirstMoment
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Growth of the first-moment factor

A sublinear worker surplus contributes a subexponential binomial factor.
The discount contributes another subexponential factor when it tends to one.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory Set SwitchingCostMatching
open scoped ENNReal Topology

private theorem choose_mul_pow_le {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (n.choose k : ℝ) * x ^ k ≤ (1 + x) ^ n := by
  rw [add_comm, add_pow]
  simpa [mul_comm] using
    (Finset.single_le_sum
      (f := fun i ↦ x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Choosing the vacancies in a market with sublinear surplus costs less
than any fixed exponential rate. -/
theorem eventually_choose_le_exp {k : ℕ → ℕ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ((n + k n).choose (k n) : ℝ) ≤ Real.exp (b * n) := by
  let x := b / 4
  have hx : 0 < x := by unfold x; positivity
  let L := max 1 |Real.log x|
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hlog : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hk.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hk.eventually_lt_const (show 0 < b / (2 * L) by positivity)] with n hn hkn he
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk₁ : (k n : ℝ) ≤ n := by
    simpa only [one_mul] using ((div_lt_iff₀ hnR).mp hkn).le
  have hk₂ : (k n : ℝ) * L ≤ b * n / 2 := by
    rw [div_lt_iff₀ hnR, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * L)] at he
    linarith
  have hchoose := choose_mul_pow_le (Nat.le_add_left (k n) n) hx.le
  apply (le_div_iff₀ (pow_pos hx _)).mpr at hchoose
  refine hchoose.trans ?_
  rw [show (1 + x) ^ (n + k n) = Real.exp (((n + k n : ℕ) : ℝ) * Real.log (1 + x)) by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)],
    show x ^ k n = Real.exp ((k n : ℝ) * Real.log x) by rw [Real.exp_natCast_mul, Real.exp_log hx],
    ← Real.exp_sub, Real.exp_le_exp]
  have hfirst : ((n + k n : ℕ) : ℝ) * Real.log (1 + x) ≤ (2 * n) * x := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have hsecond : -((k n : ℝ) * Real.log x) ≤ (k n : ℝ) * L := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_max_right _ _)) (by positivity)
  dsimp [x] at hfirst
  linarith

/-- The undiscounted factorial contribution has at most polynomial growth. -/
theorem eventually_factorial_ratio_le :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n.factorial : ℝ) * Real.exp (n + 17 / 8) / (n : ℝ) ^ n ≤ C * n := by
  let C := Real.sqrt Real.pi + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2 * C * Real.exp (17 / 8), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    Stirling.tendsto_stirlingSeq_sqrt_pi.eventually_lt_const
      (show Real.sqrt Real.pi < C by unfold C; linarith)] with n hn hs
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq :
      (n.factorial : ℝ) * Real.exp (n + 17 / 8) / (n : ℝ) ^ n =
        Stirling.stirlingSeq n * Real.sqrt (2 * n) * Real.exp (17 / 8) := by
    rw [Stirling.stirlingSeq, Real.exp_add, div_pow, ← Real.exp_natCast_mul, mul_one]
    field_simp [hnR.ne', (Real.exp_pos (n : ℝ)).ne',
      (Real.sqrt_pos.2 (show (0 : ℝ) < 2 * n by positivity)).ne']
  rw [heq]
  have hsqrt : Real.sqrt (2 * n) ≤ 2 * n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  have hh := mul_le_mul hs.le hsqrt (Real.sqrt_nonneg _) hC.le
  calc
    _ ≤ (C * (2 * n)) * Real.exp (17 / 8) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
    _ = _ := by ring

/-- An exponentially unlikely reference event beats the counting factor,
including the discount and all choices of vacancy set. -/
theorem tendsto_referenceFactor_mul_exp {k : ℕ → ℕ} {q : ℕ → ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 1)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ (referenceFactor n (k n) (q n)).toReal * Real.exp (-c * n))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hfact⟩ := eventually_factorial_ratio_le
  have hlog : Tendsto (fun n ↦ (-2 : ℝ) * Real.log (q n)) atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hq).const_mul
      (-2 : ℝ)
  have hlimit : Tendsto (fun n : ℕ ↦ 2 * C * (n : ℝ) ^ (3 : ℕ) *
      Real.exp (-(c / 3) * (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (c / 3)
      (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_natCast, mul_assoc] using h.const_mul (2 * C)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) ?_ hlimit
  filter_upwards [hfact, eventually_gt_atTop (0 : ℕ),
    hq.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
    hlog.eventually_lt_const (show 0 < c / 3 by positivity),
    eventually_choose_le_exp hk (show 0 < c / 3 by positivity)] with n hf hn hqn hl hchoose
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqpow : (q n)⁻¹ ^ n * (q n)⁻¹ ^ n ≤ Real.exp (c / 3 * n) := by
    rw [show (q n)⁻¹ ^ n = Real.exp ((n : ℝ) * (-Real.log (q n))) by
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hqn],
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hl.le (show (0 : ℝ) ≤ n by positivity)]
  have hpoly : ((n : ℝ) ^ 2 + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  rw [show (referenceFactor n (k n) (q n)).toReal =
      ((n + k n).choose (k n) : ℝ) * ((q n)⁻¹ ^ n * (q n)⁻¹ ^ n) *
        ((n : ℝ) ^ 2 + 1) * ((n.factorial : ℝ) * Real.exp (n + 17 / 8) / (n : ℝ) ^ n) by
        have hp : 0 ≤ Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n := by positivity
        simp only [referenceFactor, ENNReal.toReal_mul, ENNReal.toReal_natCast, card_matchings,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hqn.le), ENNReal.toReal_ofReal hp]
        push_cast
        ring]
  calc
    _ ≤ Real.exp (c / 3 * n) * Real.exp (c / 3 * n) *
        (2 * (n : ℝ) ^ 2) * (C * n) * Real.exp (-c * n) := by gcongr
    _ = _ := by
      rw [show Real.exp (c / 3 * (n : ℝ)) * Real.exp (c / 3 * n) *
          (2 * (n : ℝ) ^ 2) * (C * n) * Real.exp (-c * n) =
            (2 * C * (n : ℝ) ^ 3) *
              (Real.exp (c / 3 * n) * Real.exp (c / 3 * n) * Real.exp (-c * n)) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

end MarketFirstBridge.UniformGeometry
