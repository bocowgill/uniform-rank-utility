/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.LogConcentration
public import MarketFirstBridge.StableCountExponentialTail
public import MarketFirstBridge.StableCountTransport
public import MarketFirstBridge.TargetFourUniformLaw

/-! # The logarithmic shape statistic of the reference vectors -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory ProbabilityTheory Set StableCountSeparation TargetFour

/-- The economy-wide average of the logarithms of a vector of marks. -/
noncomputable def logMean {n : ℕ} (x : AssignedVector n) : ℝ :=
  (∑ i, Real.log (x i)) / n

theorem measurable_logMean (n : ℕ) : Measurable (logMean (n := n)) := by
  unfold logMean
  exact (Finset.measurable_fun_sum _ fun i _ ↦
    Real.measurable_log.comp (measurable_pi_apply i)).div_const _

/-- Rescaling by the average subtracts its logarithm from the average log mark. -/
theorem logMean_normalize {n : ℕ} (hn : 0 < n) (x : AssignedVector n) (hx : ∀ i, 0 < x i) :
    logMean (fun i ↦ (n : ℝ) * x i / ∑ j, x j) =
      logMean x - Real.log ((∑ i, x i) / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hS : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  unfold logMean
  simp_rw [Real.log_div (mul_pos hnR (hx _)).ne' hS.ne', Real.log_mul hnR.ne' (hx _).ne',
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.log_div hS.ne' hnR.ne']
  field_simp
  ring

private theorem reference_normLogMean_exponential {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 0 < n →
      (referenceVector n).real {x | δ <
        |logMean (fun i ↦ (n : ℝ) * x i / ∑ j, x j) + Real.eulerMascheroniConstant|} ≤
          4 * Real.exp (-c * n) := by
  obtain ⟨d, hd, hlog⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)) (δ / 2) (by positivity)
  let η := min (d / 2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hηd : η < d := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨c₀, hc₀, htail⟩ := reference_log_mean_exponential (show 0 < δ / 2 by positivity)
  let c := min c₀ (η ^ 2 / 8)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨c, hc, fun {n} hn ↦ ?_⟩
  let μ := referenceVector n
  let S : Set (AssignedVector n) := {x | η < |(∑ i, x i) / n - 1|}
  let L : Set (AssignedVector n) := {x | δ / 2 < |logMean x + Real.eulerMascheroniConstant|}
  have hp : ∀ᵐ x ∂μ, ∀ i, 0 < x i := by
    let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      ae_expMeasure_pos
  have hmeasure : μ.real {x | δ <
        |logMean (fun i ↦ (n : ℝ) * x i / ∑ j, x j) + Real.eulerMascheroniConstant|} ≤
      μ.real (S ∪ L) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hp] with x hx hbad
    by_contra hnot
    have hg : |(∑ i, x i) / n - 1| ≤ η ∧ |logMean x + Real.eulerMascheroniConstant| ≤ δ / 2 := by
      change x ∉ S ∪ L at hnot
      simpa [S, L, not_lt] using hnot
    have hsmall : |Real.log ((∑ i, x i) / n)| < δ / 2 := by
      have hh := hlog (show dist ((∑ i, x i) / n) (1 : ℝ) < d by
        rw [Real.dist_eq]
        exact hg.1.trans_lt hηd)
      simpa [Real.dist_eq] using hh
    have htri := abs_add_le (logMean x + Real.eulerMascheroniConstant)
      (-Real.log ((∑ i, x i) / n))
    rw [← sub_eq_add_neg, abs_neg] at htri
    change δ < |logMean (fun i ↦ (n : ℝ) * x i / ∑ j, x j) +
      Real.eulerMascheroniConstant| at hbad
    rw [logMean_normalize hn x hx] at hbad
    rw [show logMean x - Real.log ((∑ i, x i) / n) + Real.eulerMascheroniConstant =
      logMean x + Real.eulerMascheroniConstant - Real.log ((∑ i, x i) / n) by ring] at hbad
    linarith
  have hS := referenceVector_bad_mean hn ⟨hη.le, min_le_right _ _⟩
  have hL := htail hn
  have hnR : (0 : ℝ) ≤ n := by positivity
  have ht₁ : Real.exp (-(n : ℝ) * η ^ 2 / 8) ≤ Real.exp (-c * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (show c ≤ η ^ 2 / 8 from min_le_right _ _) hnR]
  have ht₂ : Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-c * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (show c ≤ c₀ from min_le_left _ _) hnR]
  have hsum := hmeasure.trans (measureReal_union_le S L)
  change μ.real S ≤ _ at hS
  change μ.real L ≤ _ at hL
  linarith

/-- Neither normalized reference vector has an average log mark away from
the negative Euler–Mascheroni constant except with exponentially small probability. -/
theorem reference_utility_exponential {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 0 < n →
      ((referenceVector n).prod (referenceVector n)).real
        {z | δ < |logMean (referenceShape z).2.1 + Real.eulerMascheroniConstant| ∨
          δ < |logMean (referenceShape z).2.2 + Real.eulerMascheroniConstant|} ≤
          8 * Real.exp (-c * n) := by
  obtain ⟨c, hc, htail⟩ := reference_normLogMean_exponential hδ
  refine ⟨c, hc, fun {n} hn ↦ ?_⟩
  let μ := referenceVector n
  let A : Set (AssignedVector n) := {x | δ <
    |logMean (fun i ↦ (n : ℝ) * x i / ∑ j, x j) + Real.eulerMascheroniConstant|}
  have he : {z : AssignedPair n | δ <
        |logMean (referenceShape z).2.1 + Real.eulerMascheroniConstant| ∨
      δ < |logMean (referenceShape z).2.2 + Real.eulerMascheroniConstant|} =
        (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    ext z
    simp [A, referenceShape]
  rw [he]
  refine (measureReal_union_le _ _).trans ?_
  simp only [measureReal_prod_prod, probReal_univ, one_mul, mul_one]
  have hA : μ.real A ≤ _ := htail hn
  linarith

end MarketFirstBridge.UniformGeometry
