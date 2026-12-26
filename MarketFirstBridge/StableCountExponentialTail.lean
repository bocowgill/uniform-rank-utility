/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountReferenceMoments
public import Mathlib.Probability.Moments.Basic

/-! # Chernoff bounds for the assigned-mark reference sums -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem lintegral_exp_reference {t : ℝ} (ht : t < 1) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂expMeasure 1) =
      ENNReal.ofReal (1 - t)⁻¹ := by
  change (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x))
      ∂(volume.withDensity (exponentialPDF 1))) = _
  have hexp (r : ℝ) : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume (hexp 1) (by fun_prop)]
  have h : exponentialPDF 1 * (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x))) =
      fun x ↦ ENNReal.ofReal ((1 - t)⁻¹) * exponentialPDF (1 - t) x := by
    funext x
    by_cases hx : 0 ≤ x
    · simp only [Pi.mul_apply, exponentialPDF_of_nonneg hx, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr ht.le)), ← Real.exp_add]
      congr 1
      rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr ht).ne', one_mul]
      congr 1
      ring
    · rw [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hx),
        exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul, mul_zero]
  rw [h, lintegral_const_mul _ (hexp _), lintegral_exponentialPDF_eq_one (sub_pos.mpr ht),
    mul_one]

private theorem integrable_exp_reference {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ Real.exp_nonneg (t * x)),
    lintegral_exp_reference ht]
  exact ENNReal.ofReal_lt_top

private theorem mgf_exp_reference {t : ℝ} (ht : t < 1) :
    mgf (fun x : ℝ ↦ x) (expMeasure 1) t = (1 - t)⁻¹ := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Real.exp_nonneg (t * x))
    (by fun_prop), lintegral_exp_reference ht,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr ht.le))]

private theorem inv_one_sub_le_exp {t : ℝ} (ht : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (t + 2 * t ^ 2) := by
  have hp : 0 < 1 - t := by linarith
  apply (Real.log_le_iff_le_exp (inv_pos.mpr hp)).mp
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hp]
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]

private theorem mgf_reference_sum_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    mgf (∑ i : Fin n, fun v : AssignedVector n ↦ v i) (referenceVector n) t ≤
      Real.exp ((n : ℝ) * (t + 2 * t ^ 2)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hi : iIndepFun (fun i : Fin n ↦ fun v : AssignedVector n ↦ v i) (referenceVector n) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  rw [hi.mgf_sum (fun i ↦ measurable_pi_apply i)]
  have hm (i : Fin n) : mgf (fun v : AssignedVector n ↦ v i) (referenceVector n) t = (1 - t)⁻¹ := by
    have hp : MeasurePreserving (Function.eval i) (referenceVector n) (expMeasure 1) :=
      measurePreserving_eval _ i
    rw [← mgf_exp_reference (show t < 1 by linarith), mgf, mgf, ← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (by fun_prop)]
  simp_rw [hm]
  calc
    _ ≤ ∏ _ : Fin n, Real.exp (t + 2 * t ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (by linarith))
        (fun _ _ ↦ inv_one_sub_le_exp ht)
    _ = _ := by rw [← Real.exp_sum]; simp [nsmul_eq_mul, mul_add]

private theorem integrable_exp_reference_sum (n : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun v ↦ Real.exp (t * (∑ i : Fin n, fun w : AssignedVector n ↦ w i) v))
      (referenceVector n) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hi : iIndepFun (fun i : Fin n ↦ fun v : AssignedVector n ↦ v i) (referenceVector n) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  refine hi.integrable_exp_mul_sum (fun i ↦ measurable_pi_apply i) (s := Finset.univ) ?_
  intro i _
  exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).integrable_comp_of_integrable
    (integrable_exp_reference ht)

/-- Both one-sided reference probabilities at relative deviation (h). -/
theorem referenceVector_sum_chernoff (n : ℕ) {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    (referenceVector n).real {v | (n : ℝ) + n * h ≤ ∑ i, v i} ≤
      Real.exp (-(n : ℝ) * h ^ 2 / 8) ∧
    (referenceVector n).real {v | (∑ i, v i) ≤ (n : ℝ) - n * h} ≤
      Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
  constructor
  · have hm := measure_ge_le_exp_mul_mgf
      (μ := referenceVector n) (X := ∑ i : Fin n, fun v : AssignedVector n ↦ v i)
      ((n : ℝ) + n * h) (t := h / 4) (by positivity)
      (integrable_exp_reference_sum n (by linarith))
    simp only [Finset.sum_apply] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (mgf_reference_sum_le n (by linarith))
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  · have hm := measure_le_le_exp_mul_mgf
      (μ := referenceVector n) (X := ∑ i : Fin n, fun v : AssignedVector n ↦ v i)
      ((n : ℝ) - n * h) (t := -h / 4) (by linarith)
      (integrable_exp_reference_sum n (by linarith))
    simp only [Finset.sum_apply] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (mgf_reference_sum_le n (by linarith))
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring

/-- The mean of the rate-one reference marks concentrates at one. -/
theorem referenceVector_bad_mean {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : h ∈ Icc 0 1) :
    (referenceVector n).real {v | h < |(∑ i, v i) / n - 1|} ≤
      2 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hU, hD⟩ := referenceVector_sum_chernoff n hh.1 hh.2
  have hsub : {v : AssignedVector n | h < |(∑ i, v i) / n - 1|} ⊆
      {v | (n : ℝ) + n * h ≤ ∑ i, v i} ∪ {v | (∑ i, v i) ≤ (n : ℝ) - n * h} := by
    intro v hv
    rcases lt_abs.mp (show h < |(∑ i, v i) / n - 1| from hv) with hp | hp
    · left
      change (n : ℝ) + n * _ ≤ ∑ i, v i
      have hh : 1 + h < (∑ i, v i) / n := by linarith
      nlinarith [(lt_div_iff₀ hn').mp hh]
    · right
      change (∑ i, v i) ≤ (n : ℝ) - n * _
      have hh : (∑ i, v i) / n < 1 - h := by linarith
      nlinarith [(div_lt_iff₀ hn').mp hh]
  have hu := (measureReal_mono (μ := referenceVector n) hsub).trans (measureReal_union_le _ _)
  linarith [hu.trans (add_le_add hU hD)]

end MarketFirstBridge.StableCountSeparation
