/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountReference
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Logarithmic moments of the exponential reference law

These scalar estimates identify the additive constant in the utility
calibration and supply the exponential moments for its concentration.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem measurable_exponentialPDF_one : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

private theorem expMeasure_log_weight (t : ℝ) :
    (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • Real.exp (t * Real.log x))
      =ᵐ[volume] (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x) * x ^ t) := by
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr h.le)]
    simp [exponentialPDF_of_neg h]
  · simp [exponentialPDF_of_nonneg h.le, Set.indicator_of_mem (mem_Ioi.mpr h),
      Real.rpow_def_of_pos h, mul_comm t (Real.log x), Real.exp_nonneg]

/-- The log of a rate-one exponential has finite exponential moments for parameters above -1. -/
theorem integrable_exp_log {t : ℝ} (ht : -1 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (t * Real.log x)) (expMeasure 1) := by
  rw [show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    integrable_withDensity_iff_integrable_smul'
      measurable_exponentialPDF_one
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply Integrable.congr _ (expMeasure_log_weight t).symm
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa [mul_comm, show 1 + t - 1 = t by ring] using
    (Real.GammaIntegral_convergent (show 0 < 1 + t by linarith))

/-- The logarithmic moment generating function is given by the Gamma integral. -/
theorem mgf_log_expMeasure {t : ℝ} (ht : -1 < t) :
    mgf Real.log (expMeasure 1) t = Real.Gamma (1 + t) := by
  rw [mgf, show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    integral_withDensity_eq_integral_toReal_smul
      measurable_exponentialPDF_one
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (expMeasure_log_weight t), integral_indicator measurableSet_Ioi,
    Real.Gamma_eq_integral (show 0 < 1 + t by linarith)]
  simp [show 1 + t - 1 = t by ring]

/-- The mean logarithm is the negative Euler–Mascheroni constant. -/
theorem integral_log_expMeasure :
    (∫ x : ℝ, Real.log x ∂expMeasure 1) = -Real.eulerMascheroniConstant := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Real.log (expMeasure 1)) := by
    apply interior_mono (show Ioi (-1 : ℝ) ⊆ integrableExpSet Real.log (expMeasure 1) from
      fun _ ht ↦ integrable_exp_log (mem_Ioi.mp ht))
    rw [isOpen_Ioi.interior_eq]
    norm_num
  have hg : HasDerivAt (fun t : ℝ ↦ Real.Gamma (1 + t)) (-Real.eulerMascheroniConstant) 0 := by
    have hi := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    simpa [Function.comp_def] using (show HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (1 + (0 : ℝ)) by
      simpa using Real.hasDerivAt_Gamma_one).comp 0 hi
  have heq : (fun t : ℝ ↦ Real.Gamma (1 + t)) =ᶠ[𝓝 0] mgf Real.log (expMeasure 1) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact (mgf_log_expMeasure (mem_Ioi.mp ht)).symm
  have hm := (hasDerivAt_mgf h0).deriv
  rw [(hg.congr_of_eventuallyEq heq.symm).deriv] at hm
  simpa using hm.symm

end MarketFirstBridge.UniformGeometry
