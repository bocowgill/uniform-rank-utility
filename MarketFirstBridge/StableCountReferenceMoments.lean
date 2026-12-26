/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountReference
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Exponential moments and a reference event of positive mass

The single-coordinate facts follow the exponential reference calculation in the
conditional logarithmic rank development. The bounds here use the rate-one vector law.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal


private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem expMeasure_one_density :
    expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

private theorem expMeasure_one_pdf_measurable : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

private theorem expMeasure_one_pdf_lt_top : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ := by
  exact ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top

private theorem expMeasure_one_pdf_smul_pow (k : ℕ) :
    (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • x ^ k) =
      (Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x) * x ^ k) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [exponentialPDF_eq, hx, Real.exp_nonneg]
  · simp [exponentialPDF_eq, hx]

theorem integrable_pow_expMeasure_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expMeasure 1) := by
  rw [expMeasure_one_density,
    integrable_withDensity_iff_integrable_smul' expMeasure_one_pdf_measurable
      expMeasure_one_pdf_lt_top,
    expMeasure_one_pdf_smul_pow, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have h : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using Real.GammaIntegral_convergent h

theorem integral_pow_expMeasure_one (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂expMeasure 1) = (k.factorial : ℝ) := by
  rw [expMeasure_one_density,
    integral_withDensity_eq_integral_toReal_smul expMeasure_one_pdf_measurable
      expMeasure_one_pdf_lt_top,
    expMeasure_one_pdf_smul_pow, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]
  have h : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
    (Real.Gamma_eq_integral h).symm

theorem expMeasure_one_real_Ioi {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure 1).real (Ioi x) = Real.exp (-x) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, probReal_univ, ite_eq_left hx, one_mul, sub_sub_cancel]

theorem ae_pos_expMeasure_one : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]
  simp only [not_lt]
  change expMeasure 1 (Iic 0) = 0
  rw [← measureReal_eq_zero_iff, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
  simp


open Filter
open scoped Topology

private theorem referenceVector_real_coord_gt (n : ℕ) (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    (referenceVector n).real {v | x < v i} = Real.exp (-x) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpres : MeasurePreserving (Function.eval i) (referenceVector n) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin n ↦ expMeasure 1) i
  change (referenceVector n).real (Function.eval i ⁻¹' Ioi x) = _
  rw [measureReal_def, ← Measure.map_apply hpres.measurable measurableSet_Ioi, hpres.map_eq,
    ← measureReal_def, expMeasure_one_real_Ioi hx]

theorem referenceVector_real_exists_gt_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (referenceVector n).real {v | ∃ i, x < v i} ≤ (n : ℝ) * Real.exp (-x) := by
  have h : {v : AssignedVector n | ∃ i, x < v i} = ⋃ i : Fin n, {v | x < v i} := by ext; simp
  rw [h]
  apply (measureReal_iUnion_fintype_le _).trans
  simp [referenceVector_real_coord_gt n _ hx]

private theorem measurePreserving_referenceCoord {n : ℕ} (i : Fin n) :
    MeasurePreserving (Function.eval i) (referenceVector n) (expMeasure 1) :=
  measurePreserving_eval _ i

private theorem integral_reference_powers (n k : ℕ) :
    (∫ v : AssignedVector n, ∑ i, v i ^ k ∂referenceVector n) = (n : ℝ) * k.factorial := by
  have hi (i : Fin n) : Integrable (fun v : AssignedVector n ↦ v i ^ k) (referenceVector n) :=
    (measurePreserving_referenceCoord i).integrable_comp_of_integrable
      (integrable_pow_expMeasure_one k)
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  have he (i : Fin n) : ∫ v : AssignedVector n, v i ^ k ∂referenceVector n =
      (k.factorial : ℝ) := by
    rw [← integral_pow_expMeasure_one]
    have hm : Measurable (fun z : ℝ ↦ z ^ k) := measurable_id.pow_const _
    have hp := measurePreserving_referenceCoord i
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he]
  simp [nsmul_eq_mul]

private theorem memLp_exp_id : MemLp (fun x : ℝ ↦ x) 2 (expMeasure 1) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_pow_expMeasure_one 2)

private theorem variance_exp_id : variance (fun x : ℝ ↦ x) (expMeasure 1) = 1 := by
  rw [variance_eq_sub memLp_exp_id]
  have hm := integral_pow_expMeasure_one 1
  have hs := integral_pow_expMeasure_one 2
  norm_num [pow_one, Nat.factorial_succ] at hm hs
  norm_num [hm, hs]

/-- Chebyshev bound for the sum of the independent reference scores. -/
theorem referenceVector_sum_deviation (n : ℕ) {d : ℝ} (hd : 0 < d) :
    referenceVector n {v | d ≤ |(∑ i, v i) - n|} ≤ ENNReal.ofReal (n / d ^ 2) := by
  have hp (i : Fin n) : MemLp (fun v : AssignedVector n ↦ v i) 2 (referenceVector n) :=
    memLp_exp_id.comp_measurePreserving (measurePreserving_referenceCoord i)
  have hv : variance (∑ i : Fin n, fun v : AssignedVector n ↦ v i) (referenceVector n) = n := by
    unfold referenceVector
    rw [variance_sum_pi (X := fun _ : Fin n ↦ fun x : ℝ ↦ x) (fun _ ↦ memLp_exp_id)]
    simp [variance_exp_id]
  have hmem : MemLp (∑ i : Fin n, fun v : AssignedVector n ↦ v i) 2 (referenceVector n) := by
    rw [show (∑ i : Fin n, fun v : AssignedVector n ↦ v i) =
      fun v ↦ ∑ i, v i by funext v; simp only [Finset.sum_apply]]
    exact memLp_finsetSum Finset.univ (fun i _ ↦ hp i)
  have hm : (∫ v : AssignedVector n, ∑ i, v i ∂referenceVector n) = n := by
    simpa using integral_reference_powers n 1
  simpa only [hv, Finset.sum_apply, hm] using meas_ge_le_variance_div_sq hmem hd

/-- The sum of squared reference scores is at most a fixed multiple of the size with
probability bounded away from zero. -/
theorem referenceVector_square_sum_tail {n : ℕ} {B : ℝ} (hn : 0 < n) (hB : 0 < B) :
    (referenceVector n).real {v | B * n ≤ ∑ i, v i ^ 2} ≤ 2 / B := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi (i : Fin n) : Integrable (fun v : AssignedVector n ↦ v i ^ 2) (referenceVector n) :=
    (measurePreserving_referenceCoord i).integrable_comp_of_integrable
      (integrable_pow_expMeasure_one 2)
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (referenceVector n) fun v ↦ Finset.sum_nonneg
      (s := Finset.univ) fun i _ ↦ sq_nonneg (v i))
    (integrable_finsetSum Finset.univ fun i _ ↦ hi i) (B * n)
  have hmean := integral_reference_powers n 2
  norm_num [Nat.factorial_succ] at hmean
  rw [hmean] at h
  apply (le_div_iff₀ hB).mpr
  nlinarith

end MarketFirstBridge.StableCountSeparation
