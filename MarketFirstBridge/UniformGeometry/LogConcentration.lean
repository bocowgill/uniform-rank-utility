/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.LogMoments
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Exponential concentration of the average logarithm -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory ProbabilityTheory Set StableCountSeparation
open scoped Topology

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem log_cgf_deriv :
    HasDerivAt (cgf Real.log (expMeasure 1)) (-Real.eulerMascheroniConstant) 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Real.log (expMeasure 1)) := by
    apply interior_mono (show Ioi (-1 : ℝ) ⊆ integrableExpSet Real.log (expMeasure 1) from
      fun _ ht ↦ integrable_exp_log (mem_Ioi.mp ht))
    rw [isOpen_Ioi.interior_eq]
    norm_num
  have h := (analyticAt_cgf h0).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero h0, probReal_univ, div_one, integral_log_expMeasure] at h
  exact h

private theorem exists_positive_log_tilt {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > (0 : ℝ), cgf Real.log (expMeasure 1) t ≤
      t * (-Real.eulerMascheroniConstant + δ / 2) := by
  have h : Tendsto (fun t ↦ cgf Real.log (expMeasure 1) t / t) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa [div_eq_inv_mul] using log_cgf_deriv.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hh⟩ := ((hpos.and
    (h.eventually_lt_const (show -Real.eulerMascheroniConstant <
      -Real.eulerMascheroniConstant + δ / 2 by linarith))) :
      ∀ᶠ t in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) ∧
        cgf Real.log (expMeasure 1) t / t < -Real.eulerMascheroniConstant + δ / 2).exists
  exact ⟨t, ht, (div_lt_iff₀ ht).mp hh |>.le.trans_eq (mul_comm _ _)⟩

private theorem exists_negative_log_tilt {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (-1 : ℝ) 0, cgf Real.log (expMeasure 1) t ≤
      t * (-Real.eulerMascheroniConstant - δ / 2) := by
  have h : Tendsto (fun t ↦ cgf Real.log (expMeasure 1) t / t) (𝓝[<] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa [div_eq_inv_mul] using log_cgf_deriv.tendsto_slope_zero_left
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Iio (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht, ht'⟩, hh⟩ := (((hneg.and
    (nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))).and
    (h.eventually_const_lt (show -Real.eulerMascheroniConstant - δ / 2 <
      -Real.eulerMascheroniConstant by linarith))) :
      ∀ᶠ t in 𝓝[<] 0, (t ∈ Iio (0 : ℝ) ∧ t ∈ Ioi (-1 : ℝ)) ∧
        -Real.eulerMascheroniConstant - δ / 2 < cgf Real.log (expMeasure 1) t / t).exists
  exact ⟨t, ⟨ht', ht⟩, (lt_div_iff_of_neg ht).mp hh |>.le.trans_eq (mul_comm _ _)⟩

private theorem reference_log_sum (n : ℕ) {t : ℝ} (ht : -1 < t) :
    let L : AssignedVector n → ℝ := ∑ i : Fin n, fun x ↦ Real.log (x i)
    Integrable (fun x ↦ Real.exp (t * L x)) (referenceVector n) ∧
      cgf L (referenceVector n) t = n * cgf Real.log (expMeasure 1) t := by
  let X (i : Fin n) (v : AssignedVector n) := Real.log (v i)
  have hX (i : Fin n) : Measurable (X i) := Real.measurable_log.comp (measurable_pi_apply i)
  have hI : iIndepFun X (referenceVector n) :=
    iIndepFun_pi (X := fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log.aemeasurable)
  have hInt (i : Fin n) : Integrable (fun x ↦ Real.exp (t * X i x)) (referenceVector n) :=
    (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).integrable_comp_of_integrable
      (integrable_exp_log ht)
  have heq (i : Fin n) : cgf (X i) (referenceVector n) t = cgf Real.log (expMeasure 1) t := by
    unfold cgf mgf X
    have hp : MeasurePreserving (Function.eval i) (referenceVector n) (expMeasure 1) :=
      measurePreserving_eval _ i
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
  change Integrable (fun x ↦ Real.exp (t * (∑ i, X i) x)) (referenceVector n) ∧
    cgf (∑ i, X i) (referenceVector n) t = _
  refine ⟨hI.integrable_exp_mul_sum hX (fun i _ ↦ hInt i), ?_⟩
  rw [hI.cgf_sum hX (fun i _ ↦ hInt i)]
  simp [heq, nsmul_eq_mul]

/-- Both tails of the average log reference mark are exponentially small at any
fixed positive tolerance around its mean. -/
theorem reference_log_mean_exponential {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 0 < n →
      (referenceVector n).real
        {x | δ < |(∑ i, Real.log (x i)) / n + Real.eulerMascheroniConstant|} ≤
          2 * Real.exp (-c * n) := by
  obtain ⟨t, ht, hT⟩ := exists_positive_log_tilt hδ
  obtain ⟨s, hs, hS⟩ := exists_negative_log_tilt hδ
  let c := min (t * (δ / 2)) (-s * (δ / 2))
  have hc : 0 < c := lt_min (by positivity) (mul_pos (neg_pos.mpr hs.2) (by positivity))
  refine ⟨c, hc, fun {n} hn ↦ ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ := referenceVector n
  let L : AssignedVector n → ℝ := ∑ i : Fin n, fun x ↦ Real.log (x i)
  let m := -Real.eulerMascheroniConstant
  let U := {x | (m + δ) * n ≤ L x}
  let D := {x | L x ≤ (m - δ) * n}
  have hsub : {x : AssignedVector n | δ < |(∑ i, Real.log (x i)) / n +
      Real.eulerMascheroniConstant|} ⊆ U ∪ D := by
    intro x hx
    rw [mem_ofPred_eq, lt_abs] at hx
    rcases hx with hx | hx
    · left
      change (m + δ) * n ≤ L x
      apply le_of_lt
      apply (lt_div_iff₀ hnR).mp
      dsimp [m]
      simp only [L, Finset.sum_apply]
      linarith
    · right
      change L x ≤ (m - δ) * n
      apply le_of_lt
      apply (div_lt_iff₀ hnR).mp
      dsimp [m]
      simp only [L, Finset.sum_apply]
      linarith
  obtain ⟨hiU, heU⟩ := reference_log_sum n (show -1 < t by linarith)
  obtain ⟨hiD, heD⟩ := reference_log_sum n hs.1
  have hU := measure_ge_le_exp_cgf (X := L) ((m + δ) * n) ht.le hiU
  have hD := measure_le_le_exp_cgf (X := L) ((m - δ) * n) hs.2.le hiD
  rw [heU] at hU
  rw [heD] at hD
  have hbU : μ.real U ≤ Real.exp (-c * n) := hU.trans (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_left hT hnR.le
    have hcU : c ≤ t * (δ / 2) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hcU hnR.le
    dsimp [m]
    linarith))
  have hbD : μ.real D ≤ Real.exp (-c * n) := hD.trans (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_left hS hnR.le
    have hcD : c ≤ -s * (δ / 2) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hcD hnR.le
    dsimp [m]
    linarith))
  exact ((measureReal_mono hsub).trans (measureReal_union_le U D)).trans
    (by linarith)

end MarketFirstBridge.UniformGeometry
