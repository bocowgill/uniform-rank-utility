/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Moments.Basic

/-! # Mean-dependent concentration for sums of Bernoulli variables -/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem bernoulli_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    mgf (A.indicator (1 : Ω → ℝ)) μ t = 1 + μ.real A * (Real.exp t - 1) := by
  have he : (fun x ↦ Real.exp (t * A.indicator (1 : Ω → ℝ) x)) =
      (fun _ ↦ 1) + A.indicator (fun _ ↦ Real.exp t - 1) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [mgf, he]
  change (∫ x, (1 : ℝ) + A.indicator (fun _ ↦ Real.exp t - 1) x ∂μ) = _
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul]

private theorem integrable_exp_bernoulli {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * A.indicator (1 : Ω → ℝ) x)) μ := by
  apply Integrable.of_bound (by
    exact ((measurable_const.mul (measurable_one.indicator hA)).exp).aestronglyMeasurable)
    (max 1 (Real.exp t))
  filter_upwards with x
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact le_max_right _ _
  · simp only [indicator_of_notMem hx, mul_zero, Real.exp_zero, Real.norm_eq_abs, abs_one]
    exact le_max_left _ _

/-- On a finite product of probability spaces the normalized rank increments are
independent Bernoulli variables. Their exponential moment is controlled by their
total mean, even if the individual success probabilities differ. -/
theorem independent_indicator_mgf_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (t : ℝ) :
    let X (i : ι) (v : ι → Ω) := (A i).indicator (1 : Ω → ℝ) (v i)
    Integrable (fun v ↦ Real.exp (t * (∑ i, X i) v)) (Measure.pi μ) ∧
      mgf (∑ i, X i) (Measure.pi μ) t ≤ Real.exp ((∑ i, (μ i).real (A i)) * (Real.exp t - 1)) := by
  let X (i : ι) (v : ι → Ω) := (A i).indicator (1 : Ω → ℝ) (v i)
  have hX (i : ι) : Measurable (X i) :=
    (measurable_one.indicator (hA i)).comp (measurable_pi_apply i)
  have hI : iIndepFun X (Measure.pi μ) :=
    iIndepFun_pi (X := fun i ↦ (A i).indicator (1 : Ω → ℝ))
      (fun i ↦ (measurable_one.indicator (hA i)).aemeasurable)
  have hInt (i : ι) : Integrable (fun v ↦ Real.exp (t * X i v)) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable
      (integrable_exp_bernoulli (μ i) (hA i) t)
  refine ⟨hI.integrable_exp_mul_sum hX (fun i _ ↦ hInt i), ?_⟩
  rw [hI.mgf_sum hX Finset.univ]
  have he (i : ι) : mgf (X i) (Measure.pi μ) t = mgf ((A i).indicator 1) (μ i) t := by
    unfold mgf X
    rw [← (measurePreserving_eval μ i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable
        ((measurable_const.mul (measurable_one.indicator (hA i))).exp).aestronglyMeasurable]
  calc
    _ ≤ ∏ i : ι, Real.exp ((μ i).real (A i) * (Real.exp t - 1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
      intro i _
      rw [he i, bernoulli_mgf (μ i) (hA i) t]
      simpa only [add_comm] using Real.add_one_le_exp ((μ i).real (A i) * (Real.exp t - 1))
    _ = _ := by rw [← Real.exp_sum, Finset.sum_mul]

private theorem bernoulli_tilts {h : ℝ} (hh : 0 < h) :
    ∃ t > (0 : ℝ), ∃ s < (0 : ℝ),
      Real.exp t - 1 ≤ t * (1 + h / 2) ∧ Real.exp s - 1 ≤ s * (1 - h / 2) := by
  have hder : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hright : Tendsto (fun t ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hder.tendsto_slope_zero_right
  have hleft : Tendsto (fun s ↦ (Real.exp s - 1) / s) (𝓝[<] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hder.tendsto_slope_zero_left
  have htI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hsI : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Iio (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hT⟩ := (htI.and (hright.eventually_lt_const
    (show 1 < 1 + h / 2 by linarith))).exists
  obtain ⟨s, hs, hS⟩ := (hsI.and (hleft.eventually_const_lt
    (show 1 - h / 2 < 1 by linarith))).exists
  exact ⟨t, ht, s, hs, (div_lt_iff₀ ht).mp hT |>.le.trans_eq (mul_comm _ _),
    (lt_div_iff_of_neg hs).mp hS |>.le.trans_eq (mul_comm _ _)⟩

/-- Relative deviations of an arbitrary independent sum of Bernoulli variables
have exponentially small probability in the total mean, for fixed tolerance. -/
theorem sum_independent_indicators_tail {h : ℝ} (hh : 0 < h) :
    ∃ c > (0 : ℝ), ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
      (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (A : ι → Set Ω), (∀ i, MeasurableSet (A i)) →
      let M := ∑ i, (μ i).real (A i)
      (Measure.pi μ).real {v | h * M < |(∑ i, (A i).indicator (1 : Ω → ℝ) (v i)) - M|} ≤
        2 * Real.exp (-c * M) := by
  obtain ⟨t, ht, s, hs, hT, hS⟩ := bernoulli_tilts hh
  let c := min (t * (h / 2)) (-s * (h / 2))
  have hc : 0 < c := lt_min (by positivity) (mul_pos (neg_pos.mpr hs) (by positivity))
  refine ⟨c, hc, fun {ι Ω} _ _ μ _ A hA ↦ ?_⟩
  let X := ∑ i : ι, fun v : ι → Ω ↦ (A i).indicator (1 : Ω → ℝ) (v i)
  let M := ∑ i, (μ i).real (A i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  obtain ⟨hiU, heU⟩ := independent_indicator_mgf_le μ A hA t
  obtain ⟨hiD, heD⟩ := independent_indicator_mgf_le μ A hA s
  let U := {x | (1 + h) * M ≤ X x}
  let D := {x | X x ≤ (1 - h) * M}
  have hsub : {v : ι → Ω | h * M < |(∑ i, (A i).indicator (1 : Ω → ℝ) (v i)) - M|} ⊆ U ∪ D := by
    intro v hv
    have hv' : h * M < |X v - M| := by
      simpa only [X, Finset.sum_apply, mem_ofPred_eq] using hv
    rcases lt_abs.mp hv' with hv | hv
    · left
      change (1 + h) * M ≤ X v
      linarith
    · right
      change X v ≤ (1 - h) * M
      linarith
  have hU := measure_ge_le_exp_mul_mgf (X := X) ((1 + h) * M) ht.le hiU
  have hD := measure_le_le_exp_mul_mgf (X := X) ((1 - h) * M) hs.le hiD
  have hbU : (Measure.pi μ).real U ≤ Real.exp (-c * M) := hU.trans
    ((mul_le_mul_of_nonneg_left heU (Real.exp_nonneg _)).trans (by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left hT hM
      have h2 := mul_le_mul_of_nonneg_right (min_le_left (t * (h / 2)) (-s * (h / 2))) hM
      linarith))
  have hbD : (Measure.pi μ).real D ≤ Real.exp (-c * M) := hD.trans
    ((mul_le_mul_of_nonneg_left heD (Real.exp_nonneg _)).trans (by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left hS hM
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (t * (h / 2)) (-s * (h / 2))) hM
      linarith))
  change _ ≤ 2 * Real.exp (-c * M)
  exact ((measureReal_mono hsub).trans (measureReal_union_le U D)).trans (by linarith)

end MarketFirstBridge.UniformGeometry
