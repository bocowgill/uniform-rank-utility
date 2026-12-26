/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.TargetFourAssignmentLaw
public import Mathlib.Probability.ConditionalProbability

/-!
# The rank contributions of a single unassigned cell

The nonblocking restriction removes a subset of the cells that beat an
assigned mark. This gives exact conditional probabilities for the
Bernoulli variables whose sums determine the ranks.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open MeasureTheory ProbabilityTheory Set TargetFour
open scoped ENNReal

/-- Conditioning on avoiding a set removes exactly its mass from any larger event. -/
theorem measureReal_cond_compl_of_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) (h : B ⊆ A) :
    (cond μ Bᶜ).real A = (μ.real A - μ.real B) / (1 - μ.real B) := by
  rw [measureReal_def, cond_apply hB.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [show Bᶜ ∩ A = A \ B from inter_comm _ _, ← measureReal_def, ← measureReal_def,
    measureReal_sdiff h hB, probReal_compl_eq_one_sub hB, div_eq_inv_mul]

private theorem beat_probability_le {x a : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hx : x ≤ 1) (ha1 : a < 1) :
    (x - a) / (1 - a) ∈ Icc (x - a) x := by
  refine ⟨(le_div_iff₀ (sub_pos.mpr ha1)).mpr ?_, (div_le_iff₀ (sub_pos.mpr ha1)).mpr ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hax)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx)]

/-- Cutting out the blocking rectangle decreases both beat probabilities by
at most the rectangle's area. -/
theorem matchedCell_beatProbabilities (x y a b : unitInterval)
    (hax : a ≤ x) (hby : b ≤ y) (harea : (a : ℝ) * b < 1) :
    let B := Iio a ×ˢ Iio b
    (cond marksCellMeasure Bᶜ).real (Iic x ×ˢ univ) ∈
        Icc ((x : ℝ) - (a : ℝ) * b) x ∧
      (cond marksCellMeasure Bᶜ).real (univ ×ˢ Iic y) ∈
        Icc ((y : ℝ) - (a : ℝ) * b) y := by
  let B := Iio a ×ˢ Iio b
  have hB : MeasurableSet B := measurableSet_Iio.prod measurableSet_Iio
  have hmass : marksCellMeasure.real B = (a : ℝ) * b := by
    rw [show B = Iio a ×ˢ Iio b from rfl, marksCellMeasure, measureReal_prod_prod]
    simp [measureReal_def, unitInterval.volume_Iio, a.property.1, b.property.1]
  have hleft : B ⊆ Iic x ×ˢ univ :=
    fun _ hz ↦ ⟨(hz.1.le.trans hax), mem_univ _⟩
  have hright : B ⊆ univ ×ˢ Iic y :=
    fun _ hz ↦ ⟨mem_univ _, (hz.2.le.trans hby)⟩
  have hmassF : marksCellMeasure.real (Iic x ×ˢ (univ : Set unitInterval)) = x := by
    rw [marksCellMeasure, measureReal_prod_prod, probReal_univ, mul_one]
    simp [measureReal_def, unitInterval.volume_Iic, x.property.1]
  have hmassW : marksCellMeasure.real ((univ : Set unitInterval) ×ˢ Iic y) = y := by
    rw [marksCellMeasure, measureReal_prod_prod, probReal_univ, one_mul]
    simp [measureReal_def, unitInterval.volume_Iic, y.property.1]
  change (cond marksCellMeasure Bᶜ).real (Iic x ×ˢ univ) ∈ _ ∧
    (cond marksCellMeasure Bᶜ).real (univ ×ˢ Iic y) ∈ _
  rw [measureReal_cond_compl_of_subset _ hB hleft, measureReal_cond_compl_of_subset _ hB hright,
    hmassF, hmassW, hmass]
  have hab₀ := mul_nonneg a.property.1 b.property.1
  have habx : (a : ℝ) * b ≤ x := mul_le_of_le_one_right a.property.1 b.property.2 |>.trans hax
  have haby : (a : ℝ) * b ≤ y := mul_le_of_le_one_left b.property.1 a.property.2 |>.trans hby
  exact ⟨beat_probability_le hab₀ habx x.property.2 harea,
    beat_probability_le hab₀ haby y.property.2 harea⟩

/-- In a vacancy cell the firm beat probability is at most its unconditioned mark. -/
theorem vacancyCell_beatProbability (x a : unitInterval) (hax : a ≤ x) (ha1 : (a : ℝ) < 1) :
    (cond marksCellMeasure (Iio a ×ˢ (univ : Set unitInterval))ᶜ).real
      (Iic x ×ˢ (univ : Set unitInterval)) ∈ Icc 0 (x : ℝ) := by
  let B := Iio a ×ˢ (univ : Set unitInterval)
  let A := Iic x ×ˢ (univ : Set unitInterval)
  have hB : MeasurableSet B := measurableSet_Iio.prod MeasurableSet.univ
  have hsub : B ⊆ A := fun _ hz ↦ ⟨hz.1.le.trans hax, mem_univ _⟩
  have hmass : marksCellMeasure.real B = a := by
    rw [show B = Iio a ×ˢ univ from rfl, marksCellMeasure, measureReal_prod_prod, probReal_univ,
      mul_one]
    simp [measureReal_def, unitInterval.volume_Iio, a.property.1]
  have hmassA : marksCellMeasure.real A = x := by
    rw [show A = Iic x ×ˢ univ from rfl, marksCellMeasure, measureReal_prod_prod, probReal_univ,
      mul_one]
    simp [measureReal_def, unitInterval.volume_Iic, x.property.1]
  change (cond marksCellMeasure Bᶜ).real A ∈ Icc 0 _
  rw [measureReal_cond_compl_of_subset _ hB hsub, hmassA, hmass]
  exact ⟨div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr ha1).le,
    (beat_probability_le a.property.1 hax x.property.2 ha1).2⟩

end MarketFirstBridge.UniformGeometry
