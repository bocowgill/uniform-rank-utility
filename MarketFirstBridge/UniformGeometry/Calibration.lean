/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.UniformGeometry.Statement
public import MarketFirstBridge.Existence

/-!
# Passing from assigned marks to observed ranks

These deterministic reductions isolate the probability estimates needed for
the uniform laws. They apply pointwise to each stable assignment.
-/

@[expose] public section

namespace MarketFirstBridge.UniformGeometry

open Filter MeasureTheory SwitchingCostMatching
open scoped Topology

/-- Sum of the exponential tail marks of the assigned firm utilities. -/
noncomputable def firmMarkSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  ∑ i : Fin n, Real.exp (-p (false, i, m i))

/-- Sum of the exponential tail marks of the assigned worker utilities. -/
noncomputable def workerMarkSum {n w : ℕ} (p : Profile n w) (m : Matching n w) : ℝ :=
  ∑ i : Fin n, Real.exp (-p (true, i, m i))

theorem firmMarkSum_pos {n w : ℕ} (hn : 0 < n) (p : Profile n w) (m : Matching n w) :
    0 < firmMarkSum p m := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem workerMarkSum_pos {n w : ℕ} (hn : 0 < n) (p : Profile n w) (m : Matching n w) :
    0 < workerMarkSum p m := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The stable set is nonempty also at the balanced boundary. -/
theorem exists_stable {n k : ℕ} (p : Profile n (n + k)) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ m : Matching n (n + k), SwitchingCostMatching.IsStable p ε m := by
  cases k with
  | zero =>
      obtain ⟨m, hm⟩ := MarketFirstBridge.exists_isStable p hε
      exact ⟨m.toEmbedding, hm⟩
  | succ k =>
      exact Imbalanced.exists_isStable p (by omega) hε

/-- Three positive ratios close to one have product close to one. -/
theorem rankProduct_transfer :
    ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ a b c : ℝ,
      |a - 1| ≤ η → |b - 1| ≤ η → |c - 1| ≤ η → |a * b * c - 1| ≤ δ := by
  intro δ hδ
  let η := min (1 / 2 : ℝ) (δ / 8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 2 := min_le_left _ _
  have hη₂ : η ≤ δ / 8 := min_le_right _ _
  refine ⟨η, hη, fun a b c ha hb hc ↦ ?_⟩
  have habs : |a| ≤ 2 := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith
  have hbabs : |b| ≤ 2 := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  rw [show a * b * c - 1 = a * b * (c - 1) + a * (b - 1) + (a - 1) by ring]
  calc
    _ ≤ |a * b * (c - 1) + a * (b - 1)| + |a - 1| := abs_add_le _ _
    _ ≤ (|a| * |b| * |c - 1| + |a| * |b - 1|) + |a - 1| := by
      exact add_le_add (by simpa only [abs_mul] using
        (abs_add_le (a * b * (c - 1)) (a * (b - 1)))) le_rfl
    _ ≤ (2 * 2 * η + 2 * η) + η := by gcongr
    _ ≤ δ := by linarith

/-- When the rank-to-mark ratio is near one, the calibration error changes by a small
additive amount, uniformly in the size of the market and in the assigned marks. -/
theorem utility_transfer :
    ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {N u S R : ℝ}, 0 < N → 0 < S → 0 < R →
      |R / S - 1| ≤ η →
      |u - (Real.log (N / S) + Real.eulerMascheroniConstant)| ≤ η →
      |u - (Real.log (N / R) + Real.eulerMascheroniConstant)| ≤ δ := by
  intro δ hδ
  obtain ⟨d, hd, hlog⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)) (δ / 2) (by positivity)
  let η := min (d / 2) (δ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηd : η < d := (min_le_left _ _).trans_lt (by linarith)
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  refine ⟨η, hη, fun {N u S R} hN hS hR hratio hu ↦ ?_⟩
  have hsmall : |Real.log (R / S)| < δ / 2 := by
    have hh := hlog (show dist (R / S) (1 : ℝ) < d by
      rw [Real.dist_eq]
      exact hratio.trans_lt hηd)
    simpa [Real.dist_eq] using hh
  rw [show u - (Real.log (N / R) + Real.eulerMascheroniConstant) =
      (u - (Real.log (N / S) + Real.eulerMascheroniConstant)) + Real.log (R / S) by
      rw [Real.log_div hN.ne' hR.ne', Real.log_div hN.ne' hS.ne',
        Real.log_div hR.ne' hS.ne']
      ring]
  exact (abs_add_le _ _).trans (by linarith)

end MarketFirstBridge.UniformGeometry
