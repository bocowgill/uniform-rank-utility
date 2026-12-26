/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalConjecturesForMathlib.Combinatorics.SwitchingCostMatching
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-!
# Deterministic steps of the one-extra-worker disproof

Stability becomes a condition on smaller-is-better exponential marks. A forced row
then supplies a new assigned partner whose worker mark exceeds the current cutoff.
The discretization, growth, and terminal sum lemmas concern these recorded partners.
-/

@[expose] public section

namespace MarketFirstBridge.TargetFour

open SwitchingCostMatching

/-- Stability expressed with firm and worker tail marks and the discount $q=e^{-\varepsilon}$. -/
def MarksStable {n w : ℕ} (X Y : Fin n → Fin w → ℝ) (q : ℝ)
    (m : Matching n w) : Prop :=
  ∀ i j, j ≠ m i → X i j < q * X i (m i) →
    ¬ (∀ k, m k = j → Y i j < q * Y k j)

private theorem exp_neg_lt_discount_iff (u u' ε : ℝ) :
    Real.exp (-u') < Real.exp (-ε) * Real.exp (-u) ↔ u + ε < u' := by
  rw [← Real.exp_add, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- The raw utility model and its exponential mark formulation have the same stable matchings. -/
theorem marksStable_exp_neg_iff {n w : ℕ} (p : Profile n w) (ε : ℝ)
    (m : Matching n w) :
    MarksStable
        (fun i j ↦ Real.exp (-p (false, i, j)))
        (fun i j ↦ Real.exp (-p (true, i, j))) (Real.exp (-ε)) m ↔
      SwitchingCostMatching.IsStable p ε m := by
  simp only [MarksStable, SwitchingCostMatching.IsStable, SwitchingCostMatching.IsBlockingPair, exp_neg_lt_discount_iff]
  constructor
  · intro h i j hblock
    exact h i j hblock.1 hblock.2.1 hblock.2.2
  · intro h i j hij hfirm hworker
    exact h i j ⟨hij, hfirm, hworker⟩

/-- An injection into one extra worker leaves a worker unmatched. -/
theorem exists_unmatched {n : ℕ} (m : Matching n (n + 1)) :
    ∃ u, ∀ k, m k ≠ u := by
  by_contra! h
  have hc := Fintype.card_le_of_surjective m h
  simp at hc

/-- A forced unused firm must take a fresh worker with firm mark at most $t$ and worker mark
strictly above $b$. The earlier workers are recorded with valid lower marks $v$. -/
theorem forcedRow_assigned {n w : ℕ} {X Y : Fin n → Fin w → ℝ}
    {q t b : ℝ} {m : Matching n w} {i : Fin n} {u : Fin w}
    {J : Finset (Fin w)} {v : Fin w → ℝ}
    (hq : 0 < q) (hm : MarksStable X Y q m) (hu : ∀ k, m k ≠ u)
    (hJ : ∀ j ∈ J, ∃ k, m k = j) (hv : ∀ k, m k ∈ J → v (m k) ≤ Y k (m k))
    (hi : m i ∉ J)
    (htight : X i u < q * t ∨ ∃ j ∈ J, X i j < q * t ∧ Y i j < q * v j)
    (hnoGood : ∀ j, j ≠ u → j ∉ J → ¬ (X i j ≤ t ∧ Y i j ≤ b)) :
    X i (m i) ≤ t ∧ b < Y i (m i) := by
  have hX : X i (m i) ≤ t := by
    by_contra! ht
    have hqt : q * t < q * X i (m i) := mul_lt_mul_of_pos_left ht hq
    rcases htight with h | ⟨j, hj, hXj, hYj⟩
    · exact hm i u (Ne.symm (hu i)) (h.trans hqt) (fun k hk ↦ (hu k hk).elim)
    · have hji : j ≠ m i := by
        rintro rfl
        exact hi hj
      obtain ⟨k, hk⟩ := hJ j hj
      subst j
      apply hm i (m k) hji (hXj.trans hqt)
      intro l hl
      have hlk : l = k := m.injective hl
      subst l
      exact hYj.trans_le (mul_le_mul_of_nonneg_left (hv k hj) hq.le)
  exact ⟨hX, lt_of_not_ge (fun hY ↦ hnoGood (m i) (hu i) hi ⟨hX, hY⟩)⟩

/-- Every worker mark strictly above $b$ lies in a dyadic bin with lower endpoint at most one.
Any exponent whose lower endpoint already exceeds one bounds the index of this bin. -/
theorem exists_dyadicBin {b y : ℝ} {L : ℕ} (hby : b < y) (hy : y ≤ 1)
    (hL : 1 < (2 : ℝ) ^ L * b) :
    ∃ k : Fin L, (2 : ℝ) ^ (k : ℕ) * b ≤ y ∧ y ≤ 2 * ((2 : ℝ) ^ (k : ℕ) * b) := by
  let P : ℕ → Prop := fun k ↦ y < (2 : ℝ) ^ k * b
  have hex : ∃ k, P k := ⟨L, hy.trans_lt hL⟩
  have hs : P (Nat.find hex) := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro hzero
    rw [hzero] at hs
    simp [P] at hs
    exact (not_lt_of_ge hby.le) hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hkL : k < L := by
    have this := Nat.find_min' hex (show P L from hy.trans_lt hL)
    omega
  have hlo : ¬ P k := Nat.find_min hex (by omega)
  refine ⟨⟨k, hkL⟩, le_of_not_gt hlo, ?_⟩
  dsimp [P] at hs
  rw [hk, pow_succ] at hs
  change y ≤ 2 * ((2 : ℝ) ^ k * b)
  calc
    y ≤ (2 : ℝ) ^ k * 2 * b := hs.le
    _ = _ := by ring

/-- A positive scale admits a finite index bound for the dyadic bins. -/
theorem exists_dyadicBin_bound {b : ℝ} (hb : 0 < b) :
    ∃ L : ℕ, 1 < (2 : ℝ) ^ L * b := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / b) (by norm_num : (1 : ℝ) < 2)
  exact ⟨L, (div_lt_iff₀ hb).mp hL⟩

/-- From enough forced unused rows, a stable matching determines a labeled extension.
The firm labels are listed in increasing order and the worker labels omit the vacancy. -/
theorem exists_forcedExtension {n k L : ℕ} {X Y : Fin n → Fin (n + 1) → ℝ}
    {q t b : ℝ} {m : Matching n (n + 1)} {u : Fin (n + 1)} {J : Finset (Fin (n + 1))}
    {v : Fin (n + 1) → ℝ} {F : Finset (Fin n)}
    (hq : 0 < q) (hb : 0 < b) (hm : MarksStable X Y q m) (hu : ∀ i, m i ≠ u)
    (hJ : ∀ j ∈ J, ∃ i, m i = j) (hv : ∀ i, m i ∈ J → v (m i) ≤ Y i (m i))
    (hY : ∀ i, Y i (m i) ≤ 1) (hL : 1 < (2 : ℝ) ^ L * b)
    (hsize : k ≤ F.card)
    (hF : ∀ i ∈ F, m i ∉ J ∧
      (X i u < q * t ∨ ∃ j ∈ J, X i j < q * t ∧ Y i j < q * v j) ∧
      ∀ j, j ≠ u → j ∉ J → ¬ (X i j ≤ t ∧ Y i j ≤ b)) :
    ∃ (Q : Finset (Fin n)) (hQ : Q.card = k) (p : Fin k → Fin n) (bins : Fin k → Fin L),
      Q ⊆ F ∧ Function.Injective p ∧ Disjoint (Q.image m) (insert u J) ∧
      ∀ a : Fin k,
        let i := Q.orderEmbOfFin hQ a
        let j := u.succAbove (p a)
        let z := (2 : ℝ) ^ (bins a : ℕ) * b
        j = m i ∧ X i j ≤ t ∧ b ≤ z ∧ z ≤ Y i j ∧ Y i j ≤ 2 * z ∧ z ≤ 1 := by
  classical
  obtain ⟨Q, hQF, hQ⟩ := Finset.exists_subset_card_eq hsize
  let e := Q.orderEmbOfFin hQ
  have heF (a : Fin k) : e a ∈ F := hQF (Q.orderEmbOfFin_mem hQ a)
  have htest (a : Fin k) : X (e a) (m (e a)) ≤ t ∧ b < Y (e a) (m (e a)) :=
    let h := hF (e a) (heF a)
    forcedRow_assigned hq hm hu hJ hv h.1 h.2.1 h.2.2
  choose p hp using fun a : Fin k ↦ Fin.exists_succAbove_eq (hu (e a))
  choose bins hlo hhi using fun a : Fin k ↦
    exists_dyadicBin (htest a).2 (hY (e a)) hL
  refine ⟨Q, hQ, p, bins, hQF, ?_, ?_, ?_⟩
  · intro a a' ha
    apply e.injective
    apply m.injective
    rw [← hp a, ← hp a', ha]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hj' with hiu | hiJ
    · exact hu i hiu
    · exact (hF i (hQF hi)).1 hiJ
  · intro a
    change u.succAbove (p a) = m (e a) ∧ _
    rw [hp a]
    have hz : b ≤ (2 : ℝ) ^ (bins a : ℕ) * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hb.le
    exact ⟨rfl, (htest a).1, hz, hlo a, hhi a, (hlo a).trans (hY (e a))⟩

/-- An admissible trajectory reaches the stopping threshold if its required lower growth
would exceed that threshold by the last allowed stage. -/
theorem exists_terminal_of_growth {L : ℕ} {H : ℕ → Type*} {r B : ℝ}
    (D : (l : ℕ) → H l → ℝ) (admissible : (l : ℕ) → H l → Prop)
    (hr : 0 ≤ r) (hLast : B ≤ r ^ L)
    (hStart : ∃ p : H 0, admissible 0 p ∧ 1 ≤ D 0 p)
    (hNext : ∀ l < L, ∀ p, admissible l p → D l p < B →
      ∃ p' : H (l + 1), admissible (l + 1) p' ∧ r * D l p ≤ D (l + 1) p') :
    ∃ l ≤ L, ∃ p : H l, admissible l p ∧ B ≤ D l p := by
  by_contra! hStop
  have hprogress (l : ℕ) (hl : l ≤ L) :
      ∃ p : H l, admissible l p ∧ r ^ l ≤ D l p := by
    induction l with
    | zero => simpa using hStart
    | succ l ih =>
      obtain ⟨p, hp, hmass⟩ := ih (by omega)
      obtain ⟨p', hp', hmass'⟩ := hNext l (by omega) p hp (hStop l (by omega) p hp)
      exact ⟨p', hp', by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hmass hr).trans hmass'⟩
  obtain ⟨p, hp, hmass⟩ := hprogress L le_rfl
  exact (hLast.trans hmass).not_gt (hStop L le_rfl p hp)

/-- Adding distinct new witnesses of total lower mark at least $D/256$ grows the mass by that
amount. Each new witness contributes at least the stage scale. -/
theorem witnessMass_growth {w : ℕ} {J K : Finset (Fin w)} {v : Fin w → ℝ} {D b : ℝ}
    (hD : D = 1 + ∑ j ∈ J, v j) (hdisjoint : Disjoint J K)
    (hsize : D / 256 ≤ (K.card : ℝ) * b) (hb : ∀ j ∈ K, b ≤ v j) :
    D + D / 256 ≤ 1 + ∑ j ∈ J ∪ K, v j := by
  have hnew : (K.card : ℝ) * b ≤ ∑ j ∈ K, v j := by
    simpa using Finset.sum_le_sum hb
  rw [Finset.sum_union hdisjoint]
  linarith

/-- The upper tail over all assigned workers contains the lower-mark mass of any collection
of distinct witnesses whose lower marks already exceed the cutoff. -/
theorem witnessMass_le_tail {n w : ℕ} {m : Matching n w} {J : Finset (Fin w)}
    {Y : Fin n → Fin w → ℝ} {v : Fin w → ℝ} {b : ℝ}
    (hJ : ∀ j ∈ J, ∃ i, m i = j) (hY : ∀ i, 0 ≤ Y i (m i))
    (hv : ∀ i, m i ∈ J → v (m i) ≤ Y i (m i)) (hb : ∀ j ∈ J, b ≤ v j) :
    (∑ j ∈ J, v j) ≤
      ∑ i : Fin n, (if b ≤ Y i (m i) then Y i (m i) else 0) := by
  classical
  let I := Finset.univ.filter (fun i : Fin n ↦ m i ∈ J)
  have hIJ : I.image m = J := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      obtain ⟨i, rfl⟩ := hJ j hj
      exact ⟨i, hj, rfl⟩
  rw [← hIJ, Finset.sum_image m.injective.injOn]
  apply le_trans (Finset.sum_le_sum (s := I) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ I) ?_)
  · intro i hi
    have hiJ : m i ∈ J := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left ((hb _ hiJ).trans (hv i hiJ))]
    exact hv i hiJ
  · intro i _ _
    split_ifs
    · exact hY i
    · exact le_rfl

end MarketFirstBridge.TargetFour
