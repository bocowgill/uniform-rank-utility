/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Basic

/-!
# Existence of stable perfect matchings

A monotone map on sets of offers has a fixed point. Choosing the best unrejected offer
at that point gives a perfect matching. Utility ties are resolved by the partner's index.
The construction proves existence for every profile and every nonnegative switching cost.
-/

@[expose] public section

namespace MarketFirstBridge

open Set SwitchingCostMatching

private def firmKey {n : ℕ} (p : Profile n n) (i j : Fin n) : ℝ ×ₗ Fin n :=
  toLex (p (false, i, j), j)

private def workerKey {n : ℕ} (p : Profile n n) (i j : Fin n) : ℝ ×ₗ Fin n :=
  toLex (p (true, i, j), i)

private def rejectF {n : ℕ} (p : Profile n n) (A : Set (Fin n × Fin n)) :
    Set (Fin n × Fin n) :=
  {e | e ∈ A ∧ ∃ j, (e.1, j) ∈ A ∧ firmKey p e.1 e.2 < firmKey p e.1 j}

private def rejectW {n : ℕ} (p : Profile n n) (B : Set (Fin n × Fin n)) :
    Set (Fin n × Fin n) :=
  {e | e ∈ B ∧ ∃ i, (i, e.2) ∈ B ∧ workerKey p e.1 e.2 < workerKey p i e.2}

private theorem rejectF_mono {n : ℕ} (p : Profile n n) : Monotone (rejectF p) := by
  intro A B h e he
  obtain ⟨he, j, hj, hlt⟩ := he
  exact ⟨h he, j, h hj, hlt⟩

private theorem rejectW_mono {n : ℕ} (p : Profile n n) : Monotone (rejectW p) := by
  intro A B h e he
  obtain ⟨he, i, hi, hlt⟩ := he
  exact ⟨h he, i, h hi, hlt⟩

private def offerMap {n : ℕ} (p : Profile n n) :
    Set (Fin n × Fin n) →o Set (Fin n × Fin n) where
  toFun A := (rejectW p (rejectF p A)ᶜ)ᶜ
  monotone' := fun _ _ h ↦ compl_subset_compl.mpr
    (rejectW_mono p (compl_subset_compl.mpr (rejectF_mono p h)))

private theorem fixed_offers {n : ℕ} (p : Profile n n) :
    ∃ A B : Set (Fin n × Fin n), B = (rejectF p A)ᶜ ∧ A = (rejectW p B)ᶜ := by
  refine ⟨(offerMap p).lfp, (rejectF p (offerMap p).lfp)ᶜ, rfl, ?_⟩
  exact (offerMap p).map_lfp.symm

private theorem matching_of_fixed_offers {n : ℕ} (p : Profile n n)
    (A B : Set (Fin n × Fin n)) (hB : B = (rejectF p A)ᶜ)
    (hA : A = (rejectW p B)ᶜ) :
    ∃ M : PerfectMatching n, ∀ i, (i, M i) ∈ A ∩ B := by
  classical
  have hrow : ∀ i j k, (i, j) ∈ A ∩ B → (i, k) ∈ A ∩ B → j = k := by
    intro i j k hj hk
    have hnj : (i, j) ∉ rejectF p A := by simpa only [hB, mem_compl_iff] using hj.2
    have hnk : (i, k) ∉ rejectF p A := by simpa only [hB, mem_compl_iff] using hk.2
    have he : firmKey p i j = firmKey p i k := le_antisymm
      (le_of_not_gt fun h ↦ hnk ⟨hk.1, j, hj.1, h⟩)
      (le_of_not_gt fun h ↦ hnj ⟨hj.1, k, hk.1, h⟩)
    exact congrArg (fun x : ℝ ×ₗ Fin n ↦ (ofLex x).2) he
  have hcol : ∀ i k j, (i, j) ∈ A ∩ B → (k, j) ∈ A ∩ B → i = k := by
    intro i k j hi hk
    have hni : (i, j) ∉ rejectW p B := by simpa only [hA, mem_compl_iff] using hi.1
    have hnk : (k, j) ∉ rejectW p B := by simpa only [hA, mem_compl_iff] using hk.1
    have he : workerKey p i j = workerKey p k j := le_antisymm
      (le_of_not_gt fun h ↦ hnk ⟨hk.2, i, hi.2, h⟩)
      (le_of_not_gt fun h ↦ hni ⟨hi.2, k, hk.2, h⟩)
    exact congrArg (fun x : ℝ ×ₗ Fin n ↦ (ofLex x).2) he
  have hfirm : ∀ i, (∃ j, (i, j) ∈ A) → ∃ j, (i, j) ∈ A ∩ B := by
    intro i hi
    obtain ⟨j, hj, hmax⟩ := Set.exists_max_image {j | (i, j) ∈ A}
      (firmKey p i) (Set.toFinite _) hi
    refine ⟨j, hj, ?_⟩
    rw [hB]
    exact fun h ↦ (not_lt_of_ge (hmax h.2.choose h.2.choose_spec.1)) h.2.choose_spec.2
  have hworker : ∀ j, (∃ i, (i, j) ∈ B) → ∃ i, (i, j) ∈ A ∩ B := by
    intro j hj
    obtain ⟨i, hi, hmax⟩ := Set.exists_max_image {i | (i, j) ∈ B}
      (fun i ↦ workerKey p i j) (Set.toFinite _) hj
    refine ⟨i, ?_, hi⟩
    rw [hA]
    exact fun h ↦ (not_lt_of_ge (hmax h.2.choose h.2.choose_spec.1)) h.2.choose_spec.2
  have hall : ∀ i, ∃ j, (i, j) ∈ A ∩ B := by
    intro i
    by_contra hi
    have hnotA : ∀ j, (i, j) ∉ A := fun j hj ↦ hi (hfirm i ⟨j, hj⟩)
    have hcols : ∀ j, ∃ k, (k, j) ∈ A ∩ B := by
      intro j
      apply hworker j
      have hrej : (i, j) ∈ rejectW p B := by
        simpa only [hA, mem_compl_iff, not_not] using hnotA j
      exact ⟨i, hrej.1⟩
    choose f hf using hcols
    have hinj : Function.Injective f := fun j k h ↦
      hrow (f j) j k (hf j) (h ▸ hf k)
    obtain ⟨j, hj⟩ := (Finite.surjective_of_injective hinj) i
    exact hi ⟨j, hj ▸ hf j⟩
  choose f hf using hall
  have hinj : Function.Injective f := fun i k h ↦
    hcol i k (f i) (hf i) (h ▸ hf k)
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, hf⟩

/-- Every balanced utility profile admits a stable perfect matching at nonnegative cost.
No absence-of-ties hypothesis is needed. -/
theorem exists_isStable {n : ℕ} (p : Profile n n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : PerfectMatching n, SwitchingCostMatching.IsStable p ε M.toEmbedding := by
  obtain ⟨A, B, hB, hA⟩ := fixed_offers p
  obtain ⟨M, hM⟩ := matching_of_fixed_offers p A B hB hA
  refine ⟨M, ?_⟩
  intro i j hblock
  have hF : firmKey p i (M i) < firmKey p i j :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl
      ((le_add_of_nonneg_right hε).trans_lt hblock.2.1))
  have hnotF : (i, M i) ∉ rejectF p A := by
    simpa only [hB, mem_compl_iff] using (hM i).2
  have hij : (i, j) ∉ A := fun h ↦ hnotF ⟨(hM i).1, j, h, hF⟩
  have hijB : (i, j) ∈ B := by
    have hrej : (i, j) ∈ rejectW p B := by
      simpa only [hA, mem_compl_iff, not_not] using hij
    exact hrej.1
  have hcurrent : (M.symm j, j) ∈ A ∩ B := by simpa using hM (M.symm j)
  have hnotW : (M.symm j, j) ∉ rejectW p B := by
    simpa only [hA, mem_compl_iff] using hcurrent.1
  apply hnotW
  refine ⟨hcurrent.2, i, hijB, ?_⟩
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact Or.inl ((le_add_of_nonneg_right hε).trans_lt
    (hblock.2.2 (M.symm j) (M.apply_symm_apply j)))

/-- The finite stable set is nonempty at every nonnegative switching cost. -/
theorem stableMatchings_nonempty {n : ℕ} (p : Profile n n) {ε : ℝ} (hε : 0 ≤ ε) :
    (stableMatchings p ε).Nonempty := by
  obtain ⟨M, hM⟩ := exists_isStable p hε
  exact ⟨M, (mem_stableMatchings p ε M).mpr hM⟩

/-- The stable count is positive, including for the empty balanced market. -/
theorem stableCount_pos {n : ℕ} (p : Profile n n) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < stableCount p ε :=
  Finset.card_pos.mpr (stableMatchings_nonempty p hε)

end MarketFirstBridge
