import OMAStatements.S_erdos_778

/-!
# Strategy-Invariant Reduction for Erdős Problem 778

Reduces Bob's non-losing strategy in the clique-building game on `K_n` (`n ≥ 3`) to the existence
of a Bob-maintainable even-ply game invariant, split by the parity of the total edge count
`|E(K_n)| = n(n - 1)/2` (which determines whether Bob or Alice takes the last edge):
- `H1`: existence of an even-ply Bob invariant when `|E(K_n)|` is even,
- `H2`: existence of an even-ply Bob invariant when `|E(K_n)|` is odd.
-/

open OMA.S_erdos_778

namespace OMA.R_erdos_778_R1

private lemma sdiff_insert_left {α : Type*} [DecidableEq α] (E R B : Finset α) (e : α) :
    E \ (insert e R ∪ B) = (E \ (R ∪ B)).erase e := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  tauto

private lemma sdiff_insert_right {α : Type*} [DecidableEq α] (E R B : Finset α) (e : α) :
    E \ (R ∪ insert e B) = (E \ (R ∪ B)).erase e := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  tauto

private lemma not_aliceForces_of_invariant {n : ℕ}
    {Inv : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hInv :
      Inv ∅ ∅ ∧
      ∀ R B : Finset (Sym2 (Fin n)),
        R.card = B.card → Disjoint R B → R ∪ B ⊆ edges n → Inv R B →
          (edges n \ (R ∪ B) = ∅ → cliqueSize R ≤ cliqueSize B) ∧
          (∀ e ∈ edges n \ (R ∪ B),
            edges n \ (insert e R ∪ B) = ∅ → cliqueSize (insert e R) ≤ cliqueSize B) ∧
          (∀ e₁ ∈ edges n \ (R ∪ B),
            (edges n \ (insert e₁ R ∪ B)).Nonempty →
            ∃ e₂ ∈ edges n \ (insert e₁ R ∪ B), Inv (insert e₁ R) (insert e₂ B))) :
    ∀ m : ℕ, ∀ R B : Finset (Sym2 (Fin n)),
      R.card = B.card → Disjoint R B → R ∪ B ⊆ edges n →
      (edges n \ (R ∪ B)).card = m → Inv R B → ¬ AliceForces m R B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro R B hcard hdisj hsub hm hIR
    have hstep := hInv.2 R B hcard hdisj hsub hIR
    match m with
    | 0 =>
      have hempty : edges n \ (R ∪ B) = ∅ := Finset.card_eq_zero.mp hm
      have hle : cliqueSize R ≤ cliqueSize B := hstep.1 hempty
      simp only [AliceForces]
      omega
    | 1 =>
      simp only [AliceForces, hcard, ↓reduceIte]
      rintro ⟨e₁, he₁, hwin⟩
      have h1 : (edges n \ (insert e₁ R ∪ B)).card = 0 := by
        rw [sdiff_insert_left, Finset.card_erase_of_mem he₁, hm]
      have hempty : edges n \ (insert e₁ R ∪ B) = ∅ := Finset.card_eq_zero.mp h1
      have hle : cliqueSize (insert e₁ R) ≤ cliqueSize B := hstep.2.1 e₁ he₁ hempty
      omega
    | k + 2 =>
      simp only [AliceForces, hcard, ↓reduceIte]
      rintro ⟨e₁, he₁, hnext⟩
      have he₁_not : e₁ ∉ R ∪ B := (Finset.mem_sdiff.mp he₁).2
      have he₁_notR : e₁ ∉ R := fun h => he₁_not (Finset.mem_union_left B h)
      have he₁_notB : e₁ ∉ B := fun h => he₁_not (Finset.mem_union_right R h)
      have hcard1 : (insert e₁ R).card = B.card + 1 := by
        rw [Finset.card_insert_of_notMem he₁_notR, hcard]
      have hne_card : (insert e₁ R).card ≠ B.card := by omega
      simp only [hne_card, ↓reduceIte] at hnext
      have hrem1 : (edges n \ (insert e₁ R ∪ B)).card = k + 1 := by
        rw [sdiff_insert_left, Finset.card_erase_of_mem he₁, hm]
        omega
      have hne1 : (edges n \ (insert e₁ R ∪ B)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨e₂, he₂, hIR'⟩ := hstep.2.2 e₁ he₁ hne1
      have hfor := hnext e₂ he₂
      have he₂_not : e₂ ∉ insert e₁ R ∪ B := (Finset.mem_sdiff.mp he₂).2
      have he₂_notR1 : e₂ ∉ insert e₁ R := fun h => he₂_not (Finset.mem_union_left B h)
      have he₂_notB : e₂ ∉ B := fun h => he₂_not (Finset.mem_union_right _ h)
      have hcard2 : (insert e₁ R).card = (insert e₂ B).card := by
        rw [Finset.card_insert_of_notMem he₂_notB, hcard1]
      have hdisj2 : Disjoint (insert e₁ R) (insert e₂ B) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_insert.mp hx' with rfl | hxB
        · exact he₂_notR1 hx
        · rcases Finset.mem_insert.mp hx with rfl | hxR
          · exact he₁_notB hxB
          · exact Finset.disjoint_left.mp hdisj hxR hxB
      have hsub2 : insert e₁ R ∪ insert e₂ B ⊆ edges n := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_insert.mp hx1 with rfl | hxR
          · exact (Finset.mem_sdiff.mp he₁).1
          · exact hsub (Finset.mem_union_left B hxR)
        · rcases Finset.mem_insert.mp hx2 with rfl | hxB
          · exact (Finset.mem_sdiff.mp he₂).1
          · exact hsub (Finset.mem_union_right R hxB)
      have hrem2 : (edges n \ (insert e₁ R ∪ insert e₂ B)).card = k := by
        rw [sdiff_insert_right, Finset.card_erase_of_mem he₂, hrem1]
        omega
      exact ih k (by omega) (insert e₁ R) (insert e₂ B) hcard2 hdisj2 hsub2 hrem2 hIR' hfor

/-- Even-edge-count complete graphs (`n ≥ 3`, `Even |E(K_n)|`, Bob moves last): existence of
an even-ply Bob strategy invariant. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even (edges n).card →
    ∃ Inv : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop,
      Inv ∅ ∅ ∧
      ∀ R B : Finset (Sym2 (Fin n)),
        R.card = B.card → Disjoint R B → R ∪ B ⊆ edges n → Inv R B →
          (edges n \ (R ∪ B) = ∅ → cliqueSize R ≤ cliqueSize B) ∧
          (∀ e ∈ edges n \ (R ∪ B),
            edges n \ (insert e R ∪ B) = ∅ → cliqueSize (insert e R) ≤ cliqueSize B) ∧
          (∀ e₁ ∈ edges n \ (R ∪ B),
            (edges n \ (insert e₁ R ∪ B)).Nonempty →
            ∃ e₂ ∈ edges n \ (insert e₁ R ∪ B), Inv (insert e₁ R) (insert e₂ B))

/-- Odd-edge-count complete graphs (`n ≥ 3`, `Odd |E(K_n)|`, Alice moves last): existence of
an even-ply Bob strategy invariant. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd (edges n).card →
    ∃ Inv : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop,
      Inv ∅ ∅ ∧
      ∀ R B : Finset (Sym2 (Fin n)),
        R.card = B.card → Disjoint R B → R ∪ B ⊆ edges n → Inv R B →
          (edges n \ (R ∪ B) = ∅ → cliqueSize R ≤ cliqueSize B) ∧
          (∀ e ∈ edges n \ (R ∪ B),
            edges n \ (insert e R ∪ B) = ∅ → cliqueSize (insert e R) ≤ cliqueSize B) ∧
          (∀ e₁ ∈ edges n \ (R ∪ B),
            (edges n \ (insert e₁ R ∪ B)).Nonempty →
            ∃ e₂ ∈ edges n \ (insert e₁ R ∪ B), Inv (insert e₁ R) (insert e₂ B))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_778.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd (edges n).card with he | ho
  · obtain ⟨Inv, hInv⟩ := h1 n hn he
    exact not_aliceForces_of_invariant hInv (edges n).card ∅ ∅ rfl
      (Finset.disjoint_empty_left ∅) (by simp) (by simp) hInv.1
  · obtain ⟨Inv, hInv⟩ := h2 n hn ho
    exact not_aliceForces_of_invariant hInv (edges n).card ∅ ∅ rfl
      (Finset.disjoint_empty_left ∅) (by simp) (by simp) hInv.1

end OMA.R_erdos_778_R1
