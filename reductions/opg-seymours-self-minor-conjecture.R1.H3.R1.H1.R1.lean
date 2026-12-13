import OMAReductions.R_opg_seymours_self_minor_conjecture_R1_H3_R1

/-!
# Separator-Emptiness Split (`F = ∅` vs. `F.Nonempty`) for Seymour's Self-Minor Conjecture (`R1.H3.R1.H1`)

Splits the sequence-of-rooted-cyclic-pieces minor embedding lemma
`opg-seymours-self-minor-conjecture.R1.H3.R1.H1` into:
- `H1`: unlabelled case (`F = ∅`, no exterior separator constraints),
- `H2`: nonempty finite separator (`F.Nonempty`, exterior adjacency preservation).
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R1_H3_R1_H1_R1

/-- Unlabelled rooted cyclic pieces (`F = ∅`): no exterior separator labels. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (P : ℕ → Set V),
    (∀ n, (P n).Finite) → (∀ n, (G.induce (P n)).Connected) →
    (∀ n, ¬ (G.induce (P n)).IsAcyclic) →
    (Pairwise fun i j => Disjoint (P i) (P j)) →
    ∀ r : ℕ → V, (∀ i, r i ∈ P i) →
    ∃ i j, i < j ∧ ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)

/-- Nonempty finite separator (`F.Nonempty`): rooted cyclic pieces preserving exterior adjacencies to `F`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (F : Set V), F.Finite → F.Nonempty →
    ∀ P : ℕ → Set V, (∀ n, (P n).Finite) → (∀ n, (G.induce (P n)).Connected) →
    (∀ n, ¬ (G.induce (P n)).IsAcyclic) →
    (∀ n, Disjoint (P n) F) → (Pairwise fun i j => Disjoint (P i) (P j)) →
    ∀ r : ℕ → V, (∀ i, r i ∈ P i) →
    ∃ i j, i < j ∧ ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∀ y ∈ F, G.Adj x y → ∃ a ∈ B x, G.Adj a y)

theorem main : H1 → H2 →
    OMA.R_opg_seymours_self_minor_conjecture_R1_H3_R1.H1 := by
  intro h1 h2 V G F hF P hPfin hPconn hPcyc hPdisj hPpair r hr
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨i, j, hij, B, hroot, hsub, hdisj, hadj⟩ :=
      h1 V G P hPfin hPconn hPcyc hPpair r hr
    exact ⟨i, j, hij, B, hroot, hsub, hdisj, hadj, fun _ _ _ hy => False.elim hy⟩
  · exact h2 V G F hF hFne P hPfin hPconn hPcyc hPdisj hPpair r hr

end OMA.R_opg_seymours_self_minor_conjecture_R1_H3_R1_H1_R1
