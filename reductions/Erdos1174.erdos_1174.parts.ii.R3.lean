import FormalConjectures.ErdosProblems.«1174»

/-!
# Reduction for Erdős Problem 1174, Part (ii)

We unconditionally prove that an injective monochromatic clique sequence `f : ℕ → V`
induces an infinite monochromatic clique `Set.range f` in `G`.
We decompose the countable-color Ramsey graph construction into two stages:
* `H1`: existence of a `K_{ℵ₁}`-free graph `G` forcing a monochromatic `K_{ℵ₀}`
  sequence in every 2-coloring of its edges,
* `H2`: upgrading the existence of such a 2-color Ramsey `K_{ℵ₁}`-free graph to one
  forcing a monochromatic `K_{ℵ₀}` sequence in every countable edge-coloring.
-/

namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R3

open Cardinal
open scoped Cardinal

private lemma monoClique_of_monoSeq {V : Type} {G : SimpleGraph V} {c : Sym2 V → ℕ}
    (h : ∃ f : ℕ → V, Function.Injective f ∧
      (∀ i j : ℕ, i ≠ j → G.Adj (f i) (f j)) ∧
      ∃ k : ℕ, ∀ i j : ℕ, i ≠ j → c s(f i, f j) = k) :
    ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k := by
  obtain ⟨f, hfinj, hadj, k, hcol⟩ := h
  refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hfinj, k, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hadj i j (fun hEq => hij (congrArg f hEq))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hcol i j (fun hEq => hij (congrArg f hEq))

def H1 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
    ∀ c : Sym2 V → ℕ, (∀ e, c e < 2) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j : ℕ, i ≠ j → G.Adj (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j : ℕ, i ≠ j → c s(f i, f j) = k

def H2 : Prop :=
  (∃ (V : Type) (G : SimpleGraph V),
    (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
    ∀ c : Sym2 V → ℕ, (∀ e, c e < 2) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j : ℕ, i ≠ j → G.Adj (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j : ℕ, i ≠ j → c s(f i, f j) = k) →
  ∃ (V : Type) (G : SimpleGraph V),
    (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
    ∀ c : Sym2 V → ℕ,
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j : ℕ, i ≠ j → G.Adj (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j : ℕ, i ≠ j → c s(f i, f j) = k

theorem main : H1 → H2 → type_of% @Erdos1174.erdos_1174.parts.ii := by
  intro h1 h2
  obtain ⟨V, G, hfree, hram⟩ := h2 h1
  exact ⟨V, G, hfree, fun c => monoClique_of_monoSeq (hram c)⟩

end OMA.R_Erdos1174_erdos_1174_parts_ii_R3
