import FormalConjectures.Paper.KotzigConjecture

/-!
# Edge-Count Parity Split (`Even n` vs. `Odd n`) for Kotzig's Cyclic Tree-Decomposition Conjecture (`R3`)

Splits `KotzigConjecture.kotzig_conjecture` into trees with an even number of edges (`Even n`, `H1`)
and trees with an odd number of edges (`Odd n`, `H2`).
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R3

/-- Kotzig's conjecture for trees with an even number of edges. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, Even n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- Kotzig's conjecture for trees with an odd number of edges. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, Odd n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → type_of% @KotzigConjecture.kotzig_conjecture := by
  intro h1 h2 V _ T hT n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 T hT n hev hn
  · exact h2 T hT n hodd hn

end OMA.R_KotzigConjecture_kotzig_conjecture_R3
