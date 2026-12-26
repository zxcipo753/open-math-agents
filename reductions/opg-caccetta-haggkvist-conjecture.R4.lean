import OMAStatements.S_opg_caccetta_haggkvist_conjecture

/-!
# Directed-Triangle Threshold (`|V| ≤ 3 * r`) vs. Sub-Third Outdegree Split for Caccetta-Haggkvist

Splits the Caccetta-Haggkvist conjecture across the triangle threshold `n / r ≤ 3`:
1. `H1`: Minimum outdegree at least `n / 3` (`Fintype.card V ≤ 3 * r`), where `⌈n / r⌉ ≤ 3`.
2. `H2`: Sub-third minimum outdegree (`3 * r < Fintype.card V`).
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R4

open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → Fintype.card V ≤ 3 * r →
    (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → 3 * r < Fintype.card V →
    (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → type_of% @OMA.S_opg_caccetta_haggkvist_conjecture.main := by
  intro h1 h2 V _ _ G _ r hr hloop hout
  by_cases htri : Fintype.card V ≤ 3 * r
  · exact h1 V G r hr htri hloop hout
  · exact h2 V G r hr (by omega) hloop hout

end OMA.R_opg_caccetta_haggkvist_conjecture_R4
