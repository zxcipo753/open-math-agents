import OMAStatements.S_erdos_1220

/-!
# Reduction for Erdős Problem 1220

We unconditionally prove that any infinite `ℵ₀`-inaccessible cardinal `#V` strictly
exceeds the continuum `2 ^ ℵ₀` (hence `ℵ₁ < #V`). We then split the partition relation
`#V → (#V, ℵ₁)^2` according to whether the graph `G` admits an uncountable clique `K_{ℵ₁}`:
* `H1`: graphs containing a clique of cardinality `ℵ₁`,
* `H2`: `K_{ℵ₁}`-free graphs (which must contain an independent set of cardinality `ℵ₁`).
-/

namespace OMA.R_erdos_1220_R1

open Cardinal

private lemma continuum_lt_of_inacc {κ : Cardinal.{0}}
    (hinf : ℵ₀ ≤ κ) (hinacc : OMA.S_erdos_1220.Aleph0Inaccessible κ) :
    (2 : Cardinal.{0}) ^ ℵ₀ < κ := by
  have h2_lt : (2 : Cardinal.{0}) < ℵ₀ := by
    simp
  exact hinacc 2 (lt_of_lt_of_le h2_lt hinf)

def H1 : Prop :=
  ∀ V : Type, ℵ₀ ≤ #V → ¬ (#V).IsRegular →
    OMA.S_erdos_1220.Aleph0Inaccessible (#V) →
    OMA.S_erdos_1220.Aleph0Inaccessible (#V).ord.cof →
    ∀ G : SimpleGraph V, (∃ s : Set V, G.IsClique s ∧ #s = ℵ₁) →
      (∃ s : Set V, G.IsClique s ∧ #s = #V) ∨
      (∃ s : Set V, Gᶜ.IsClique s ∧ #s = ℵ₁)

def H2 : Prop :=
  ∀ V : Type, ℵ₀ ≤ #V → ¬ (#V).IsRegular →
    OMA.S_erdos_1220.Aleph0Inaccessible (#V) →
    OMA.S_erdos_1220.Aleph0Inaccessible (#V).ord.cof →
    ∀ G : SimpleGraph V, (¬ ∃ s : Set V, G.IsClique s ∧ #s = ℵ₁) →
      ∃ s : Set V, Gᶜ.IsClique s ∧ #s = ℵ₁

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1220.main := by
  intro h1 h2 V hinf hsing hinacc hcof G
  have _ := continuum_lt_of_inacc hinf hinacc
  by_cases hclq : ∃ s : Set V, G.IsClique s ∧ #s = ℵ₁
  · exact h1 V hinf hsing hinacc hcof G hclq
  · exact Or.inr (h2 V hinf hsing hinacc hcof G hclq)

end OMA.R_erdos_1220_R1
