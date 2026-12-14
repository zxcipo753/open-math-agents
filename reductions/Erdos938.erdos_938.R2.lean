import FormalConjectures.ErdosProblems.«938»

/-!
# Reduction for Erdős Problem 938

We split the set of three-term arithmetic progressions of consecutive powerful numbers
by the parity of the starting index `k`:
* `H1`: even starting index `k`,
* `H2`: odd starting index `k`.
-/

namespace OMA.R_Erdos938_erdos_938_R2

open Nat

def H1 : Prop :=
  {P : Finset ℕ | (P : Set ℕ).IsAPOfLength 3 ∧ ∃ k : ℕ, Even k ∧
    P = {nth Powerful k, nth Powerful (k + 1), nth Powerful (k + 2)}}.Finite

def H2 : Prop :=
  {P : Finset ℕ | (P : Set ℕ).IsAPOfLength 3 ∧ ∃ k : ℕ, Odd k ∧
    P = {nth Powerful k, nth Powerful (k + 1), nth Powerful (k + 2)}}.Finite

theorem main : H1 → H2 → type_of% @Erdos938.erdos_938 := by
  intro h1 h2
  apply (h1.union h2).subset
  rintro P ⟨hap, k, rfl⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact Or.inl ⟨hap, k, hev, rfl⟩
  · exact Or.inr ⟨hap, k, hodd, rfl⟩

end OMA.R_Erdos938_erdos_938_R2
