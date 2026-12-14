import OMAStatements.S_mo_226001

/-!
# Reduce mo-226001 by splitting finite Collatz-class coverage into even and odd positive integers

Splits the existence of a finite set of positive representatives for Collatz orbit equivalence
into a finite representative set covering all even positive integers (`H1`) and one covering
all odd positive integers (`H2`), taking their union.
-/

namespace OMA.R_mo_226001_R2

open OMA.S_mo_226001

/-- Finitely many positive integers represent all Collatz equivalence classes of even positive integers. -/
def H1 : Prop :=
  ∃ F : Finset ℕ, (∀ m ∈ F, 0 < m) ∧ ∀ n : ℕ, 0 < n → Even n → ∃ m ∈ F, Equiv' m n

/-- Finitely many positive integers represent all Collatz equivalence classes of odd positive integers. -/
def H2 : Prop :=
  ∃ F : Finset ℕ, (∀ m ∈ F, 0 < m) ∧ ∀ n : ℕ, 0 < n → Odd n → ∃ m ∈ F, Equiv' m n

theorem main : H1 → H2 → type_of% @OMA.S_mo_226001.main := by
  intro h1 h2
  classical
  rcases h1 with ⟨F₁, hpos₁, hcov₁⟩
  rcases h2 with ⟨F₂, hpos₂, hcov₂⟩
  refine ⟨F₁ ∪ F₂, fun m hm => ?_, fun n hn => ?_⟩
  · rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · exact hpos₁ m hm₁
    · exact hpos₂ m hm₂
  · rcases Nat.even_or_odd n with hev | hodd
    · rcases hcov₁ n hn hev with ⟨m, hm, heq⟩
      exact ⟨m, Finset.mem_union_left F₂ hm, heq⟩
    · rcases hcov₂ n hn hodd with ⟨m, hm, heq⟩
      exact ⟨m, Finset.mem_union_right F₁ hm, heq⟩

end OMA.R_mo_226001_R2
