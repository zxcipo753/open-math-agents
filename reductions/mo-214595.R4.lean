import OMAStatements.S_mo_214595

/-!
# Reduce mo-214595 by splitting finiteness of prime-quadruplet exponents 10^(2^r) + {1,3,7,9} by parity of r

Splits finiteness of the set of exponents `r` for which `10^(2^r) + 1, 3, 7, 9` are all prime
into even exponents `r` (`H1`) and odd exponents `r` (`H2`).
-/

namespace OMA.R_mo_214595_R4

/-- Only finitely many even `r` make `10^(2^r) + k` prime for all `k ∈ {1, 3, 7, 9}`. -/
def H1 : Prop :=
  Set.Finite {r : ℕ | Even r ∧ ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime}

/-- Only finitely many odd `r` make `10^(2^r) + k` prime for all `k ∈ {1, 3, 7, 9}`. -/
def H2 : Prop :=
  Set.Finite {r : ℕ | Odd r ∧ ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_mo_214595.main := by
  intro h1 h2
  refine (h1.union h2).subset (fun r hr => ?_)
  rcases Nat.even_or_odd r with hev | hodd
  · exact Or.inl ⟨hev, hr⟩
  · exact Or.inr ⟨hodd, hr⟩

end OMA.R_mo_214595_R4
