import OMAStatements.S_mo_212985

/-!
# Reduce mo-212985 by splitting the triple intersection {28} into membership and uniqueness

Decomposes `integerSums ∩ nonprimeSums ∩ primeSums = {28}` into verifying that `28` lies in
all three sum sets (`H1`) and proving that no other integer lies in their intersection (`H2`).
-/

namespace OMA.R_mo_212985_R2

open OMA.S_mo_212985

/-- Membership: `28` belongs to `integerSums`, `nonprimeSums`, and `primeSums`. -/
def H1 : Prop :=
  (28 : ℤ) ∈ integerSums ∧ (28 : ℤ) ∈ nonprimeSums ∧ (28 : ℤ) ∈ primeSums

/-- Uniqueness: every element of `integerSums ∩ nonprimeSums ∩ primeSums` equals `28`. -/
def H2 : Prop :=
  ∀ s : ℤ, s ∈ integerSums → s ∈ nonprimeSums → s ∈ primeSums → s = 28

theorem main : H1 → H2 → type_of% @OMA.S_mo_212985.main := by
  intro h1 h2
  ext s
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hi, hn⟩, hp⟩
    exact h2 s hi hn hp
  · rintro rfl
    exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩

end OMA.R_mo_212985_R2
