import FormalConjectures.ErdosProblems.«388»

/-!
# Equal-Length (`k₁ = k₂`) vs. Distinct-Length (`k₁ ≠ k₂`) Split for Erdős Problem 388 (`R3`)

Splits the finiteness of disjoint equal-product consecutive-integer blocks (`Erdos388.erdos_388`)
into:
- `H1`: equal block lengths (`k₁ = k₂`),
- `H2`: distinct block lengths (`k₁ ≠ k₂`).

Recombines both sets via `Set.Finite.union`.
-/

namespace OMA.R_Erdos388_erdos_388_R3

/-- Equal-length consecutive-product solutions (`k₁ = k₂`) in Erdős Problem 388. -/
def H1 : Prop :=
  {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ k₁ = k₂ ∧ m₁ + k₁ ≤ m₂ ∧
    ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite

/-- Distinct-length consecutive-product solutions (`k₁ ≠ k₂`) in Erdős Problem 388. -/
def H2 : Prop :=
  {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ k₁ ≠ k₂ ∧ m₁ + k₁ ≤ m₂ ∧
    ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite

theorem main : H1 → H2 → type_of% @Erdos388.erdos_388 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro ⟨m₁, k₁, m₂, k₂⟩ ⟨hk1, hk2, hle, hprod⟩
  by_cases heq : k₁ = k₂
  · exact Or.inl ⟨hk1, hk2, heq, hle, hprod⟩
  · exact Or.inr ⟨hk1, hk2, heq, hle, hprod⟩

end OMA.R_Erdos388_erdos_388_R3
