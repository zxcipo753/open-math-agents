import OMAStatements.S_arxiv_2601_11813

namespace OMA.R_arxiv_2601_11813_R1

open OMA.S_arxiv_2601_11813

/-- Generic smoothness of quintic threefolds outside a countable union of proper projective closed sets. -/
def H1 : Prop :=
  ∃ exceptional : ℕ → Set QuinticCoefficients,
    (∀ i, ProperProjectiveClosed (exceptional i)) ∧
      ∀ a : QuinticCoefficients, a ≠ 0 → (∀ i, a ∉ exceptional i) →
        SmoothQuintic (quinticForm a)

/-- Finiteness of degree-d rational curves on very general quintic threefolds. -/
def H2 : Prop :=
  ∃ exceptional : ℕ → Set QuinticCoefficients,
    (∀ i, ProperProjectiveClosed (exceptional i)) ∧
      ∀ a : QuinticCoefficients, a ≠ 0 → (∀ i, a ∉ exceptional i) →
        ∀ d : ℕ, 1 ≤ d → (RationalCurves d (quinticForm a)).Finite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_11813.main := by
  intro h1 h2
  rcases h1 with ⟨exc1, he1, hsm⟩
  rcases h2 with ⟨exc2, he2, hfin⟩
  refine ⟨fun i => if i % 2 = 0 then exc1 (i / 2) else exc2 (i / 2), ?_, ?_⟩
  · intro i
    by_cases hi : i % 2 = 0
    · simp only [hi, ↓reduceIte]
      exact he1 (i / 2)
    · simp only [hi, ↓reduceIte]
      exact he2 (i / 2)
  · intro a ha0 ha
    refine ⟨hsm a ha0 fun j => ?_, hfin a ha0 fun j => ?_⟩
    · have h := ha (2 * j)
      simpa [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)] using h
    · have h := ha (2 * j + 1)
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simpa [hmod, hdiv] using h

end OMA.R_arxiv_2601_11813_R1
