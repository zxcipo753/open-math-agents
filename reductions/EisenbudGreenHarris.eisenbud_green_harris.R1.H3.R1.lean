import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1

/-
# Equal-Degree vs. Unequal-Degree Split for Positive-Characteristic Slow-Growing EGH

Splits `EisenbudGreenHarris.eisenbud_green_harris.R1.H3` (prime characteristic, slow-growing
regular sequences of degrees `≥ 2`, `3 ≤ c ≤ n`) into:
1. `H1`: Equal-degree regular sequences (`∀ i j : Fin c, d i = d j`).
2. `H2`: Regular sequences with at least two distinct degrees (`∃ i j : Fin c, d i ≠ d j`).
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H3_R1

open MvPolynomial

def H1 : Prop :=
  ∀ (n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        (∀ i j : Fin c, d i = d j) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

def H2 : Prop :=
  ∀ (n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        (∃ i j : Fin c, d i ≠ d j) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1.H3 := by
  intro h1 h2 n p _ K _ _ c hc hc3 d hd hd2 hslow I hI f hfd hfI hf
  by_cases heq : ∀ i j : Fin c, d i = d j
  · exact h1 n p K hc hc3 d hd hd2 hslow heq I hI f hfd hfI hf
  · push Not at heq
    exact h2 n p K hc hc3 d hd hd2 hslow heq I hI f hfd hfI hf

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H3_R1
