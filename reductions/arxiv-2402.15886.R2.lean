import OMAStatements.S_arxiv_2402_15886
import Mathlib

/-!
# Modulus and Shift-Sign Split for Generalized Borwein Positivity (arxiv-2402.15886)

Separates coefficient nonnegativity of the generalized Borwein sums into small moduli
(`2 ≤ K ≤ 4`, containing the exceptional `K = 4, i = 2` boundary), higher moduli `5 ≤ K`
with `N < M`, and higher moduli `5 ≤ K` with `M ≤ N`.
-/

namespace OMA.R_arxiv_2402_15886_R2

open OMA.S_arxiv_2402_15886

/-- Small-modulus regime `2 ≤ K ≤ 4` (including the exceptional `K = 4, i = 2` case). -/
def H1 : Prop :=
  ∀ K i N M alphaK betaK alphaI betaI : ℕ, 2 ≤ K → K ≤ 4 → 0 < i → i < K →
    alphaI * K = alphaK * i → betaI * K = betaK * i →
    K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
    (K = 4 → i = 2 → K < alphaK + betaK ∧ alphaK + betaK < K * (K - 1)) →
    let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M alphaK betaK alphaI betaI).coeff d

/-- Higher-modulus regime `5 ≤ K` with `N < M`. -/
def H2 : Prop :=
  ∀ K i N M alphaK betaK alphaI betaI : ℕ, 5 ≤ K → 0 < i → i < K → N < M →
    alphaI * K = alphaK * i → betaI * K = betaK * i →
    K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
    let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M alphaK betaK alphaI betaI).coeff d

/-- Higher-modulus regime `5 ≤ K` with `M ≤ N`. -/
def H3 : Prop :=
  ∀ K i N M alphaK betaK alphaI betaI : ℕ, 5 ≤ K → 0 < i → i < K → M ≤ N →
    alphaI * K = alphaK * i → betaI * K = betaK * i →
    K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
    let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M alphaK betaK alphaI betaI).coeff d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2402_15886.main := by
  intro h1 h2 h3 K i N M alphaK betaK alphaI betaI hi hiK hα hβ hlo hhi hex gap hgap1 hgap2 d
  by_cases hK4 : K ≤ 4
  · exact h1 K i N M alphaK betaK alphaI betaI (by omega) hK4 hi hiK hα hβ hlo hhi hex hgap1 hgap2 d
  · by_cases hNM : N < M
    · exact h2 K i N M alphaK betaK alphaI betaI (by omega) hi hiK hNM hα hβ hlo hhi hgap1 hgap2 d
    · exact h3 K i N M alphaK betaK alphaI betaI (by omega) hi hiK (by omega) hα hβ hlo hhi hgap1 hgap2 d

end OMA.R_arxiv_2402_15886_R2
