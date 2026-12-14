import OMAStatements.S_arxiv_2408_13477
import Mathlib

namespace OMA.R_arxiv_2408_13477_R1

open Filter NumberField OMA.S_arxiv_2408_13477
open scoped Topology

/-- Low-degree case (`f.natDegree ≤ 2`, covering quadratic polynomials): the stable primes of
a postcritically infinite polynomial over a number field `K` have natural density zero. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Polynomial K),
    f.natDegree ≤ 2 → HasWanderingCriticalPoint f →
    ∃ (c : 𝓞 K) (g : Polynomial (𝓞 K)), c ≠ 0 ∧
      g.map (algebraMap (𝓞 K) K) = Polynomial.C (algebraMap (𝓞 K) K c) * f ∧
      Tendsto (fun X : ℕ =>
        (Nat.card {P : primeIdealsBelow K X // IsStableAt f c g P.val} : ℝ) /
        (Nat.card (primeIdealsBelow K X) : ℝ)) atTop (𝓝 0)

/-- Higher-degree case (`3 ≤ f.natDegree`): the stable primes of a postcritically infinite
polynomial of degree at least `3` over a number field `K` have natural density zero. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Polynomial K),
    3 ≤ f.natDegree → HasWanderingCriticalPoint f →
    ∃ (c : 𝓞 K) (g : Polynomial (𝓞 K)), c ≠ 0 ∧
      g.map (algebraMap (𝓞 K) K) = Polynomial.C (algebraMap (𝓞 K) K c) * f ∧
      Tendsto (fun X : ℕ =>
        (Nat.card {P : primeIdealsBelow K X // IsStableAt f c g P.val} : ℝ) /
        (Nat.card (primeIdealsBelow K X) : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_13477.main := by
  intro h1 h2 K _ _ f hwand
  by_cases hdeg : f.natDegree ≤ 2
  · exact h1 K f hdeg hwand
  · exact h2 K f (by omega) hwand

end OMA.R_arxiv_2408_13477_R1
