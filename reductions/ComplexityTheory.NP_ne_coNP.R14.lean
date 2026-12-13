import FormalConjectures.Millennium.PvsNP

/-!
# Pudlák's `DisjNP`, `DisjCoNP` and `NP ∩ coNP` conjectures (disjunction) imply `NP ≠ coNP`

Pudlák's program of incompleteness in the finite domain contains several conjectures saying that
a class has no complete problem under polynomial-time many-one reductions. Three of them are
refuted by `NP = coNP`. This reduction takes their *disjunction* as the open core, so proving any
single one of them suffices:

* `DisjNP` (Razborov): no disjoint pair of `NP` languages is complete for disjoint `NP` pairs
  under polynomial-time reductions of pairs. (This disjunct alone is the core of `R6`, so the
  core here is weaker than the one of `R6`.)
* `DisjCoNP`: the same statement for disjoint pairs of `coNP` languages.
* `NP ∩ coNP` has no complete language under polynomial-time many-one reductions.

The second hypothesis `H2` (Cook–Levin type, true) is the existence of an `NP`-complete language
`K` under polynomial-time many-one reductions. It is verbatim `R6.H2`.

The proof of `main`, assuming `NP = coNP`:
* `K` lies in `NP` and in `coNP`, and so does its complement `Kᶜ`. So `(K, Kᶜ)` is a disjoint pair
  of `NP` languages and also a disjoint pair of `coNP` languages.
* Let `(A, B)` be a disjoint pair with `A ∈ NP` (for a `coNP` pair this uses `coNP = NP`), and let
  `f` reduce `A` to `K`. If `A x` holds then `K (f x)` holds. If `B x` holds then `A x` fails by
  disjointness, so `K (f x)` fails and `Kᶜ (f x)` holds. So `(K, Kᶜ)` is complete both for
  disjoint `NP` pairs and for disjoint `coNP` pairs.
* Every language in `NP ∩ coNP` is in `NP` and reduces to `K`, and `K ∈ NP ∩ coNP`. So `K` is
  complete for `NP ∩ coNP`.

Each disjunct of `H1` therefore fails, which is a contradiction.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R14

open ComplexityTheory

/-- The disjunction of Pudlák's conjectures `DisjNP`, `DisjCoNP` (no complete disjoint pair
under polynomial-time reductions of pairs) and `NP ∩ coNP` (no complete language under
polynomial-time many-one reductions). -/
def H1 : Prop :=
  let pairs := fun K : DecisionProblem → Prop =>
    ¬ ∃ A B : DecisionProblem, K A ∧ K B ∧ (∀ x, A x = false ∨ B x = false) ∧
      ∀ C D : DecisionProblem, K C → K D → (∀ x, C x = false ∨ D x = false) →
        ∃ f : List Bool → List Bool, IsPolyTime f ∧
          ∀ x, (C x = true → A (f x) = true) ∧ (D x = true → B (f x) = true)
  pairs (· ∈ NP) ∨ pairs (· ∈ coNP) ∨
  ¬ ∃ A : DecisionProblem, A ∈ NP ∧ A ∈ coNP ∧ ∀ C : DecisionProblem, C ∈ NP → C ∈ coNP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, C x = A (f x)

/-- Some language in `NP` is NP-complete under polynomial-time many-one reductions. -/
def H2 : Prop :=
  ∃ K : DecisionProblem, K ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = K (f x)

/-- The complement of a decision problem is pointwise Boolean negation. -/
lemma compl_apply (K : DecisionProblem) (x : List Bool) : Kᶜ x = !K x := rfl

/-- A reduction of `C` to `K` reduces every disjoint pair `(C, D)` to `(K, Kᶜ)`. -/
lemma pair_reduce (K C D : DecisionProblem) (f : List Bool → List Bool)
    (hf : ∀ x, C x = K (f x)) (hCD : ∀ x, C x = false ∨ D x = false) (x : List Bool) :
    (C x = true → K (f x) = true) ∧ (D x = true → Kᶜ (f x) = true) := by
  refine ⟨fun h => (hf x).symm.trans h, fun h => ?_⟩
  have hC : C x = false := by
    rcases hCD x with h' | h'
    · exact h'
    · rw [h'] at h
      exact absurd h Bool.false_ne_true
  rw [compl_apply, ← hf x, hC]
  rfl

/-- `K` and `Kᶜ` are disjoint. -/
lemma disjoint_compl (K : DecisionProblem) (x : List Bool) : K x = false ∨ Kᶜ x = false := by
  rw [compl_apply]
  cases K x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro h1 ⟨K, hK, hcomplete⟩ heq
  have toNP : ∀ L : DecisionProblem, L ∈ coNP → L ∈ NP := fun L hL => heq ▸ hL
  have hKco : K ∈ coNP := heq ▸ hK
  have hKc : Kᶜ ∈ NP := hKco
  have hKcco : Kᶜ ∈ coNP := by
    show Kᶜᶜ ∈ NP
    rw [compl_compl]
    exact hK
  dsimp only [H1] at h1
  rcases h1 with h | h | h
  · -- `DisjNP`
    refine h ⟨K, Kᶜ, hK, hKc, disjoint_compl K, fun C D hC _ hCD => ?_⟩
    obtain ⟨f, hf, hred⟩ := hcomplete C hC
    exact ⟨f, hf, pair_reduce K C D f hred hCD⟩
  · -- `DisjCoNP`
    refine h ⟨K, Kᶜ, hKco, hKcco, disjoint_compl K, fun C D hC _ hCD => ?_⟩
    obtain ⟨f, hf, hred⟩ := hcomplete C (toNP C hC)
    exact ⟨f, hf, pair_reduce K C D f hred hCD⟩
  · -- `NP ∩ coNP`
    exact h ⟨K, hK, hKco, fun C hC _ => hcomplete C hC⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R14
