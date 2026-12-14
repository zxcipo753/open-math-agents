import OMAReductions.R_arxiv_2111_10976_R1
import Mathlib

/-!
# Slicing a system down to its critical dimension

A slice through the origin spends one variable. When the degree budget
is tight, deleting a linear equation pays for this variable exactly.
With slack we can slice by an arbitrary hyperplane, using the zero form.
-/

namespace OMA.R_arxiv_2111_10976_R1_H1_R1

open OMA.S_arxiv_2111_10976 MvPolynomial

/-- The critical case with at least two nonlinear forms. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], QuasiAlgebraicallyClosed F → ¬ IsAlgClosed F →
    ∀ (m k : ℕ), 2 ≤ k →
    ∀ (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ),
      (∀ i, 2 ≤ e i) → (∀ i, (f i).IsHomogeneous (e i)) →
      (∑ i, e i) + 1 = m →
      ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i, eval x (f i) = 0

/-- Linear algebra and substitution over an arbitrary field. Allow a zero
linear equation and retain the assigned degree even if a restriction vanishes. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (m : ℕ) (L : MvPolynomial (Fin (m + 1)) F),
    L.IsHomogeneous 1 →
    ∃ A : (Fin m → F) →ₗ[F] (Fin (m + 1) → F), Function.Injective A ∧
      (∀ x, eval (A x) L = 0) ∧
      ∀ (P : MvPolynomial (Fin (m + 1)) F) (d : ℕ), P.IsHomogeneous d →
        ∃ Q : MvPolynomial (Fin m) F, Q.IsHomogeneous d ∧ ∀ x, eval x Q = eval (A x) P

theorem main : H1 → H2 → OMA.R_arxiv_2111_10976_R1.H1 := by
  intro tight slice F inst hF hn m
  induction m with
  | zero =>
    intro k f e he hf h
    exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro k f e he hf h
    by_cases slack : (∑ i, e i) < m
    · obtain ⟨A, inj, _, pull⟩ := slice F m 0 (isHomogeneous_zero _ _ _)
      choose g hg hv using fun i => pull (f i) (e i) (hf i)
      obtain ⟨x, hx, root⟩ := ih k g e he hg slack
      refine ⟨A x, fun hz => hx (inj (hz.trans (map_zero A).symm)), fun i => ?_⟩
      exact (hv i x).symm.trans (root i)
    have crit : (∑ i, e i) = m := by omega
    cases k with
    | zero => exact ⟨fun _ => 1, fun hz => one_ne_zero (congrFun hz 0), fun i => Fin.elim0 i⟩
    | succ k =>
      by_cases lin : ∃ i, e i = 1
      · obtain ⟨i, hi⟩ := lin
        obtain ⟨A, inj, kill, pull⟩ := slice F m (f i) (by simpa only [hi] using hf i)
        choose g hg hv using fun j => pull (f (i.succAbove j)) _ (hf _)
        rw [Fin.sum_univ_succAbove e i, hi] at crit
        obtain ⟨x, hx, root⟩ := ih k g (fun j => e (i.succAbove j))
          (fun j => he _) hg (by omega)
        refine ⟨A x, fun hz => hx (inj (hz.trans (map_zero A).symm)), ?_⟩
        rw [Fin.forall_iff_succAbove i]
        exact ⟨kill x, fun j => (hv j x).symm.trans (root j)⟩
      cases k with
      | zero =>
        have hlt : e 0 < m + 1 := by simpa using h
        obtain ⟨x, hx, root⟩ := hF _ _ (he 0) hlt (f 0) (hf 0)
        refine ⟨x, hx, fun i => ?_⟩
        have hi : i = 0 := by omega
        rw [hi]
        exact root
      | succ k =>
        apply tight F hF hn _ _ (by omega) f e _ hf (by omega)
        intro i
        have := he i
        have : e i ≠ 1 := fun h1 => lin ⟨i, h1⟩
        omega

end OMA.R_arxiv_2111_10976_R1_H1_R1
