import FormalConjectures.Millennium.PvsNP

/-!
# P = NP collapses the whole polynomial hierarchy into P

This reduction proves the Meyer–Stockmeyer collapse at every level: if `P = NP`, then every
language of the polynomial hierarchy is in `P`. Contrapositively, a single language at any
finite level of the hierarchy outside `P` gives the target. `H2` is that separation.

The hierarchy is defined by quantifier alternation over polynomially bounded witnesses, with
the pair `(x, w)` written as `delimit x ++ w`:
* `Σ₀ᴾ = P`;
* `L ∈ Σₖ₊₁ᴾ` iff there are a polynomial `p` and a language `M ∈ Πₖᴾ` (that is, `Mᶜ ∈ Σₖᴾ`)
  such that `L x` holds iff some `w` with `|w| ≤ p |x|` has `M (delimit x ++ w)`.

So `Σ₁ᴾ = NP`, `Σ₂ᴾ` is the class of `∃∀` languages, and so on.

The proof of `main` is an induction on the level `k`, showing `Σₖᴾ ⊆ P` under `P = NP`.
For `L ∈ Σₖ₊₁ᴾ` given by `p` and `M`, the induction hypothesis puts `D = Mᶜ` in `P`.
Then `L ∈ NP`: the verifier checks the witness bound and runs `!D` on `delimit x ++ w`
(`H1`). Under `P = NP`, `L ∈ P`.

`H1` is a closure property of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. `H2` is equivalent to the target, because `NP ⊆ Σ₁ᴾ` once `H1`
holds. It is implied by the `Σ₂ᴾ ⊄ P` hypothesis of the `R9` reduction.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R10

open ComplexityTheory BitstringEncoding

/-- A witness-bound check followed by a negated polynomial-time decider on the delimited pair
`delimit x ++ w` is a polynomial-time verifier. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))

/-- Some language at a finite level `Σₖᴾ` of the polynomial hierarchy is not in `P`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (L : DecisionProblem),
    L ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem) ∧
    L ∉ P

/-- If `P = NP`, a bounded existential projection of a language whose complement is in `P`
is in `P`. -/
theorem exists_mem_P (pair : H1) (eq : P = NP) (L M : DecisionProblem) (p : Polynomial ℕ)
    (hM : Mᶜ ∈ P)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      M (delimit x ++ w) = true) : L ∈ P := by
  have hLNP : L ∈ NP := by
    refine ⟨p, _, pair p (Mᶜ) hM, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, hw, ?_⟩
      simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_not, hw, hv, decide_true,
        Bool.and_self]
    · rintro ⟨w, hw, hv⟩
      simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_not, Bool.and_eq_true,
        decide_eq_true_eq] at hv
      exact ⟨w, hw, hv.2⟩
  rw [eq]
  exact hLNP

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro pair ⟨k, L, hk, hnot⟩ eq
  apply hnot
  clear hnot
  induction k generalizing L with
  | zero => exact hk
  | succ k ih =>
    obtain ⟨p, M, hM, hL⟩ := hk
    exact exists_mem_P pair eq L M p (ih (Mᶜ) hM) hL

end OMA.R_ComplexityTheory_P_ne_NP_R10
