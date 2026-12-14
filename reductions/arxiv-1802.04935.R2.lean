import OMAStatements.S_arxiv_1802_04935

/-!
Reduction R2 for `arxiv-1802.04935`.

Splits existence of `n` distinct closed characteristics on strictly convex smooth bodies in `ℝ^{2n}`:
* `H1`: planar base case (`n = 1`);
* `H2`: higher symplectic dimensions (`n ≥ 2`).
-/

namespace OMA.R_arxiv_1802_04935_R2

open OMA.S_arxiv_1802_04935

/-- Existence of a closed characteristic in the planar case (`n = 1`). -/
def H1 : Prop :=
  ∀ (K : Set (V 1)), IsCompact K → StrictConvex ℝ K →
    (0 : V 1) ∈ interior K →
    ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ →
    ∃ C : Fin 1 → Set (V 1), Function.Injective C ∧ ∀ i, IsClosedChar K (C i)

/-- Existence of `n` distinct closed characteristics for `n ≥ 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (K : Set (V n)), IsCompact K → StrictConvex ℝ K →
    (0 : V n) ∈ interior K →
    ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ →
    ∃ C : Fin n → Set (V n), Function.Injective C ∧ ∀ i, IsClosedChar K (C i)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_04935.main := by
  intro h1 h2 n hn K hcomp hsc h0 hcd
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 K hcomp hsc h0 hcd
  · exact h2 n (by omega) K hcomp hsc h0 hcd

end OMA.R_arxiv_1802_04935_R2
