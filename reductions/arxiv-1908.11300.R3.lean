import OMAStatements.S_arxiv_1908_11300
import Mathlib

/-!
# Necessity and Sufficiency Split of GDL Characterization (arxiv-1908.11300)

Splits the exact characterization of `HasGDL ks` for lists with all entries `≥ 2` into
its forward necessity direction (`→`) and reverse sufficiency direction (`←`).
-/

namespace OMA.R_arxiv_1908_11300_R3

open OMA.S_arxiv_1908_11300

/-- Necessity (`→`): `HasGDL ks` excludes `{3}` and `{2, 3}`. -/
def H1 : Prop :=
  ∀ ks : List ℕ, (∀ k ∈ ks, 2 ≤ k) →
    HasGDL ks → ¬ ((ks : Multiset ℕ) = {3} ∨ (ks : Multiset ℕ) = {2, 3})

/-- Sufficiency (`←`): every list excluding `{3}` and `{2, 3}` satisfies `HasGDL ks`. -/
def H2 : Prop :=
  ∀ ks : List ℕ, (∀ k ∈ ks, 2 ≤ k) →
    ¬ ((ks : Multiset ℕ) = {3} ∨ (ks : Multiset ℕ) = {2, 3}) → HasGDL ks

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_11300.main := by
  intro h1 h2 ks hks
  exact ⟨h1 ks hks, h2 ks hks⟩

end OMA.R_arxiv_1908_11300_R3
