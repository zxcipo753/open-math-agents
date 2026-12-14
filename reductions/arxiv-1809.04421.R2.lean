import OMAStatements.S_arxiv_1809_04421
import Mathlib

/-!
# Base-Witness and Unbounded-Step Reduction for Infertility Numbers (arxiv-1809.04421)

Reduces the infinitude of non-fertility numbers to two independent components:
existence of an initial non-fertility number and an inductive step producing a strictly
larger non-fertility number above any given one.
-/

namespace OMA.R_arxiv_1809_04421_R2

open OMA.S_arxiv_1809_04421

/-- Existence of at least one natural number that is not a fertility number. -/
def H1 : Prop :=
  ∃ f₀ : ℕ, ¬ IsFertilityNumber f₀

/-- Every non-fertility number is strictly exceeded by another non-fertility number. -/
def H2 : Prop :=
  ∀ f : ℕ, ¬ IsFertilityNumber f → ∃ g : ℕ, f < g ∧ ¬ IsFertilityNumber g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_04421.main := by
  intro h1 h2
  rcases h1 with ⟨f₀, hf0⟩
  choose next hlt hmem using h2
  let seq : ℕ → {f : ℕ // ¬ IsFertilityNumber f} :=
    Nat.rec ⟨f₀, hf0⟩ (fun _ x => ⟨next x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun k => (seq k).1) :=
    strictMono_nat_of_lt_succ (fun k => hlt (seq k).1 (seq k).2)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun k => (seq k).2)

end OMA.R_arxiv_1809_04421_R2
