import FormalConjectures.Wikipedia.Emirp
import Mathlib

/-!
# Base-Witness and Unbounded-Step Reduction for Infinitude of Emirps (Emirp.infinitude_question)

Reduces the infinitude of emirps to an initial emirp (`H1`) and an inductive step producing
a strictly larger emirp above any given one (`H2`).
-/

namespace OMA.R_Emirp_infinitude_question_R2

/-- Initial emirp witness. -/
def H1 : Prop :=
  ∃ p₀ : ℕ, Emirp.IsEmirp p₀

/-- Inductive step: above every emirp `p`, there is a strictly larger emirp `p'`. -/
def H2 : Prop :=
  ∀ p : ℕ, Emirp.IsEmirp p → ∃ p' : ℕ, p < p' ∧ Emirp.IsEmirp p'

theorem main : H1 → H2 → type_of% @Emirp.infinitude_question := by
  intro h1 h2
  rcases h1 with ⟨p₀, hp0⟩
  choose next hlt hmem using h2
  let seq : ℕ → {p : ℕ // Emirp.IsEmirp p} :=
    Nat.rec ⟨p₀, hp0⟩ (fun _ x => ⟨next x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun k => (seq k).1) :=
    strictMono_nat_of_lt_succ (fun k => hlt (seq k).1 (seq k).2)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun k => (seq k).2)

end OMA.R_Emirp_infinitude_question_R2
