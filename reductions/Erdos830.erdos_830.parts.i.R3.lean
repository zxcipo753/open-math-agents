import FormalConjectures.ErdosProblems.«830»
import Mathlib

/-!
# Base-Pair and Unbounded-First-Coordinate Reduction for Amicable Pairs (Erdos830.erdos_830.parts.i)

Reduces the infinitude of amicable pairs `(a, b)` to an initial amicable pair (`H1`) and an
inductive step producing an amicable pair with strictly larger first coordinate (`H2`).
-/

namespace OMA.R_Erdos830_erdos_830_parts_i_R3

/-- Initial amicable pair `(a₀, b₀)`. -/
def H1 : Prop :=
  ∃ p₀ : ℕ × ℕ, IsAmicable p₀.1 p₀.2

/-- Inductive step: above any amicable pair `(a, b)`, there is one with strictly larger first coordinate. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ, IsAmicable p.1 p.2 → ∃ q : ℕ × ℕ, p.1 < q.1 ∧ IsAmicable q.1 q.2

theorem main : H1 → H2 → type_of% @Erdos830.erdos_830.parts.i := by
  intro h1 h2
  rcases h1 with ⟨p₀, hp0⟩
  choose next hlt hmem using h2
  let seq : ℕ → {p : ℕ × ℕ // IsAmicable p.1 p.2} :=
    Nat.rec ⟨p₀, hp0⟩ (fun _ x => ⟨next x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun k => (seq k).1.1) :=
    strictMono_nat_of_lt_succ (fun k => hlt (seq k).1 (seq k).2)
  have hinj : Function.Injective (fun k => (seq k).1) := by
    intro i j hij
    exact hmono.injective (congrArg Prod.fst hij)
  exact Set.infinite_of_injective_forall_mem hinj (fun k => (seq k).2)

end OMA.R_Erdos830_erdos_830_parts_i_R3
