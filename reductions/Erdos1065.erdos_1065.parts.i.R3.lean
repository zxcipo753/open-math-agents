import FormalConjectures.ErdosProblems.«1065»
import Mathlib

/-!
# Base-Witness and Inductive-Step Reduction for `2^k * q + 1` Primes (Erdos1065.erdos_1065.parts.i)

Reduces the infinitude of primes of the form `2^k * q + 1` (`q` prime) to an initial witness
(`H1`) and an unbounded step producing a strictly larger such prime above any given one (`H2`).
-/

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R3

/-- Initial prime witness of the form `2^k * q + 1` with `q` prime. -/
def H1 : Prop :=
  ∃ p₀ q₀ k₀ : ℕ, p₀.Prime ∧ q₀.Prime ∧ p₀ = 2 ^ k₀ * q₀ + 1

/-- Inductive step: above every prime `p = 2^k * q + 1`, there is a strictly larger one. -/
def H2 : Prop :=
  ∀ p : ℕ, (∃ q k : ℕ, p.Prime ∧ q.Prime ∧ p = 2 ^ k * q + 1) →
    ∃ p' : ℕ, p < p' ∧ ∃ q' k' : ℕ, p'.Prime ∧ q'.Prime ∧ p' = 2 ^ k' * q' + 1

theorem main : H1 → H2 → type_of% @Erdos1065.erdos_1065.parts.i := by
  intro h1 h2
  rcases h1 with ⟨p₀, q₀, k₀, hp0, hq0, heq0⟩
  choose next hlt hmem using h2
  let seq : ℕ → {p : ℕ // ∃ q k : ℕ, p.Prime ∧ q.Prime ∧ p = 2 ^ k * q + 1} :=
    Nat.rec ⟨p₀, q₀, k₀, hp0, hq0, heq0⟩ (fun _ x => ⟨next x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun n => (seq n).1) :=
    strictMono_nat_of_lt_succ (fun n => hlt (seq n).1 (seq n).2)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun n => (seq n).2)

end OMA.R_Erdos1065_erdos_1065_parts_i_R3
