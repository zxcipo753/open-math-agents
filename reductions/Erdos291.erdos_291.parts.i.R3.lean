import FormalConjectures.ErdosProblems.«291»
import Mathlib

/-!
# Base-Witness and Unbounded-Step Reduction for Coprime Harmonic Numerators (Erdos291.erdos_291.parts.i)

Reduces the infinitude of `n` satisfying `gcd(a n, L n) = 1` to an initial witness (`H1`)
and an inductive step producing a strictly larger coprime index above any given one (`H2`).
-/

namespace OMA.R_Erdos291_erdos_291_parts_i_R3

/-- Initial index `n₀` with `Nat.gcd (Erdos291.a n₀) (Erdos291.L n₀) = 1`. -/
def H1 : Prop :=
  ∃ n₀ : ℕ, Nat.gcd (Erdos291.a n₀) (Erdos291.L n₀) = 1

/-- Inductive step: above every index with `gcd(a n, L n) = 1`, there is a strictly larger one. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 →
    ∃ n' : ℕ, n < n' ∧ Nat.gcd (Erdos291.a n') (Erdos291.L n') = 1

theorem main : H1 → H2 → type_of% @Erdos291.erdos_291.parts.i := by
  intro h1 h2
  rcases h1 with ⟨n₀, hn0⟩
  choose next hlt hmem using h2
  let seq : ℕ → {n : ℕ // Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1} :=
    Nat.rec ⟨n₀, hn0⟩ (fun _ x => ⟨next x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun k => (seq k).1) :=
    strictMono_nat_of_lt_succ (fun k => hlt (seq k).1 (seq k).2)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun k => (seq k).2)

end OMA.R_Erdos291_erdos_291_parts_i_R3
