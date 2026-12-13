import FormalConjectures.Wikipedia.Grimm

/-!
# Unconditional `k = 1` Discharge and Parity Split (`2 ≤ k`) for Weak Grimm's Conjecture (`Grimm.grimm_conjecture_weak.R2`)

Unconditionally proves the `k = 1` case using `n.minFac` (since every composite `n` satisfies
`1 < n`, its least prime factor `n.minFac` is prime and divides `n + 0`), and splits `2 ≤ k`
into even run lengths (`H1`) and odd run lengths (`3 ≤ k`, `H2`).
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R2

/-- Weak Grimm's conjecture for even composite run lengths (`2 ≤ k`, `Even k`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → Even k →
    (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ∃ j : Fin k, ps i ∣ (n + j)

/-- Weak Grimm's conjecture for odd composite run lengths (`3 ≤ k`, `Odd k`). -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 3 ≤ k → Odd k →
    (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ∃ j : Fin k, ps i ∣ (n + j)

theorem main : H1 → H2 → type_of% @Grimm.grimm_conjecture_weak := by
  intro h1 h2 n k hn hk hcomp
  by_cases hk1 : k = 1
  · subst hk1
    have hc0 : (n + (0 : Fin 1)).Composite := hcomp ⟨0, by decide⟩
    rcases hc0 with ⟨hgt1, _⟩
    have hn_ne1 : n ≠ 1 := by omega
    refine ⟨⟨fun _ => n.minFac, fun a b _ => Subsingleton.elim a b⟩, fun i => ?_⟩
    refine ⟨Nat.minFac_prime hn_ne1, ⟨0, by decide⟩, ?_⟩
    change n.minFac ∣ n + (0 : Fin 1).val
    simpa only [Fin.val_zero, add_zero] using Nat.minFac_dvd n
  · rcases Nat.even_or_odd k with hev | hodd
    · exact h1 n k hn (by omega) hev hcomp
    · obtain ⟨m, hm⟩ := hodd
      exact h2 n k hn (by omega) ⟨m, hm⟩ hcomp

end OMA.R_Grimm_grimm_conjecture_weak_R2
