import FormalConjectures.ErdosProblems.«276»

/-!
# Reduction for Erdős Problem 276

We unconditionally prove that any common divisor `d` of `a 0` and `a 1` divides every term
of a Lucas sequence `a`, so `Nat.Coprime (a 0) (a 1)` is a necessary condition for avoiding
a global common factor. We decompose the problem into two stages:
* `H1`: existence of a coprime-seed all-composite Lucas sequence (Graham's covering-system theorem),
* `H2`: upgrading to a coprime-seed all-composite Lucas sequence with no common factor across all terms.
-/

namespace OMA.R_Erdos276_erdos_276_R2

private lemma dvd_all_of_dvd_init {a : ℕ → ℕ} (hluc : Erdos276.IsLucasSequence a)
    {d : ℕ} (h0 : d ∣ a 0) (h1 : d ∣ a 1) : ∀ k : ℕ, d ∣ a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · rw [hluc m]
      exact dvd_add (ih (m + 1) (by omega)) (ih m (by omega))

def H1 : Prop :=
  ∃ a : ℕ → ℕ, Erdos276.IsLucasSequence a ∧ Nat.Coprime (a 0) (a 1) ∧
    ∀ k : ℕ, (a k).Composite

def H2 : Prop :=
  (∃ a : ℕ → ℕ, Erdos276.IsLucasSequence a ∧ Nat.Coprime (a 0) (a 1) ∧
    ∀ k : ℕ, (a k).Composite) →
  ∃ a : ℕ → ℕ, Erdos276.IsLucasSequence a ∧ Nat.Coprime (a 0) (a 1) ∧
    (∀ k : ℕ, (a k).Composite) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)

theorem main : H1 → H2 → type_of% @Erdos276.erdos_276 := by
  intro h1 h2
  obtain ⟨a, hluc, hcop, hcomp, hgcd⟩ := h2 h1
  have _ : ∀ d, d ∣ a 0 → d ∣ a 1 → ∀ k, d ∣ a k := fun d h0 h1 => dvd_all_of_dvd_init hluc h0 h1
  exact ⟨a, hluc, hcomp, hgcd⟩

end OMA.R_Erdos276_erdos_276_R2
