import FormalConjectures.ErdosProblems.«385»

/-!
# Reduction for Erdős Problem 385, Part (i)

We unconditionally discharge EVERY `n ≥ 5` for which `n - 1` is not prime (including all
odd `n ≥ 5`, since `n - 1 ≥ 4` is even composite): setting `m = n - 1`, `m` is composite
with `m.minFac ≥ 2`, giving `m + m.minFac ≥ n + 1 > n` and hence `n < F n`.
This reduces `Erdos385.erdos_385.parts.i` strictly to `n = p + 1` for odd primes `p`,
split modulo `4` into:
* `H1`: `p % 4 = 1`,
* `H2`: `p % 4 = 3`.
-/

namespace OMA.R_Erdos385_erdos_385_parts_i_R2

open Filter

private lemma lt_F_of_not_prime_pred {n : ℕ} (hn : 5 ≤ n) (hnp : ¬ (n - 1).Prime) :
    n < Erdos385.F n := by
  let m := n - 1
  have hm_ge2 : 2 ≤ m := by omega
  have hm_comp : m.Composite := ⟨hm_ge2, hnp⟩
  have hmin_ge2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hmem : m + m.minFac ∈ {k + k.minFac | (k < n) (_ : k.Composite)} :=
    ⟨m, by omega, hm_comp, rfl⟩
  have hbdd : BddAbove {k + k.minFac | (k < n) (_ : k.Composite)} := by
    refine ⟨2 * n, ?_⟩
    rintro _ ⟨k, hk, hkc, rfl⟩
    have hmf : k.minFac ≤ k := Nat.minFac_le (by have := hkc.1; omega)
    omega
  have hle : m + m.minFac ≤ Erdos385.F n := le_csSup hbdd hmem
  omega

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 5 ≤ n → (n - 1).Prime → (n - 1) % 4 = 1 → n < Erdos385.F n

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, 5 ≤ n → (n - 1).Prime → (n - 1) % 4 = 3 → n < Erdos385.F n

theorem main : H1 → H2 → type_of% @Erdos385.erdos_385.parts.i := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 5] with n hn1 hn2 hn5
  by_cases hp : (n - 1).Prime
  · have hodd : (n - 1) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | h1
      · omega
      · exact h1
    have hmod4 : (n - 1) % 4 = 1 ∨ (n - 1) % 4 = 3 := by omega
    rcases hmod4 with h1m | h3m
    · exact hn1 hn5 hp h1m
    · exact hn2 hn5 hp h3m
  · exact lt_F_of_not_prime_pred hn5 hp

end OMA.R_Erdos385_erdos_385_parts_i_R2
