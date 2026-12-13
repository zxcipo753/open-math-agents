import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1

/-!
# Prime-Exponent Filtering and One-Sided Asymptotic Split for Lenstra–Pomerance–Wagstaff (`R1.H2`)

Unconditionally proves that every Mersenne prime exponent `p` (`(mersenne p).Prime`) is itself
prime, restricting the discrete counting function to prime exponents `p ≤ N` with `(mersenne p).Prime`,
and decomposes the target limit `E(N) / log₂ N → e^γ` into its two complementary one-sided
asymptotic bounds:
- `H1` (existence / `liminf` lower bound): `∀ ε > 0, ∀ᶠ N, e^γ - ε ≤ E_prime(N) / log₂ N`;
- `H2` (sieve / `limsup` upper bound): `∀ ε > 0, ∀ᶠ N, E_prime(N) / log₂ N ≤ e^γ + ε`.
-/

open Filter Topology

namespace OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R2

private lemma prime_of_mersenne_prime {p : ℕ} (hp : (mersenne p).Prime) : p.Prime := by
  have hp2 : 2 ≤ p := by
    by_contra hlt
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  by_contra hnp
  obtain ⟨a, ha_dvd, ha1, hap⟩ := Nat.exists_dvd_of_not_prime2 hp2 hnp
  obtain ⟨b, rfl⟩ := ha_dvd
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by
    by_contra hblt
    interval_cases b
    · simp at hap
    · simp at hap
  have hdvd : 2 ^ a - 1 ∣ mersenne (a * b) := by
    have h := Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 b
    simpa [mersenne, pow_mul, one_pow] using h
  have hpow_a : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
  have hpow_lt : 2 ^ a < 2 ^ (a * b) := by
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · omega
  · unfold mersenne at heq
    omega

private lemma filter_mersenne_eq_prime_filter (N : ℕ) :
    (Finset.range (N + 1)).filter (fun p => (mersenne p).Prime) =
      (Finset.range (N + 1)).filter (fun p => p.Prime ∧ (mersenne p).Prime) := by
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hr, hm⟩ => ⟨hr, prime_of_mersenne_prime hm, hm⟩, fun ⟨hr, _, hm⟩ => ⟨hr, hm⟩⟩

/-- Asymptotic lower bound (`liminf ≥ e^γ`) for prime Mersenne exponents up to `N`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    Real.exp Real.eulerMascheroniConstant - ε ≤
      (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (N : ℝ)

/-- Asymptotic upper bound (`limsup ≤ e^γ`) for prime Mersenne exponents up to `N`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ (mersenne p).Prime)).card : ℝ) /
      Real.logb 2 (N : ℝ) ≤
    Real.exp Real.eulerMascheroniConstant + ε

theorem main : H1 → H2 → OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1.H2 := by
  intro h1 h2
  unfold OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1.H2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth := (h1 (ε / 2) (half_pos hε)).and (h2 (ε / 2) (half_pos hε))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN₀ N hN
  rw [filter_mersenne_eq_prime_filter N, Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R2
