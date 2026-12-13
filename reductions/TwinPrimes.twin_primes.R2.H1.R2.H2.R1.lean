import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R2
import Mathlib

-- Reduction TwinPrimes.twin_primes.R2.H1.R2.H2.R1 of step TwinPrimes.twin_primes.R2.H1.R2.H2

/-!
# Splitting the small-divisor penalty at `q ^ 5 = X`

`TwinPrimes.twin_primes.R2.H1.R2.H2` bounds, by `(117/10) X / (log X)^2`, the number of pairs
`(q, p)` with `q` prime in the window `Y < q ^ 10`, `q ^ 5 ≤ X ^ 2`, `p ≤ X` a prime whose shift
`p + 2` is `Y`-rough, and `q ∣ p + 2`, where `Y = ⌊X / (log X)^3⌋`.

The two ends of the window behave very differently for an upper-bound sieve.

* Low range `q ≤ X ^ (1/5)`. Sieving the primes `p ≡ -2 (mod q)` for roughness of `p + 2`, the
  combined moduli `q d` stay below `X ^ (1/2)` for sieve levels `d ≤ X ^ (1/2) / q`, which is at
  least `X ^ (3/10)`, so the Bombieri–Vinogradov theorem for shifted primes controls the
  remainder with sieve parameter `s ≥ 3`. With `q = X ^ θ`, `z = X ^ (1/10)` and
  `V(z) = ∏_{2 < ℓ < z} (1 - 1/(ℓ - 1))`, where `log z · V(z) → 2 C₂ e^(-γ) ≈ 0.7414`, the linear
  upper-bound function gives about `7.414 · F(5 - 10 θ) / q` times `X / (log X)^2` per prime `q`;
  summing over `θ ∈ [1/10, 1/5]` gives about `5.52`, below the constant `29/5` kept for `H1`.
* High range `X ^ (1/5) < q ≤ X ^ (2/5)`. Here `X ^ (1/2) / q` falls below `X ^ (3/10)` and the
  level `1/2` sieve alone loses up to the factor `F(1) = 2 e^γ`. The expected size is about
  `7.414 · log 2 ≈ 5.14`, which leaves room inside the constant `59/10` kept for `H2`.

In the high range the window condition `Y < q ^ 10` is automatic, because `Y ≤ X < q ^ 5`; it is
dropped from `H2`. `main` splits the sum over `q` at `q ^ 5 = X` and adds the two bounds
(`29/5 + 59/10 = 117/10`).
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R2_H2_R1

open Filter Finset Real
open scoped BigOperators Topology

/-- Low range `q ^ 5 ≤ X`: penalty bound with constant `29/5`. -/
def H1 : Prop :=
  ∀ᶠ X : Nat in atTop,
    let Y : Nat := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
    let rough := (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, Y < q^10
    let low := (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X
    ((∑ q ∈ low, (rough.filter (fun p => q ∣ p+2)).card : Nat):ℝ) ≤
      (29/5)*((X:ℝ)/(log (X:ℝ))^2)

/-- High range `X < q ^ 5 ≤ X ^ 2`: penalty bound with constant `59/10`. -/
def H2 : Prop :=
  ∀ᶠ X : Nat in atTop,
    let Y : Nat := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
    let rough := (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, Y < q^10
    let high := (range (X+3)).filter fun q => q.Prime ∧ X < q^5 ∧ q^5 ≤ X^2
    ((∑ q ∈ high, (rough.filter (fun p => q ∣ p+2)).card : Nat):ℝ) ≤
      (59/10)*((X:ℝ)/(log (X:ℝ))^2)

/-- The roughness level `⌊X / (log X)^3⌋` does not exceed `X` once `X ≥ 3`. -/
lemma floor_le_self {X : ℕ} (hX : 3 ≤ X) : ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊ ≤ X := by
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have he : exp 1 ≤ (X:ℝ) := by
    have h3 : (3:ℝ) ≤ X := by exact_mod_cast hX
    have := Real.exp_one_lt_d9
    linarith
  have hlog : 1 ≤ log (X:ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hdiv : (X:ℝ)/(log (X:ℝ))^3 ≤ X := div_le_self hX0.le (one_le_pow₀ hlog)
  have hnn : 0 ≤ (X:ℝ)/(log (X:ℝ))^3 := by positivity
  have : ((⌊(X:ℝ)/(log (X:ℝ))^3⌋₊ : ℕ) : ℝ) ≤ X := (Nat.floor_le hnn).trans hdiv
  exact_mod_cast this

/-- Splitting the window of small primes at `q ^ 5 = X`. -/
lemma split_window (X Y : ℕ) (hYX : Y ≤ X) (c : ℕ → ℕ) :
    ((∑ q ∈ (range (X+3)).filter (fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2), c q : Nat) : ℝ) =
      ((∑ q ∈ (range (X+3)).filter (fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X), c q : Nat) : ℝ) +
      ((∑ q ∈ (range (X+3)).filter (fun q => q.Prime ∧ X < q^5 ∧ q^5 ≤ X^2), c q : Nat) :
        ℝ) := by
  rw [← Nat.cast_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((range (X+3)).filter (fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2)) (fun q => q^5 ≤ X),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨⟨hp, hy, _⟩, h5⟩
      exact ⟨hp, hy, h5⟩
    · rintro ⟨hp, hy, h5⟩
      exact ⟨⟨hp, hy, h5.trans (Nat.le_self_pow (by norm_num) X)⟩, h5⟩
  · congr 1
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨⟨hp, _, h2⟩, h5⟩
      exact ⟨hp, not_le.mp h5, h2⟩
    · rintro ⟨hp, hx, h2⟩
      refine ⟨⟨hp, ?_, h2⟩, not_le.mpr hx⟩
      calc Y ≤ X := hYX
        _ < q^5 := hx
        _ ≤ q^10 := Nat.pow_le_pow_right hp.pos (by norm_num)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R2.H2 := by
  intro h1 h2
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R2.H2
  filter_upwards [h1, h2, eventually_ge_atTop 3] with X hX1 hX2 hX3
  dsimp only at hX1 hX2 ⊢
  rw [split_window X _ (floor_le_self hX3)]
  linarith

end OMA.R_TwinPrimes_twin_primes_R2_H1_R2_H2_R1
