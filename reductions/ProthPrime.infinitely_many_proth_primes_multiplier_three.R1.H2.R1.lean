import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1
import Mathlib

/-!
# A residue-weighted sieve for the multiplier-three progression

Write N = 12 * 16^j + 1. Sieve out exponents for which N has a prime
factor at most its cube root. A composite survivor has exactly two
prime factors, one in a square class modulo five and one in a nonsquare
class, since N is three modulo five. The former alone contributes more
than a third of the normalized logarithmic weight. A prime survivor
contributes zero and has the required base-five power by reciprocity.

The two open estimates concern the size of the sifted set and the mean
weight of its square-class factors. The bound on the mean is cumulative,
so it need not hold on short intervals containing very few survivors.
-/

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1_H2_R1

open Finset

private def candidate (j : ℕ) := 12 * 16 ^ j + 1

private def sifted (X : ℕ) :=
  (range X).filter fun j => candidate j < (candidate j).minFac ^ 3

private noncomputable def weight (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4),
    Real.log p / Real.log n

private lemma residue (j : ℕ) : candidate j % 5 = 3 := by
  have h := Nat.ModEq.pow j (show 16 ≡ 1 [MOD 5] by decide)
  rw [one_pow] at h
  exact ((Nat.ModEq.refl 12).mul h).add (Nat.ModEq.refl 1)

private lemma lower (j : ℕ) : 12 < candidate j := by
  have : 0 < 16 ^ j := by positivity
  unfold candidate
  omega

private lemma base_five (j : ℕ) (hp : (candidate j).Prime) :
    (5 : ZMod (12 * 16 ^ j + 1)) ^ (6 * 16 ^ j) = -1 := by
  let : Fact (candidate j).Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hmod : (candidate j : ℤ) % 5 = 3 := by exact_mod_cast residue j
  have hsym : legendreSym (candidate j) 5 = -1 := by
    have h := legendreSym.quadratic_reciprocity_one_mod_four
      (p := 5) (q := candidate j) (by decide) (by have := lower j; omega)
    norm_num only [Nat.cast_ofNat] at h
    rw [h, legendreSym.mod]
    norm_num only [Nat.cast_ofNat]
    rw [hmod]
    apply (legendreSym.eq_neg_one_iff 5).mpr
    rintro ⟨x, hx⟩
    exact (by decide : ∀ y : ZMod 5, ((3 : ℤ) : ZMod 5) ≠ y * y) x hx
  have h := legendreSym.eq_pow (candidate j) 5
  rw [hsym, show candidate j / 2 = 6 * 16 ^ j by unfold candidate; omega] at h
  push_cast at h
  exact h.symm

private lemma factor_pair {n : ℕ} (hn : 12 < n) (hs : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : ∃ q : ℕ, q.Prime ∧ n = n.minFac * q := by
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hm := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)).mp hc
  have hq1 : 1 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left n.minFac h
    omega
  refine ⟨q, ?_, hq⟩
  by_contra h
  have hd : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) (dvd_of_mul_left_eq _ hq.symm)
  have he := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
  have hle := (Nat.pow_le_pow_left he 2).trans (Nat.minFac_sq_le_self (by omega) h)
  exact hs.not_ge (calc
    n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * q := Nat.mul_le_mul_left _ hle
    _ = n := hq.symm)

private lemma square_class {p q : ℕ} (h : (p * q) % 5 = 3) :
    (p % 5 = 1 ∨ p % 5 = 4) ∨ (q % 5 = 1 ∨ q % 5 = 4) := by
  rw [Nat.mul_mod] at h
  have table : ∀ a b : Fin 5, a.val * b.val % 5 = 3 →
      (a.val = 1 ∨ a.val = 4) ∨ (b.val = 1 ∨ b.val = 4) := by decide
  exact table ⟨_, Nat.mod_lt p (by decide)⟩ ⟨_, Nat.mod_lt q (by decide)⟩ h

private lemma weight_nonneg (n : ℕ) (hn : 12 < n) : 0 ≤ weight n := by
  refine sum_nonneg fun p hp => div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg ?_)
  · exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le
  · exact_mod_cast (by omega : 1 ≤ n)

private lemma composite_weight (j : ℕ) (hs : candidate j < (candidate j).minFac ^ 3)
    (hc : ¬ (candidate j).Prime) : 1 ≤ 3 * weight (candidate j) := by
  have hn := lower j
  obtain ⟨q, hq, eq⟩ := factor_pair hn hs hc
  have hres := residue j
  rw [eq] at hres
  obtain ⟨p, hp⟩ : ((candidate j).primeFactors.filter
      (fun p => p % 5 = 1 ∨ p % 5 = 4)).Nonempty := by
    rcases square_class hres with h | h
    · exact ⟨_, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩, h⟩⟩
    · exact ⟨q, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hq, dvd_of_mul_left_eq _ eq.symm, by omega⟩, h⟩⟩
  have hpf := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  have hcube := hs.trans_le (Nat.pow_le_pow_left
    (Nat.minFac_le_of_dvd hpf.1.two_le hpf.2.1) 3)
  have hlog : Real.log (candidate j) < Real.log ((p : ℝ) ^ 3) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hcube)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hpos := Real.log_pos (show (1 : ℝ) < candidate j by exact_mod_cast (by omega : 1 < candidate j))
  have hterm : 1 ≤ 3 * (Real.log p / Real.log (candidate j)) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    exact hlog.le
  apply hterm.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact single_le_sum (f := fun r : ℕ => Real.log r / Real.log (candidate j))
    (fun r hr => div_nonneg (Real.log_nonneg (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).one_le)) hpos.le) hp

private lemma count_bound (X : ℕ) :
    ((sifted X).card : ℝ) ≤
      3 * (∑ j ∈ sifted X, weight (candidate j)) +
        ((sifted X).filter (fun j => (candidate j).Prime)).card := by
  have h := sum_le_sum (s := sifted X) (f := fun _ => (1 : ℝ))
    (g := fun j => 3 * weight (candidate j) + if (candidate j).Prime then 1 else 0)
    (by
      intro j hj
      by_cases hp : (candidate j).Prime
      · rw [if_pos hp]
        linarith [weight_nonneg _ (lower j)]
      · rw [if_neg hp, add_zero]
        exact composite_weight j (mem_filter.mp hj).2 hp)
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] using h

/-- Unboundedly many exponents survive sieving up to the cube root. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ,
    B < ((range X).filter fun j => 12 * 16 ^ j + 1 < (12 * 16 ^ j + 1 : ℕ).minFac ^ 3).card

/-- Along arbitrarily long prefixes, the mean normalized logarithmic mass
of prime factors in the two square classes stays strictly below one third
by a fixed margin. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    let N : ℕ → ℕ := fun j => 12 * 16 ^ j + 1
    let S := (range X).filter fun j => N j < (N j).minFac ^ 3
    3 * (∑ j ∈ S, ∑ p ∈ (N j).primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4),
      Real.log p / Real.log (N j)) ≤ (1 - δ) * S.card

theorem main : H1 → H2 →
    OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H2 := by
  rintro h1 ⟨δ, hδ, h2⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt (((b + 1 : ℕ) : ℝ) / δ)
  obtain ⟨Y, hY⟩ := h1 K
  obtain ⟨X, hYX, hX⟩ := h2 Y
  change K < (sifted Y).card at hY
  change 3 * (∑ j ∈ sifted X, weight (candidate j)) ≤ (1 - δ) * (sifted X).card at hX
  have hsub : sifted Y ⊆ sifted X := filter_subset_filter _ (range_mono hYX)
  have hbig : ((b + 1 : ℕ) : ℝ) < ((sifted X).card : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).mp
    exact hK.trans (by exact_mod_cast hY.trans_le (card_le_card hsub))
  have hmany : b + 1 < ((sifted X).filter (fun j => (candidate j).Prime)).card := by
    have hreal : ((b + 1 : ℕ) : ℝ) <
        (((sifted X).filter (fun j => (candidate j).Prime)).card : ℝ) := by
      linarith only [hbig, hX, count_bound X]
    exact_mod_cast hreal
  by_contra h
  apply hmany.not_ge
  rw [← card_range (b + 1)]
  apply card_le_card
  intro j hj
  apply mem_range.mpr
  by_contra! hle
  exact h ⟨j, base_five j (mem_filter.mp hj).2, by omega⟩

end OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1_H2_R1
