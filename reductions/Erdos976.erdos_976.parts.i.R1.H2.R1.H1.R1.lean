import OMAReductions.R_Erdos976_erdos_976_parts_i_R1_H2_R1
import Mathlib

/-! Split the product of polynomial values into its small and intermediate
prime powers. A deficit forces a large prime in an individual value. -/

namespace OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1_H1_R1

open Polynomial

private def mass (g : ℤ[X]) (a : ℤ) (n : ℕ) : ℕ :=
  ∏ m ∈ Finset.Icc 1 n, (g.eval (a * (m : ℤ))).natAbs

/-- Quadratic or cubic growth on a nonzero progression leaves half an exponent per index above the factorial scale. -/
def H1 : Prop :=
  ∀ (g : ℤ[X]) (a : ℤ), g.Monic → Irreducible g → 2 ≤ g.natDegree → g.natDegree ≤ 3 → a ≠ 0 →
    ∃ N : ℕ, ∀ n ≥ N, n ^ (n + n / 4 + n / 4) < mass g a n

/-- Small prime powers contribute at most an exponent of n plus a quarter of n. -/
def H2 : Prop :=
  ∀ (g : ℤ[X]) (a : ℤ), g.Monic → Irreducible g → 2 ≤ g.natDegree → g.natDegree ≤ 3 → a ≠ 0 →
    ∃ N : ℕ, ∀ n ≥ N, let M := mass g a n
    (∏ p ∈ M.primeFactors.filter (fun p => p ≤ n), p ^ M.factorization p) ≤ n ^ (n + n / 4)

/-- Control only the narrow band above n, counting all multiplicities. -/
def H3 : Prop :=
  ∀ (g : ℤ[X]) (a : ℤ), g.Monic → Irreducible g → 2 ≤ g.natDegree → g.natDegree ≤ 3 → a ≠ 0 →
    (∀ i < g.natDegree, a ^ (g.natDegree - 1 - i) ∣ g.coeff i) →
    ∃ k N : ℕ, 1 ≤ k ∧ ∀ n ≥ N, let M := mass g a n
    (∏ p ∈ M.primeFactors.filter (fun p => n < p ∧ p ^ k < n ^ (k + 1)),
      p ^ M.factorization p) ≤ n ^ (n / 4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1.H1 := by
  intro growth small band g a mon irr deg upper ha divs
  obtain ⟨A, hA⟩ := growth g a mon irr deg upper ha
  obtain ⟨B, hB⟩ := small g a mon irr deg upper ha
  obtain ⟨k, D, hk, hD⟩ := band g a mon irr deg upper ha divs
  refine ⟨k, 1, max A (max B D), hk, le_rfl, ?_⟩
  intro n hn
  let M := mass g a n
  have large : n ^ (n + n / 4 + n / 4) < M := hA n (by omega)
  have pos : M ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) large).ne'
  have existsPrime : ∃ p ∈ M.primeFactors, n ^ (k + 1) ≤ p ^ k := by
    by_contra! h
    have eq : M.primeFactors.filter (fun p => ¬ p ≤ n) =
        M.primeFactors.filter (fun p => n < p ∧ p ^ k < n ^ (k + 1)) := by
      ext p
      simp only [Finset.mem_filter, not_le]
      exact ⟨fun hp => ⟨hp.1, hp.2, h p hp.1⟩, fun hp => ⟨hp.1, hp.2.1⟩⟩
    have split := Finset.prod_filter_mul_prod_filter_not (s := M.primeFactors)
      (fun p => p ≤ n) (fun p => p ^ M.factorization p)
    rw [eq, ← Nat.prod_primeFactors_pow_factorization pos] at split
    apply large.not_ge
    calc
      M = _ := split.symm
      _ ≤ n ^ (n + n / 4) * n ^ (n / 4) :=
        Nat.mul_le_mul (hB n (by omega)) (hD n (by omega))
      _ = n ^ (n + n / 4 + n / 4) := by rw [← pow_add]
  obtain ⟨p, hp, big⟩ := existsPrime
  have prime := Nat.prime_of_mem_primeFactors hp
  have dvd : p ∣ ∏ m ∈ Finset.Icc 1 n, (g.eval (a * (m : ℤ))).natAbs :=
    Nat.dvd_of_mem_primeFactors hp
  have extract (s : Finset ℕ) (f : ℕ → ℕ) (h : p ∣ ∏ i ∈ s, f i) :
      ∃ m ∈ s, p ∣ f m := by
    induction s using Finset.induction_on with
    | empty => simp [prime.ne_one] at h
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx] at h
      rcases prime.dvd_mul.mp h with h | h
      · exact ⟨x, Finset.mem_insert_self _ _, h⟩
      obtain ⟨m, hm, hd⟩ := ih h
      exact ⟨m, Finset.mem_insert_of_mem hm, hd⟩
  obtain ⟨m, hm, hd⟩ := extract (Finset.Icc 1 n) (fun i => (g.eval (a * (i : ℤ))).natAbs) dvd
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  exact ⟨m, lo, hi, p, prime, Int.natCast_dvd.mpr hd, by simpa using big⟩

end OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1_H1_R1
