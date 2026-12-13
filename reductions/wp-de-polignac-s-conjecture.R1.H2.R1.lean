import OMAReductions.R_wp_de_polignac_s_conjecture_R1
import Mathlib

/-!
Force composite interior offsets by a factorial construction, then compare
two sieve counts on a fixed progression. Both estimates use the same
eighth-root sifted count as a reference, so no local density constant
is needed. The second estimate concerns only products of two primes.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1
open Finset

/-- A divisor of each interior term whose prime factors all exceed the gap. -/
private def block (k j : ℕ) : ℕ :=
  (2*k).factorial * ((2*k).factorial / (2*j+1)) + 1

private theorem progression (k : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ a.Coprime b ∧ a.Coprime (b + 2*k) ∧
      ∀ t j : ℕ, 1 ≤ j → j < k → ¬ (a*t+b+2*j).Prime := by
  let F := (2*k).factorial
  let b := F*F + 1
  let a := ∏ j ∈ Ico 1 k, block k j
  have fac (j : ℕ) (hj : j < k) : b + 2*j = block k j * (2*j+1) := by
    have hd : 2*j+1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
    change F*F + 1 + 2*j = (F*(F / (2*j+1)) + 1) * (2*j+1)
    rw [add_mul, mul_assoc, Nat.div_mul_cancel hd]
    ring
  have large (p j : ℕ) (hp : p.Prime) (hd : p ∣ block k j) : 2*k < p := by
    by_contra! h
    have hf : p ∣ F := Nat.dvd_factorial hp.pos h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left hf (F / (2*j+1)))).mpr hd)
  have avoid (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : ¬ p ∣ b ∧ ¬ p ∣ b + 2*k := by
    obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff (block k)).mp hd
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    have hl := large p j hp hdj
    have hi : p ∣ b + 2*j := by rw [fac j h2]; exact dvd_mul_of_dvd_left hdj _
    constructor
    · intro h
      have := Nat.le_of_dvd (by omega : 0 < 2*j) ((Nat.dvd_add_iff_right h).mpr hi)
      omega
    · intro h
      have d : p ∣ 2*k - 2*j := (Nat.dvd_add_iff_right hi).mpr (by
        rwa [show b + 2*j + (2*k - 2*j) = b + 2*k by omega])
      have := Nat.le_of_dvd (by omega) d
      omega
  refine ⟨a, b, prod_pos (fun j _ => Nat.succ_pos _),
    Nat.coprime_of_dvd' (fun p hp hd h => ((avoid p hp hd).1 h).elim),
    Nat.coprime_of_dvd' (fun p hp hd h => ((avoid p hp hd).2 h).elim), ?_⟩
  intro t j h1 h2 hpr
  have hd : block k j ∣ a := dvd_prod_of_mem (block k) (mem_Ico.mpr ⟨h1,h2⟩)
  have hdiv : block k j ∣ a*t+b+2*j := by
    rw [add_assoc, fac j h2]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  have hb : 1 < block k j := by
    have hf : 0 < F := Nat.factorial_pos _
    have hq : 0 < F / (2*j+1) := Nat.div_pos
      (Nat.le_of_dvd hf (Nat.dvd_factorial (by omega) (by omega))) (by omega)
    exact Nat.succ_lt_succ (Nat.mul_pos hf hq)
  have he := (Nat.dvd_prime hpr).mp hdiv
  rw [add_assoc, fac j h2] at he
  have := Nat.mul_le_mul_left (block k j) (by omega : 2 ≤ 2*j+1)
  omega

private theorem cofactor {n : ℕ} (hn : 1 < n) (h : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : (n / n.minFac).Prime := by
  let q := n.minFac
  let r := n / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hr : q ≤ r := Nat.minFac_le_div (by omega) hc
  have he : q*r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have h2 := hq.two_le
  by_contra hnp
  have hs : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hd : r.minFac ∣ n := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) q
  have hl : q ≤ r.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show r ≠ 1 by omega)).two_le hd
  apply h.not_ge
  calc
    q^3 = q * q^2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q ((Nat.pow_le_pow_left hl 2).trans hs)
    _ = n := he

/-- Lower bound for the cube-root sieve on an unbounded sequence of intervals. -/
def H1 : Prop :=
  ∀ a b k : ℕ, 0 < a → 1 ≤ k → a.Coprime b → a.Coprime (b + 2*k) →
    ∀ N : ℕ, ∃ X ≥ N,
      let P := (Ioc X (2*X)).filter fun t => (a*t+b).Prime
      let m := fun t => a*t+b+2*k
      (P.filter fun t => m t < (m t).minFac ^ 8).card <
        3 * (P.filter fun t => m t < (m t).minFac ^ 3).card

/-- Upper bound for the switched sum over prime divisors and prime cofactors.
The smaller prime is counted once, including for a square. -/
def H2 : Prop :=
  ∀ a b k : ℕ, 0 < a → 1 ≤ k → a.Coprime b → a.Coprime (b + 2*k) →
    ∀ᶠ X : ℕ in Filter.atTop,
      let P := (Ioc X (2*X)).filter fun t => (a*t+b).Prime
      let m := fun t => a*t+b+2*k
      4 * (∑ q ∈ (Icc 2 (m (2*X))).filter Nat.Prime,
        (P.filter fun t => q^2 ≤ m t ∧ m t < q^3 ∧ q ∣ m t ∧ (m t / q).Prime).card) ≤
          (P.filter fun t => m t < (m t).minFac ^ 8).card

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R1.H2 := by
  intro lower upper k hk M
  obtain ⟨a,b,ha,hb,hc,avoid⟩ := progression k
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (upper a b k ha hk hb hc)
  obtain ⟨X,hX,lo⟩ := lower a b k ha hk hb hc (max N (max M 2))
  have hi := hN X (by omega)
  let P := (Ioc X (2*X)).filter fun t => (a*t+b).Prime
  let m := fun t => a*t+b+2*k
  let S := P.filter fun t => m t < (m t).minFac ^ 3
  let Q := (Icc 2 (m (2*X))).filter Nat.Prime
  let T := fun q : ℕ =>
    P.filter fun t => q^2 ≤ m t ∧ m t < q^3 ∧ q ∣ m t ∧ (m t / q).Prime
  have gap : 4 * (∑ q ∈ Q, (T q).card) < 3 * S.card := lt_of_le_of_lt hi lo
  have existsPrime : ∃ t ∈ S, (m t).Prime := by
    by_contra! bad
    have cover : S ⊆ Q.biUnion T := by
      intro t ht
      have hnp := bad t ht
      obtain ⟨htP,hr⟩ := mem_filter.mp ht
      have htX := (mem_Ioc.mp (mem_filter.mp htP).1).2
      have hn : 1 < m t := by dsimp [m]; omega
      have hm : m t ≤ m (2*X) := by
        have := Nat.mul_le_mul_left a htX
        dsimp [m]
        omega
      have hp := Nat.minFac_prime (show m t ≠ 1 by omega)
      have hd := Nat.minFac_dvd (m t)
      refine mem_biUnion.mpr ⟨(m t).minFac, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨hp.two_le, (Nat.le_of_dvd (by omega) hd).trans hm⟩, hp⟩, ?_⟩
      exact mem_filter.mpr ⟨htP, Nat.minFac_sq_le_self (by omega) hnp, hr, hd,
        cofactor hn hr hnp⟩
    have count : S.card ≤ ∑ q ∈ Q, (T q).card :=
      (card_le_card cover).trans card_biUnion_le
    omega
  obtain ⟨t,ht,hprime⟩ := existsPrime
  obtain ⟨htX,hp⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htx := (mem_Ioc.mp htX).1
  have hle : t ≤ a*t := Nat.le_mul_of_pos_left t ha
  have ho := hp.odd_of_ne_two (by omega)
  exact ⟨a*t+b, by omega, Nat.odd_iff.mp ho, hp, hprime, avoid t⟩

end OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1
