import FormalConjectures.OEIS.«34693»
import Mathlib

/-!
# A partial covering criterion for large least prime multipliers

At scale t = 2^d, sieve the indices k up to C t d by choosing one
nonzero residue class for each prime up to t. H1 allows up to t/d
survivors. H2 supplies a pool of primes between t³ and t⁴. Assigning
one fresh prime to each survivor costs at most 4t additional binary
digits in the modulus. Negating the inverses of the chosen residues
then gives simultaneous congruences for n making every k n + 1
composite. The shift by t⁴ times the modulus ensures proper divisibility.

The partial covering estimate is the main open input. The prime supply
estimate is independent of the residue choices.
-/

namespace OMA.R_OeisA34693_a_unbounded_R2

open Finset

private theorem complete_cover {d C : ℕ} (hd : 4 ≤ d) (hc : C ≤ 2 ^ d)
    (r : ℕ → ℕ) (E : Finset ℕ) (he : E ⊆ Icc 1 (C * 2 ^ d * d))
    (hsize : E.card * d ≤ 2 ^ d)
    (hs : ∀ k ∈ Icc 1 (C * 2 ^ d * d), k ∉ E →
      ∃ p ∈ Nat.primesLE (2 ^ d), ¬ p ∣ r p ∧ k ≡ r p [MOD p])
    (supply : 2 ^ d ≤ ((Ioc ((2 ^ d) ^ 3) ((2 ^ d) ^ 4)).filter Nat.Prime).card) :
    ∃ (P : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≤ (2 ^ d) ^ 4) ∧
      (∏ p ∈ P, p) ≤ 2 ^ (6 * 2 ^ d) ∧
      ∀ k ∈ Icc 1 (C * 2 ^ d * d), ∃ p ∈ P, ¬ p ∣ a p ∧ k ≡ a p [MOD p] := by
  classical
  let t := 2 ^ d
  let Q := (Ioc (t ^ 3) (t ^ 4)).filter Nat.Prime
  have hdt : d ≤ t := Nat.lt_two_pow_self.le
  have hsmall : t ≤ t ^ 3 := Nat.le_self_pow (by decide) _
  have hidx : C * t * d ≤ t ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul_right t hc) hdt
  have hcard : E.card ≤ Q.card :=
    (Nat.le_mul_of_pos_right E.card (by omega : 0 < d)).trans (hsize.trans supply)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card Q by simpa using hcard)
  let g : E → ℕ := fun i => (f i).val
  have hg : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  have hq (i : E) : t ^ 3 < g i ∧ g i ≤ t ^ 4 ∧ (g i).Prime := by
    obtain ⟨hi, hp⟩ := mem_filter.mp (f i).property
    exact ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2, hp⟩
  let T := E.attach.image g
  have hT (p : ℕ) (hp : p ∈ T) : t ^ 3 < p ∧ p ≤ t ^ 4 ∧ p.Prime := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hq i
  have hdis : Disjoint t.primesLE T := by
    refine disjoint_left.mpr fun p hp ht => ?_
    exact (hT p ht).1.not_ge ((Nat.mem_primesLE.mp hp).1.trans hsmall)
  let a := Function.extend g (fun i : E => i.val) r
  refine ⟨t.primesLE ∪ T, a, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact ⟨(Nat.mem_primesLE.mp h).2,
        (Nat.mem_primesLE.mp h).1.trans (Nat.le_self_pow (by decide) t)⟩
    · exact ⟨(hT p h).2.2, (hT p h).2.1⟩
  · have hbase : (∏ p ∈ t.primesLE, p) ≤ 2 ^ (2 * t) := by
      rw [pow_mul]
      exact primorial_le_four_pow t
    have hcost : (∏ p ∈ T, p) ≤ 2 ^ (4 * t) := by
      calc
        _ ≤ ∏ _p ∈ T, t ^ 4 :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hT p hp).2.1)
        _ = 2 ^ (4 * (E.card * d)) := by
          rw [prod_const, show T.card = E.card by
            unfold T
            rw [card_image_of_injective _ hg, card_attach]]
          unfold t
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 hsize)
    rw [prod_union hdis]
    refine (Nat.mul_le_mul hbase hcost).trans ?_
    rw [← pow_add, show 2 * t + 4 * t = 6 * t by ring]
  · intro k hk
    by_cases h : k ∈ E
    · let i : E := ⟨k, h⟩
      refine ⟨g i, mem_union_right _ (mem_image.mpr ⟨i, mem_attach _ _, rfl⟩), ?_⟩
      have ha : a (g i) = k := hg.extend_apply _ _ i
      rw [ha]
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp (he h)
      exact ⟨fun hv => (hq i).1.not_ge ((Nat.le_of_dvd hlo hv).trans
        (hhi.trans hidx)), Nat.ModEq.refl k⟩
    · obtain ⟨p, hp, hn, hmod⟩ := hs k hk h
      have ha : a p = r p := by
        apply Function.extend_apply'
        rintro ⟨i, rfl⟩
        exact (hq i).1.not_ge ((Nat.mem_primesLE.mp hp).1.trans hsmall)
      exact ⟨p, mem_union_left _ hp, by rwa [ha], by rwa [ha]⟩

private theorem avoid_primes {K t : ℕ} (ht : 16 ≤ t)
    (P : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ t ^ 4)
    (hprod : (∏ p ∈ P, p) ≤ 2 ^ (6 * t))
    (hcov : ∀ k ∈ Icc 1 K, ∃ p ∈ P, ¬ p ∣ a p ∧ k ≡ a p [MOD p]) :
    ∃ n : ℕ, 16 ≤ n ∧ n < 2 ^ (10 * t) ∧ K < OeisA34693.a n := by
  let M := ∏ p ∈ P, p
  have hm : 0 < M := prod_pos fun p h => (hp p h).1.pos
  let b : ℕ → ℕ := fun p => (-((a p : ZMod p)⁻¹)).val
  have hne : ∀ i ∈ P, id i ≠ 0 := fun i hi => (hp i hi).1.ne_zero
  have hpair : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p h q h' hneq
    exact (Nat.coprime_primes (hp p h).1 (hp q h').1).mpr hneq
  let x := Nat.chineseRemainderOfFinset b id P hne hpair
  let n := t ^ 4 * M + x.val
  have hn : t ^ 4 ≤ n :=
    (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_right _ _)
  have hlo := ht.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) t).trans hn)
  have hhi : n < 2 ^ (10 * t) := by
    have hx : x.val < M := Nat.chineseRemainderOfFinset_lt_prod b id hne hpair
    have ht4 : t ^ 4 < 2 ^ (4 * t) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    calc
      n < t ^ 4 * M + M := Nat.add_lt_add_left hx _
      _ = (t ^ 4 + 1) * M := by ring
      _ ≤ 2 ^ (4 * t) * 2 ^ (6 * t) := Nat.mul_le_mul ht4 hprod
      _ = _ := by rw [← pow_add, show 4 * t + 6 * t = 10 * t by ring]
  refine ⟨n, hlo, hhi, ?_⟩
  have hprime : (OeisA34693.a n * n + 1).Prime := by
    unfold OeisA34693.a
    rw [Nat.nth_zero]
    suffices h : (Set.ofPred fun k : ℕ => (k * n + 1).Prime).Nonempty from Nat.sInf_mem h
    obtain ⟨q, hq, hgt, hmod⟩ :=
      Nat.exists_prime_gt_modEq_one 1 (show n ≠ 0 by omega)
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    refine ⟨k, show (k * n + 1).Prime from ?_⟩
    rwa [Nat.mul_comm, ← hk, Nat.sub_add_cancel hgt.le]
  let k := OeisA34693.a n
  have hpos : 1 ≤ k := by
    by_contra! h
    have hz : OeisA34693.a n = 0 := Nat.eq_zero_of_le_zero (by change k ≤ 0; omega)
    simp [hz] at hprime
  by_contra! hk
  obtain ⟨p, hmem, hnon, hka⟩ := hcov k (mem_Icc.mpr ⟨hpos, hk⟩)
  have hpr := (hp p hmem).1
  have : Fact p.Prime := ⟨hpr⟩
  have hpn : n ≡ b p [MOD p] := by
    have hdiv : p ∣ M := dvd_prod_of_mem (fun i => i) hmem
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv (t ^ 4))
    simpa only [zero_add] using (hz.add (show x.val ≡ b p [MOD p] from x.property p hmem))
  have hdvd : p ∣ k * n + 1 := by
    have ha : (a p : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hnon
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hka,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpn]
    unfold b
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ ha, neg_add_cancel]
  have hlt : p < k * n + 1 :=
    Nat.lt_succ_of_le (((hp p hmem).2.trans hn).trans (Nat.le_mul_of_pos_left n hpos))
  exact hlt.ne ((hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left hpr.ne_one)

private theorem log_bound {x : ℝ} {m : ℕ} (hx : 0 < x) (h : x < 2 ^ m) :
    Real.log x ≤ m := by
  have hl := Real.log_lt_log hx h
  rw [Real.log_pow] at hl
  exact hl.le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))

/-- A sieve by nonzero classes with at most t/d survivors. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ d : ℕ, 4 ≤ d ∧ C ≤ 2 ^ d ∧
    ∃ r : ℕ → ℕ, ∃ E : Finset ℕ,
      E ⊆ Icc 1 (C * 2 ^ d * d) ∧ E.card * d ≤ 2 ^ d ∧
      ∀ k ∈ Icc 1 (C * 2 ^ d * d), k ∉ E →
        ∃ p ∈ Nat.primesLE (2 ^ d), ¬ p ∣ r p ∧ k ≡ r p [MOD p]

/-- A supply of distinct primes larger than all indices in the sieve. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → let t := 2 ^ d
    t ≤ ((Ioc (t ^ 3) (t ^ 4)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OeisA34693.a_unbounded := by
  intro sieve supply
  rintro ⟨B, hB⟩
  obtain ⟨C, hC⟩ := exists_nat_gt B
  obtain ⟨d, hd, hc, r, E, he, hsize, hs⟩ := sieve (20 * C)
  obtain ⟨P, a, hp, hprod, hcov⟩ := complete_cover hd hc r E he hsize hs (supply d hd)
  have ht : 16 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  obtain ⟨n, hn, hhi, hleast⟩ := avoid_primes ht P a hp hprod hcov
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hl : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hpos]
    linarith [Real.exp_one_lt_d9]
  have hlp : 0 < Real.log n := by linarith
  have hu : Real.log n ≤ ((10 * 2 ^ d : ℕ) : ℝ) :=
    log_bound hpos (by exact_mod_cast hhi)
  have hv : Real.log (Real.log n) ≤ ((2 * d : ℕ) : ℝ) := by
    apply log_bound hlp
    refine lt_of_le_of_lt hu ?_
    have hpow : 10 * 2 ^ d < (2 : ℕ) ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    exact_mod_cast hpow
  have hll := Real.log_pos hl
  have hratio : (C : ℝ) < (OeisA34693.a n : ℝ) / (Real.log n * Real.log (Real.log n)) := by
    rw [lt_div_iff₀ (mul_pos hlp hll)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul hu hv hll.le (by positivity)) (Nat.cast_nonneg C)) ?_
    exact_mod_cast (show C * (10 * 2 ^ d * (2 * d)) < OeisA34693.a n by
      convert hleast using 1
      ring)
  exact (hC.trans hratio).not_ge (hB ⟨n, rfl⟩)

end OMA.R_OeisA34693_a_unbounded_R2
