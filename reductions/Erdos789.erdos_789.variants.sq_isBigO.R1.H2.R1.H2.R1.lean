import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1
import Mathlib

/-!
A finite-height reduction for the subset-sum problem.

A largest separated subset of size at most k spans the whole set by differences
of two subset sums. A simultaneous dilation modulo a prime makes all these
generators small. The modulus prevents both collisions of individual elements
and wraparound in relations supported on at most k+1 elements. Iteration gives
a model of height at most (16(k+1)^2)^k, independently of the input height.

In this bounded model separate the elements involved in nontrivial pair-sum
collisions from the rest. Every collision survives intact in the first part.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1_H2_R1

open Finset

private def Good (B : Finset ℤ) : Prop :=
  ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

private def Bad (k : ℕ) (A : Finset ℤ) : Prop :=
  ∀ B ⊆ A, B.card = k + 1 → ¬ Good B

private theorem largest (A : Finset ℤ) :
    ∃ D ⊆ A, Good D ∧ ∀ B ⊆ A, Good B → B.card ≤ D.card := by
  classical
  have he : Good ∅ := by
    intro T ht S hs _ _
    simp [subset_empty.mp ht, subset_empty.mp hs]
  obtain ⟨D, hd, hm⟩ := (A.powerset.filter Good).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  exact ⟨D, mem_powerset.mp (mem_filter.mp hd).1, (mem_filter.mp hd).2,
    fun B hb hg => hm B (mem_filter.mpr ⟨mem_powerset.mpr hb, hg⟩)⟩

private theorem span_max {A D : Finset ℤ} (hd : D ⊆ A) (hg : Good D)
    (hm : ∀ B ⊆ A, Good B → B.card ≤ D.card) (x : ℤ) (hx : x ∈ A) :
    ∃ T ⊆ D, ∃ S ⊆ D, x = (∑ a ∈ T, a) - ∑ b ∈ S, b := by
  by_cases h : x ∈ D
  · exact ⟨{x}, singleton_subset_iff.mpr h, ∅, empty_subset _, by simp⟩
  have hn : ¬ Good (insert x D) := by
    intro hi
    have := hm _ (insert_subset hx hd) hi
    rw [card_insert_of_notMem h] at this
    omega
  unfold Good at hn
  push Not at hn
  obtain ⟨T, ht, S, hs, hdis, he, hne⟩ := hn
  have sub {U : Finset ℤ} (hu : U ⊆ insert x D) (ha : x ∉ U) : U ⊆ D := by
    simpa [erase_eq_of_notMem ha] using subset_insert_iff.mp hu
  by_cases xt : x ∈ T
  · refine ⟨S, sub hs (disjoint_left.mp hdis xt), T.erase x, subset_insert_iff.mp ht, ?_⟩
    rw [sum_erase_eq_sub xt, he]
    ring
  by_cases xs : x ∈ S
  · refine ⟨T, sub ht xt, S.erase x, subset_insert_iff.mp hs, ?_⟩
    rw [sum_erase_eq_sub xs, he]
    ring
  exact (hne (hg _ (sub ht xt) _ (sub hs xs) hdis he)).elim

private theorem small_dilation (D : Finset ℤ) (q L b : ℕ) [Fact q.Prime]
    (hl : 0 < L) (hq : q ≤ b * L) (hc : b ^ D.card < q) :
    ∃ u : ZMod q, u ≠ 0 ∧ ∃ g : ℤ → ℤ, ∀ a : ℤ,
      (g a : ZMod q) = u * a ∧ (a ∈ D → |g a| ≤ (L : ℤ)) := by
  let v (r : ZMod q) (a : ℤ) := (r * a).val
  let bins (r : ZMod q) (a : D) : Fin b :=
    ⟨v r a / L, (Nat.div_lt_iff_lt_mul hl).mpr ((ZMod.val_lt _).trans_le hq)⟩
  obtain ⟨r, s, hrs, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bins
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card] using hc)
  refine ⟨r - s, sub_ne_zero.mpr hrs, fun a => (v r a : ℤ) - v s a, fun a => ⟨?_, ?_⟩⟩
  · simp [v, sub_mul]
  · intro ha
    have hh : v r a / L = v s a / L := congrArg Fin.val (congrFun he ⟨a, ha⟩)
    have hr := Nat.lt_div_mul_add (a := v r a) hl
    have hs := Nat.lt_div_mul_add (a := v s a) hl
    have h1 := Nat.div_mul_le_self (v r a) L
    have h2 := Nat.div_mul_le_self (v s a) L
    rw [hh] at hr h1
    change |(v r a : ℤ) - v s a| ≤ (L : ℤ)
    rw [abs_le]
    omega

private theorem sum_bound (g : ℤ → ℤ) (B : Finset ℤ) (r t : ℕ)
    (hc : B.card ≤ r) (hg : ∀ x ∈ B, |g x| ≤ (t : ℤ)) :
    |∑ x ∈ B, g x| ≤ (r : ℤ) * t := by
  refine (abs_sum_le_sum_abs g B).trans ((sum_le_sum hg).trans ?_)
  simpa using mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hc) (Int.natCast_nonneg t)

private theorem linear_cast {q : ℕ} (u : ZMod q) (f : ℤ → ℤ) (S : Finset ℤ)
    (h : ∀ a ∈ S, (f a : ZMod q) = u * a) :
    ((∑ a ∈ S, f a : ℤ) : ZMod q) = u * ((∑ a ∈ S, a : ℤ) : ZMod q) := by
  rw [Int.cast_sum, Int.cast_sum, mul_sum]
  exact sum_congr rfl h

private theorem small_eq {q : ℕ} {x y : ℤ} (he : (x : ZMod q) = y)
    (hs : |x - y| < (q : ℤ)) : x = y := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) q).mp (by rw [Int.cast_sub, he, sub_self])
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_lt] at hs; omega))

private theorem transport {A : Finset ℤ} {k q M R : ℕ} [Fact q.Prime]
    (bad : Bad k A) (ha : ∀ a ∈ A, |a| ≤ (M : ℤ))
    (hm : 2 * M < q) (hr : 2 * (k+1) * R < q)
    (u : ZMod q) (hu : u ≠ 0) (f : ℤ → ℤ)
    (hf : ∀ a ∈ A, (f a : ZMod q) = u * a ∧ |f a| ≤ (R : ℤ)) :
    (A.image f).card = A.card ∧ Bad k (A.image f) := by
  have inj : Set.InjOn f A := by
    intro a ha' b hb' he
    apply small_eq (q := q)
    · apply mul_left_cancel₀ hu
      rw [← (hf a ha').1, ← (hf b hb').1, he]
    · have h1 := abs_le.mp (ha a ha')
      have h2 := abs_le.mp (ha b hb')
      rw [abs_lt]
      omega
  refine ⟨card_image_of_injOn inj, ?_⟩
  intro C hc hcard good
  obtain ⟨B, hb, rfl⟩ := subset_image_iff.mp hc
  rw [card_image_of_injOn (inj.mono hb)] at hcard
  apply bad B hb hcard
  intro T ht S hs hd he
  have aux (P : Finset ℤ) (hp : P ⊆ B) :
      ((∑ a ∈ P, f a : ℤ) : ZMod q) = u * ((∑ a ∈ P, a : ℤ) : ZMod q) ∧
      |∑ a ∈ P, f a| ≤ ((k+1 : ℕ) : ℤ) * R :=
    ⟨linear_cast u f P (fun a h => (hf a (hb (hp h))).1),
      sum_bound f P (k+1) R ((card_le_card hp).trans hcard.le)
        (fun a h => (hf a (hb (hp h))).2)⟩
  have eq : ∑ a ∈ T, f a = ∑ a ∈ S, f a := by
    apply small_eq (q := q)
    · rw [(aux T ht).1, (aux S hs).1, he]
    · have h1 := abs_le.mp (aux T ht).2
      have h2 := abs_le.mp (aux S hs).2
      rw [abs_lt]
      push_cast at *
      constructor <;> nlinarith [show (2:ℤ) * (k+1) * R < q by exact_mod_cast hr]
  have it := inj.mono (ht.trans hb)
  have is' := inj.mono (hs.trans hb)
  rw [← card_image_of_injOn it, ← card_image_of_injOn is']
  apply good _ (image_mono f ht) _ (image_mono f hs)
  · rw [disjoint_left]
    intro x hxt hxs
    obtain ⟨a, hat, rfl⟩ := mem_image.mp hxt
    obtain ⟨b, hbs, hba⟩ := mem_image.mp hxs
    have := inj (hb (hs hbs)) (hb (ht hat)) hba
    exact disjoint_left.mp hd hat (this ▸ hbs)
  · rw [sum_image it, sum_image is']
    exact eq

private theorem shrink {k M : ℕ} {A : Finset ℤ} (hk : 0 < k)
    (big : (16 * (k+1)^2)^k < M)
    (ha : ∀ a ∈ A, |a| ≤ (M : ℤ)) (bad : Bad k A) :
    ∃ R < M, ∃ B : Finset ℤ, B.card = A.card ∧ Bad k B ∧ ∀ a ∈ B, |a| ≤ (R : ℤ) := by
  classical
  obtain ⟨D, hd, hg, hm⟩ := largest A
  have dk : D.card ≤ k := by
    by_contra! h
    obtain ⟨B, hb, hc⟩ := D.exists_subset_card_eq h
    exact bad B (hb.trans hd) hc
      (fun T ht S hs => hg T (ht.trans hb) S (hs.trans hb))
  let b := 16 * (k+1)^2
  let L := M / (4 * (k+1)) + 1
  have hl : 0 < L := Nat.succ_pos _
  have hb : 0 < b := by unfold b; positivity
  have bound : M < L * (4 * (k+1)) := by
    simpa only [L, add_mul, one_mul] using
      (Nat.lt_div_mul_add (a := M) (by positivity : 0 < 4 * (k+1)))
  obtain ⟨q, hq, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul
    (8 * (k+1)^2 * L) (by positivity)
  let _ : Fact q.Prime := ⟨hq⟩
  have mq : 2 * M < q := by
    have h := Nat.mul_le_mul_right L (show 8 * (k+1) ≤ 8 * (k+1)^2 by nlinarith)
    nlinarith
  have hbins : q ≤ b * L := by unfold b; convert hi using 1; ring
  have hcard : b ^ D.card < q :=
    (Nat.pow_le_pow_right hb dk).trans_lt (big.trans (by omega))
  obtain ⟨u, hu, g, hgu⟩ := small_dilation D q L b hl hbins hcard
  let R := 2 * k * L
  have rsmall : R < M := by
    have h1 : b < M := (Nat.le_self_pow (by omega : k ≠ 0) b).trans_lt big
    have h2 : 4 * (k+1) < M := lt_of_le_of_lt (by unfold b; nlinarith) h1
    have h3 : (L-1) * (4 * (k+1)) ≤ M := by
      simpa [L] using Nat.div_mul_le_self M (4 * (k+1))
    rw [Nat.sub_mul, one_mul] at h3
    have h4 := Nat.le_add_of_sub_le h3
    unfold R
    nlinarith
  have rq : 2 * (k+1) * R < q := by
    apply lt_of_le_of_lt _ lo
    unfold R
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right L (by nlinarith)
  have rep (a : ℤ) (ha' : a ∈ A) : ∃ z : ℤ, (z : ZMod q) = u * a ∧ |z| ≤ (R : ℤ) := by
    obtain ⟨T, ht, S, hs, he⟩ := span_max hd hg hm a ha'
    have aux (P : Finset ℤ) (hp : P ⊆ D) :
        |∑ x ∈ P, g x| ≤ (k : ℤ) * L :=
      sum_bound g P k L ((card_le_card hp).trans dk) (fun x hx => (hgu x).2 (hp hx))
    refine ⟨(∑ x ∈ T, g x) - ∑ x ∈ S, g x, ?_, ?_⟩
    · rw [Int.cast_sub, linear_cast u g T (fun x _ => (hgu x).1),
        linear_cast u g S (fun x _ => (hgu x).1), ← mul_sub, ← Int.cast_sub, ← he]
    · have h1 := abs_le.mp (aux T ht)
      have h2 := abs_le.mp (aux S hs)
      unfold R
      push_cast
      rw [abs_le]
      constructor <;> linarith
  choose! f hf using rep
  obtain ⟨hc, hbad⟩ := transport bad ha mq rq u hu f hf
  refine ⟨R, rsmall, A.image f, hc, hbad, ?_⟩
  intro a ha'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha'
  exact (hf x hx).2

private theorem bounded_model {k : ℕ} (hk : 0 < k) (A : Finset ℤ) (bad : Bad k A) :
    ∃ B : Finset ℤ, B.card = A.card ∧ Bad k B ∧
      ∀ a ∈ B, |a| ≤ (((16 * (k+1)^2)^k : ℕ) : ℤ) := by
  classical
  let P (m : ℕ) := ∃ B : Finset ℤ, B.card = A.card ∧ Bad k B ∧ ∀ a ∈ B, |a| ≤ (m : ℤ)
  have ex : ∃ m, P m := by
    refine ⟨A.sup Int.natAbs, A, rfl, bad, ?_⟩
    intro a ha
    have h := le_sup (f := Int.natAbs) ha
    rw [abs_le]
    omega
  obtain ⟨B, hc, hb, hr⟩ := Nat.find_spec ex
  have small : Nat.find ex ≤ (16 * (k+1)^2)^k := by
    by_contra! big
    obtain ⟨R, hlt, C, he, hbad, hR⟩ := shrink hk big hr hb
    exact (Nat.find_min ex hlt) ⟨C, he.trans hc, hbad, hR⟩
  exact ⟨B, hc, hb, fun a ha => (hr a ha).trans (Int.ofNat_le.mpr small)⟩

/-- Quadratic bound for bounded sets with unique unordered pair sums. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Finset ℤ,
    (∀ a ∈ A, |a| ≤ (((16 * (k+1)^2)^k : ℕ) : ℤ)) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b = c+d → a = c ∨ a = d) →
    (∀ B ⊆ A, B.card = k+1 →
      ¬ (∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card)) →
    A.card ≤ C * k^2

/-- Quadratic bound when every point participates in a nontrivial pair-sum collision. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Finset ℤ,
    (∀ a ∈ A, |a| ≤ (((16 * (k+1)^2)^k : ℕ) : ℤ)) →
    (∀ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a+b = c+d ∧ a ≠ c ∧ a ≠ d) →
    (∀ B ⊆ A, B.card = k+1 →
      ¬ (∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card)) →
    A.card ≤ C * k^2

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1.H2 := by
  classical
  rintro ⟨C, unique⟩ ⟨E, collisions⟩
  refine ⟨C + E + 1, Nat.succ_pos _, ?_⟩
  intro A ha _ _
  obtain ⟨D, hd, hg, hm⟩ := largest A
  have hk : 0 < D.card := by
    by_contra! h
    have he : D = ∅ := card_eq_zero.mp (by omega)
    have sub : A ⊆ {0} := by
      intro a ha'
      obtain ⟨T, ht, S, hs, eq⟩ := span_max hd hg hm a ha'
      rw [he] at ht hs
      simpa [subset_empty.mp ht, subset_empty.mp hs] using eq
    have := card_le_card sub
    simp at this
    omega
  refine ⟨D, hd, ?_, hg⟩
  have bad : Bad D.card A := by
    intro B hb hc hgood
    have := hm B hb hgood
    omega
  obtain ⟨F, hc, hb, hbound⟩ := bounded_model hk A bad
  let P (a : ℤ) := ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, a+b = c+d ∧ a ≠ c ∧ a ≠ d
  have inherit (G : Finset ℤ) (h : G ⊆ F) : Bad D.card G :=
    fun B hB => hb B (hB.trans h)
  have hU := unique D.card hk (F.filter fun a => ¬ P a)
    (fun a h => hbound a (mem_filter.mp h).1) (by
      intro a ha' b hb' c hc' d hd' he
      by_contra! hn
      exact (mem_filter.mp ha').2 ⟨b, (mem_filter.mp hb').1, c, (mem_filter.mp hc').1,
        d, (mem_filter.mp hd').1, he, hn.1, hn.2⟩)
    (inherit _ (filter_subset _ _))
  have hV := collisions D.card hk (F.filter P)
    (fun a h => hbound a (mem_filter.mp h).1) (by
      intro a ha'
      obtain ⟨haf, b, hbf, c, hcf, d, hdf, he, ac, ad⟩ := mem_filter.mp ha'
      have bc : b ≠ c := by omega
      have bd : b ≠ d := by omega
      have pb : P b := ⟨a, haf, c, hcf, d, hdf, by omega, bc, bd⟩
      have pc : P c := ⟨d, hdf, a, haf, b, hbf, he.symm, ac.symm, bc.symm⟩
      have pd : P d := ⟨c, hcf, a, haf, b, hbf, by omega, ad.symm, bd.symm⟩
      exact ⟨b, mem_filter.mpr ⟨hbf, pb⟩, c, mem_filter.mpr ⟨hcf, pc⟩,
        d, mem_filter.mpr ⟨hdf, pd⟩, he, ac, ad⟩)
    (inherit _ (filter_subset _ _))
  rw [← hc, ← card_filter_add_card_filter_not P, add_mul, add_mul]
  exact (Nat.add_le_add hV hU).trans (by omega)

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1_H2_R1
