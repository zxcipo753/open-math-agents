import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1
import Mathlib

/-!
# Reduction `Kaplansky.idempotent_conjecture.R2.H2.R1.H2`

Refines the prime-characteristic core (`FG` torsion-free non-abelian group without unique
products whose group algebra has zero divisors, idempotent `a` with `(a.coeff 1) ^ p = a.coeff 1`
and `2 ≤ a.coeff.support.card`) as follows, unconditionally:
1. The augmentation `ε(a)` is an idempotent of the field `K`, hence `0` or `1`.
2. If `ε(a) = 1`, pass to the complementary idempotent `1 - a`: it has augmentation `0`, and
   its trace `1 - a.coeff 1` again satisfies the Frobenius-Zalesskii equation, since
   `(1 - t) ^ p = 1 - t ^ p` in characteristic `p`.
3. Every nonzero augmentation-zero idempotent over a torsion-free group has support of size
   at least `3` (sizes `0`, `1`, `2` are excluded by comparing coefficients of `b * b`).

So only nonzero augmentation-zero idempotents with support of size at least `3` remain; they
are split into the smallest open support size `3` (`H1`) and support size at least `4` (`H2`).
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1

/-- No augmentation-zero idempotent with support of size exactly `3` and Frobenius-Zalesskii
trace exists in the prime-characteristic core. -/
def H1 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [Countable K] [CharP K p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → (∃ x y : G, x * y ≠ y * x) → ¬ UniqueProds G →
    ¬ NoZeroDivisors (MonoidAlgebra K G) →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a →
      (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K) a = 0 →
      (a.coeff 1) ^ p = a.coeff 1 → a.coeff.support.card = 3 → False

/-- No augmentation-zero idempotent with support of size at least `4` and Frobenius-Zalesskii
trace exists in the prime-characteristic core. -/
def H2 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [Countable K] [CharP K p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → (∃ x y : G, x * y ≠ y * x) → ¬ UniqueProds G →
    ¬ NoZeroDivisors (MonoidAlgebra K G) →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a →
      (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K) a = 0 →
      (a.coeff 1) ^ p = a.coeff 1 → 4 ≤ a.coeff.support.card → False

section

open scoped Classical

private lemma eq_one_of_pow_eq_one {H : Type} [Group H] (htf : Monoid.IsTorsionFree H)
    {g : H} {n : ℕ} (hn : 0 < n) (hpow : g ^ n = 1) : g = 1 :=
  htf.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)

private lemma coeff_eq_sum_single {K H : Type} [Field K] [Group H] (b : MonoidAlgebra K H) :
    b = ∑ g ∈ b.coeff.support, MonoidAlgebra.single g (b.coeff g) := by
  ext x
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x ∈ b.coeff.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hgx
      simp [hgx]
    · intro hnot
      exact absurd hx hnot
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hx
    · intro g hg
      have hne : g ≠ x := fun h => hx (h ▸ hg)
      simp [hne]

private lemma support_card_ge_three {K H : Type} [Field K] [Group H]
    (htf : Monoid.IsTorsionFree H) {b : MonoidAlgebra K H}
    (hb : IsIdempotentElem b)
    (haug : (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0)
    (hb0 : b ≠ 0) :
    3 ≤ b.coeff.support.card := by
  have hne0 : b.coeff.support.card ≠ 0 := by
    intro h0
    apply hb0
    ext x
    have hx : x ∉ b.coeff.support := by rw [Finset.card_eq_zero.mp h0]; simp
    exact Finsupp.notMem_support_iff.mp hx
  have hne1 : b.coeff.support.card ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
    have hbg : b = MonoidAlgebra.single g (b.coeff g) := by
      conv_lhs => rw [coeff_eq_sum_single b, hg, Finset.sum_singleton]
    have hcoeff0 : b.coeff g = 0 := by
      change MonoidAlgebra.lift K K H (1 : H →* K) b = 0 at haug
      rw [hbg, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one] at haug
      exact haug
    have hgmem : g ∈ b.coeff.support := by rw [hg]; exact Finset.mem_singleton_self g
    exact Finsupp.mem_support_iff.mp hgmem hcoeff0
  have hne2 : b.coeff.support.card ≠ 2 := by
    intro h2
    obtain ⟨g, h, hgh, hsupp⟩ := Finset.card_eq_two.mp h2
    have hbg_mem : g ∈ b.coeff.support := by rw [hsupp]; simp
    have hbh_mem : h ∈ b.coeff.support := by rw [hsupp]; simp
    let c₁ : K := b.coeff g
    let c₂ : K := b.coeff h
    have hc₁ : c₁ ≠ 0 := Finsupp.mem_support_iff.mp hbg_mem
    have hbeq : b = MonoidAlgebra.single g c₁ + MonoidAlgebra.single h c₂ := by
      conv_lhs => rw [coeff_eq_sum_single b, hsupp, Finset.sum_pair hgh]
    have hsum0 : c₁ + c₂ = 0 := by
      change MonoidAlgebra.lift K K H (1 : H →* K) b = 0 at haug
      rw [hbeq, map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, MonoidHom.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at haug
      exact haug
    have hc₂_eq : c₂ = -c₁ := eq_neg_of_add_eq_zero_right hsum0
    have hsq_eq : b * b =
        MonoidAlgebra.single (g * g) (c₁ * c₁) +
        MonoidAlgebra.single (g * h) (-(c₁ * c₁)) +
        MonoidAlgebra.single (h * g) (-(c₁ * c₁)) +
        MonoidAlgebra.single (h * h) (c₁ * c₁) := by
      conv_lhs => rw [hbeq, hc₂_eq]
      simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_neg, neg_mul, neg_neg]
      abel
    have hcoeff_sq : ∀ x : H, b.coeff x =
        (if g * g = x then c₁ * c₁ else 0) +
        (if g * h = x then -(c₁ * c₁) else 0) +
        (if h * g = x then -(c₁ * c₁) else 0) +
        (if h * h = x then c₁ * c₁ else 0) := by
      intro x
      rw [← hb.eq, hsq_eq]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have hc1sq : c₁ * c₁ ≠ 0 := mul_ne_zero hc₁ hc₁
    have hgg_ne_gh : g * g ≠ g * h := fun e => hgh (mul_left_cancel e)
    have hgg_ne_hg : g * g ≠ h * g := fun e => hgh (mul_right_cancel e)
    have hhh_ne_gh : h * h ≠ g * h := fun e => hgh (mul_right_cancel e).symm
    have hhh_ne_hg : h * h ≠ h * g := fun e => hgh (mul_left_cancel e).symm
    by_cases hgg_hh : g * g = h * h
    · by_cases hgh_hg : g * h = h * g
      · have hinv2 : (g * h⁻¹) ^ 2 = 1 := by
          calc (g * h⁻¹) ^ 2 = g * (h⁻¹ * g) * h⁻¹ := by rw [sq]; group
            _ = g * (g * h⁻¹) * h⁻¹ := by
                have hcomm : h⁻¹ * g = g * h⁻¹ := by
                  have h1 : h * (h⁻¹ * g) * h = h * (g * h⁻¹) * h := by
                    calc h * (h⁻¹ * g) * h = g * h := by group
                      _ = h * g := hgh_hg
                      _ = h * (g * h⁻¹) * h := by group
                  exact mul_left_cancel (mul_right_cancel h1)
                rw [hcomm]
            _ = (g * g) * (h⁻¹ * h⁻¹) := by group
            _ = (h * h) * (h⁻¹ * h⁻¹) := by rw [hgg_hh]
            _ = 1 := by group
        have h1 : g * h⁻¹ = 1 := eq_one_of_pow_eq_one htf (by decide) hinv2
        exact hgh (mul_inv_eq_one.mp h1)
      · have hgh_nz : b.coeff (g * h) ≠ 0 := by
          rw [hcoeff_sq (g * h), if_neg hgg_ne_gh, if_pos rfl, if_neg (Ne.symm hgh_hg),
            if_neg hhh_ne_gh]
          simpa using neg_ne_zero.mpr hc1sq
        have hgh_mem : g * h ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hgh_nz
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hgh_mem
        rcases hgh_mem with h1 | h1
        · have hh1 : h = 1 := mul_left_cancel (h1.trans (mul_one g).symm)
          have hg2 : g ^ 2 = 1 := by rw [sq, hgg_hh, hh1, one_mul]
          exact hgh ((eq_one_of_pow_eq_one htf (by decide) hg2).trans hh1.symm)
        · have hg1 : g = 1 := mul_right_cancel (h1.trans (one_mul h).symm)
          have hh2 : h ^ 2 = 1 := by rw [sq, ← hgg_hh, hg1, one_mul]
          exact hgh (hg1.trans (eq_one_of_pow_eq_one htf (by decide) hh2).symm)
    · have hgg_nz : b.coeff (g * g) ≠ 0 := by
        rw [hcoeff_sq (g * g), if_pos rfl, if_neg hgg_ne_gh.symm, if_neg hgg_ne_hg.symm,
          if_neg (Ne.symm hgg_hh)]
        simpa using hc1sq
      have hhh_nz : b.coeff (h * h) ≠ 0 := by
        rw [hcoeff_sq (h * h), if_neg hgg_hh, if_neg hhh_ne_gh.symm, if_neg hhh_ne_hg.symm,
          if_pos rfl]
        simpa using hc1sq
      have hgg_mem : g * g ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hgg_nz
      have hhh_mem : h * h ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hhh_nz
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hgg_mem hhh_mem
      rcases hgg_mem with hg_eq | hg_eq
      · have hg1 : g = 1 := mul_left_cancel (hg_eq.trans (mul_one g).symm)
        rcases hhh_mem with hh_eq | hh_eq
        · have hh2 : h ^ 2 = 1 := by rw [sq, hh_eq, hg1]
          exact hgh (hg1.trans (eq_one_of_pow_eq_one htf (by decide) hh2).symm)
        · have hh1 : h = 1 := mul_left_cancel (hh_eq.trans (mul_one h).symm)
          exact hgh (hg1.trans hh1.symm)
      · rcases hhh_mem with hh_eq | hh_eq
        · have hg3 : g ^ 3 = 1 := by
            have : g * g * (g * g) = g := by rw [hg_eq, hh_eq]
            have h4 : g * (g * g * g) = g * 1 := by
              calc g * (g * g * g) = g * g * (g * g) := by group
                _ = g := this
                _ = g * 1 := (mul_one g).symm
            have h3 := mul_left_cancel h4
            calc g ^ 3 = g * g * g := by rw [pow_succ, sq]
              _ = 1 := h3
          have hg1 : g = 1 := eq_one_of_pow_eq_one htf (by decide) hg3
          have hh1 : h = 1 := by rw [← hg_eq, hg1, one_mul]
          exact hgh (hg1.trans hh1.symm)
        · have hh1 : h = 1 := mul_left_cancel (hh_eq.trans (mul_one h).symm)
          have hg2 : g ^ 2 = 1 := by rw [sq, hg_eq, hh1]
          exact hgh ((eq_one_of_pow_eq_one htf (by decide) hg2).trans hh1.symm)
  omega


private lemma aug_zero_core (h1 : H1) (h2 : H2) {p : ℕ} {K : Type} [Field K] [Countable K]
    [CharP K p] {G : Type} [Group G] [Group.FG G] (hp : p.Prime) (htf : Monoid.IsTorsionFree G)
    (hnc : ∃ x y : G, x * y ≠ y * x) (hnu : ¬ UniqueProds G)
    (hzd : ¬ NoZeroDivisors (MonoidAlgebra K G)) {b : MonoidAlgebra K G}
    (hb : IsIdempotentElem b)
    (haug : (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K) b = 0)
    (htr : (b.coeff 1) ^ p = b.coeff 1) : b = 0 := by
  by_contra hb0
  have h3 := support_card_ge_three htf hb haug hb0
  rcases Nat.lt_or_ge b.coeff.support.card 4 with hlt | hge
  · exact h1 p K G hp htf hnc hnu hzd b hb haug htr (by omega)
  · exact h2 p K G hp htf hnc hnu hzd b hb haug htr hge

end

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 p K _ _ _ G _ _ hp htf hnc hnu hzd a ha htr _
  let ε := (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K)
  have hε : ε a = 0 ∨ ε a = 1 := by
    have he : ε a * ε a = ε a := by rw [← map_mul, ha.eq]
    rcases mul_eq_zero.mp (show ε a * (ε a - 1) = 0 by rw [mul_sub, he, mul_one, sub_self])
      with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hε with h0 | h1'
  · exact Or.inl (aug_zero_core h1 h2 hp htf hnc hnu hzd ha h0 htr)
  · right
    have hb : IsIdempotentElem (1 - a) := ha.one_sub
    have hbaug : ε (1 - a) = 0 := by rw [map_sub, map_one, h1', sub_self]
    have hcoeff : (1 - a).coeff 1 = 1 - a.coeff 1 := by
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hbtr : ((1 - a).coeff 1) ^ p = (1 - a).coeff 1 := by
      have := Fact.mk hp
      rw [hcoeff, sub_pow_char, one_pow, htr]
    have := aug_zero_core h1 h2 hp htf hnc hnu hzd hb hbaug hbtr
    exact (sub_eq_zero.mp this).symm

end OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1
