import OMAReductions.R_wp_lander_s_conjecture_R1
import Mathlib

/-!
Write X for the sum of the elements of D over the field of p elements,
and Y for the sum of their inverses. The difference equations give X Y = 0.
For a cyclic Sylow subgroup, X^p is nonzero. Indeed, vanishing would
make every occupied fiber of the pth power map full, giving D a period.

Let q be the order of the Sylow subgroup. If a positive iterate of the
pth power map acts by inversion on the qth powers, it exchanges X^q
and Y^q. Their product is zero, so both vanish. This rules out q = p
in this case and leaves a lifting question for larger cyclic subgroups.
-/

namespace OMA.R_wp_lander_s_conjecture_R1_H2_R2

open OMA.S_wp_lander_s_conjecture

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {p m : ℕ} {D : Finset G}

private lemma fiber_bound (hp : p.Prime) (P : Sylow p G)
    (hc : IsCyclic (P : Subgroup G)) (a : G) :
    (Finset.univ.filter fun b : G => b ^ p = a ^ p).card ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Subgroup G := P
  let : Fintype S := Fintype.ofFinite S
  let f : G → S := fun b => ⟨(b / a) ^ S.index, S.pow_index_mem _⟩
  have cop : p.Coprime S.index := hp.coprime_iff_not_dvd.mpr P.not_dvd_index
  have bound : (Finset.univ.filter fun x : S => x ^ p = 1).card ≤ p :=
    IsCyclic.card_pow_eq_one_le hp.pos
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) bound
  · intro b hb
    have h := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    change ((b / a) ^ S.index) ^ p = 1
    rw [← pow_mul, mul_comm, pow_mul, div_pow, h, div_self', one_pow]
  · intro b hb c hc' he
    have hbc : b ^ p = c ^ p :=
      (Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hc').2.symm
    have hi : (b / a) ^ S.index = (c / a) ^ S.index := congrArg Subtype.val he
    rw [div_pow, div_pow] at hi
    have hi' := div_left_inj.mp hi
    apply div_eq_one.mp
    apply (pow_eq_one_iff_of_coprime cop).mp
    rw [div_pow, div_pow, hi', hbc, div_self', div_self']
    exact ⟨rfl, rfl⟩

omit [Fintype G] in
private lemma count_coeff {ι : Type} (s : Finset ι) (f : ι → G) (g : G) :
    (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G (f a)).coeff g =
      ((s.filter fun a => f a = g).card : ZMod p) := by
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_boole _ _

omit [Fintype G] [DecidableEq G] in
private lemma powering [Fact p.Prime] (s : Finset G) (f : G → G) (i : ℕ) :
    (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G (f a)) ^ (p ^ i) =
      ∑ a ∈ s, MonoidAlgebra.of (ZMod p) G ((f a) ^ (p ^ i)) := by
  have : CharP (MonoidAlgebra (ZMod p) G) p := by
    constructor
    intro n
    let f : ZMod p →+* MonoidAlgebra (ZMod p) G := MonoidAlgebra.singleOneRingHom
    rw [← map_natCast f, ← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have he := congrArg (fun v : MonoidAlgebra (ZMod p) G => v.coeff 1) h
      change (MonoidAlgebra.single (1 : G) (n : ZMod p)).coeff 1 = 0 at he
      simpa [MonoidAlgebra.coeff_single] using he
    · intro h
      rw [h, map_zero]
  rw [← iterateFrobenius_def, map_sum]
  simp only [iterateFrobenius_def, map_pow]

omit [Fintype G] in
private lemma product_zero (hD : IsDifferenceSet D m) (hk : p ∣ D.card) (hm : p ∣ m) :
    (∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a) *
      (∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a⁻¹) = 0 := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [← map_mul]
  apply MonoidAlgebra.ext
  ext g
  rw [count_coeff]
  change _ = (0 : ZMod p)
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  by_cases hg : g = 1
  · subst g
    suffices h : ((D ×ˢ D).filter fun x => x.1 * x.2⁻¹ = 1).card = D.card by
      rw [h]
      exact hk
    symm
    refine Finset.card_bij (fun a _ => (a, a)) ?_ ?_ ?_
    · intro a ha
      simp [ha]
    · intro a _ b _ he
      exact congrArg Prod.fst he
    · rintro ⟨a, b⟩ hab
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hab
      exact ⟨a, (Finset.mem_product.mp h).1, Prod.ext rfl (mul_inv_eq_one.mp e)⟩
  · exact (hD g hg).symm ▸ hm

private lemma power_ne_zero (hp : p.Prime) (hv : p ∣ Fintype.card G)
    (P : Sylow p G) (hc : IsCyclic (P : Subgroup G))
    (hD : IsDifferenceSet D m) (hlt : m < D.card) :
    (∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a) ^ p ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hz
  have he := powering (p := p) D (fun a => a) 1
  rw [pow_one, hz] at he
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hv
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hg
    exact hp.ne_one hg.symm
  have gp : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
  have stable (a : G) (ha : a ∈ D) : g * a ∈ D := by
    let T := D.filter fun b => b ^ p = a ^ p
    let U := Finset.univ.filter fun b : G => b ^ p = a ^ p
    have ht : 0 < T.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have hdvd : p ∣ T.card := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← count_coeff D (fun b => b ^ p) (a ^ p), ← he]
      rfl
    have sub : T ⊆ U := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    have eq : T = U := Finset.eq_of_subset_of_card_le sub
      ((fiber_bound hp P hc a).trans (Nat.le_of_dvd ht hdvd))
    have hmem : g * a ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [mul_pow, gp, one_mul]⟩
    rw [← eq] at hmem
    exact (Finset.mem_filter.mp hmem).1
  apply hlt.not_ge
  rw [← hD g hg1]
  refine Finset.card_le_card_of_injOn (fun a => (g * a, a)) ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨stable a ha, ha⟩,
      mul_inv_cancel_right g a⟩
  · intro a _ b _ heq
    exact congrArg Prod.snd heq

omit [Fintype G] [DecidableEq G] in
private lemma exchange [Fact p.Prime] (i j : ℕ)
    (hinv : ∀ x : G, (x ^ (p ^ i)) ^ (p ^ j) = (x ^ (p ^ i))⁻¹)
    (s : Finset G) (f : G → G) :
    ((∑ a ∈ s, MonoidAlgebra.of (ZMod p) G (f a)) ^ (p ^ i)) ^ (p ^ j) =
      (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G ((f a)⁻¹)) ^ (p ^ i) := by
  rw [powering, powering, powering]
  exact Finset.sum_congr rfl fun a _ => congrArg (MonoidAlgebra.of (ZMod p) G)
    ((hinv (f a)).trans (inv_pow _ _).symm)

omit [Fintype G] [DecidableEq G] in
private lemma projected_zero (hp : p.Prime) (i j : ℕ) (hj : 0 < j)
    (hinv : ∀ x : G, (x ^ (p ^ i)) ^ (p ^ j) = (x ^ (p ^ i))⁻¹)
    (s : Finset G)
    (hz : (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G a) *
      (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G a⁻¹) = 0) :
    (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G a) ^ (p ^ i) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let x := (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G a) ^ (p ^ i)
  let y := (∑ a ∈ s, MonoidAlgebra.of (ZMod p) G a⁻¹) ^ (p ^ i)
  have hxy : x * y = 0 := by
    unfold x y
    rw [← mul_pow, hz, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hx : x ^ (p ^ j) = y := exchange i j hinv s (fun a => a)
  have hy : y ^ (p ^ j) = x := by
    simpa only [inv_inv] using exchange i j hinv s (fun a => a⁻¹)
  have htwo : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow hj.ne' p)
  have hyy : y ^ 2 = 0 := by
    rw [sq]
    calc
      y * y = x ^ (p ^ j) * y := by rw [hx]
      _ = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j hp.ne_zero)
        rw [hk, pow_succ, mul_assoc, hxy, mul_zero]
  exact hy.symm.trans (pow_eq_zero_of_le htwo hyy)

end

/-- Lifting from the full Sylow projection to the order-p projection.
Only the modular annihilation equation is needed as input here. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (p : ℕ), p.Prime →
    ∀ P : Sylow p G, IsCyclic (P : Subgroup G) →
    let q := Nat.card (P : Subgroup G)
    p < q →
    (∃ j : ℕ, 0 < j ∧ ∀ a : G, (a ^ q) ^ (p ^ j) = (a ^ q)⁻¹) →
    ∀ D : Finset G,
    let X := ∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a
    let Y := ∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a⁻¹
    X * Y = 0 → X ^ q = 0 → X ^ p = 0

/-- The remaining difference sets have no positive power of p acting
by inversion on the prime-to-p component of the group. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (m p : ℕ),
    Odd (Fintype.card G) → Odd p → IsDifferenceSet D m → 0 < m →
    m < D.card → 2 * D.card ≤ Fintype.card G →
    p.Prime → p ∣ Fintype.card G → p ∣ D.card → p ∣ m →
    4 * p ≤ Fintype.card G →
    ∀ P : Sylow p G, IsCyclic (P : Subgroup G) →
    let q := Nat.card (P : Subgroup G)
    (∀ j : ℕ, 0 < j → ∃ a : G, (a ^ q) ^ (p ^ j) ≠ (a ^ q)⁻¹) →
    let X := ∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a
    let Y := ∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a⁻¹
    X * Y = 0 → X ^ p ≠ 0 → False

theorem main : H1 → H2 → OMA.R_wp_lander_s_conjecture_R1.H2 := by
  intro lift residual G _ _ _ D m p ho hop hD hm hlt hsize hp hv hk hpm hlarge P hc
  have : Fact p.Prime := ⟨hp⟩
  let q := Nat.card (P : Subgroup G)
  have hz := product_zero hD hk hpm
  have hn := power_ne_zero hp hv P hc hD hlt
  by_cases h : ∃ j : ℕ, 0 < j ∧ ∀ a : G, (a ^ q) ^ (p ^ j) = (a ^ q)⁻¹
  · obtain ⟨j, hj, hinv⟩ := h
    obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hq : q = p ^ i := hi
    have hzero : (∑ a ∈ D, MonoidAlgebra.of (ZMod p) G a) ^ q = 0 := by
      rw [hq] at hinv ⊢
      exact projected_zero hp i j hj hinv D hz
    apply hn
    rcases lt_or_ge p q with hbig | hsmall
    · exact lift G p hp P hc hbig ⟨j, hj, hinv⟩ D hz hzero
    · exact pow_eq_zero_of_le hsmall hzero
  · push Not at h
    exact residual G D m p ho hop hD hm hlt hsize hp hv hk hpm hlarge P hc h hz hn

end OMA.R_wp_lander_s_conjecture_R1_H2_R2
