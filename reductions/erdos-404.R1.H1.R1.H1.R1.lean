import OMAReductions.R_erdos_404_R1_H1_R1

/-!
Divide the factorials in a window starting at N by N!. The resulting
weights are rising factorials. Their subset sums need only be studied
modulo the jump in valuation, independently of the size of N!.

At each depth choose one window length for all endpoints of that depth.
The two parity classes of offsets have disjoint supports as sets of indices.
A second moment bound on each class makes each set of sums occupy more
than half the residue ring, so their sum fills the ring.
-/

namespace OMA.R_erdos_404_R1_H1_R1_H1_R1

open Finset

private def gain (d L : ℕ) := d + padicValNat 19 (L - 1).factorial

private def offsets (L r : ℕ) := (range L).filter fun i => i % 2 = r

private def collisions {q : ℕ} (T : Finset ℕ) (w : ℕ → ZMod q) : ℕ :=
  let f := fun S : Finset ℕ => ∑ i ∈ S, w i
  ∑ x ∈ T.powerset.image f, ((T.powerset.filter fun S => f S = x).card) ^ 2

private lemma dense {q : ℕ} (T : Finset ℕ) (w : ℕ → ZMod q)
    (h : q * collisions T w < 2 * T.powerset.card ^ 2) :
    q < 2 * (T.powerset.image fun S => ∑ i ∈ S, w i).card := by
  let f := fun S : Finset ℕ => ∑ i ∈ S, w i
  let A := T.powerset.image f
  let c := fun x => (T.powerset.filter fun S => f S = x).card
  have hs : T.powerset.card = ∑ x ∈ A, c x :=
    card_eq_sum_card_fiberwise (f := f) (fun _ hi => mem_image_of_mem f hi)
  have hcs : T.powerset.card ^ 2 ≤ A.card * collisions T w := by
    rw [hs]
    change _ ≤ A.card * ∑ x ∈ A, c x ^ 2
    simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) c
  by_contra! hsmall
  have hle : 2 * A.card ≤ q := hsmall
  have hh := Nat.mul_le_mul_right (collisions T w) hle
  rw [mul_assoc] at hh
  omega

private lemma cover {q : ℕ} [NeZero q] (L : ℕ) (w : ℕ → ZMod q)
    (h : ∀ r : ℕ, r < 2 →
      q * collisions (offsets L r) w < 2 * (offsets L r).powerset.card ^ 2)
    (z : ZMod q) :
    ∃ S ⊆ range L, ∑ i ∈ S, w i = z := by
  let A := fun r => (offsets L r).powerset.image fun S => ∑ i ∈ S, w i
  let B := (A 1).image fun x => z - x
  have hc : B.card = (A 1).card := card_image_of_injOn (by
    intro x _ y _ he
    exact sub_right_injective he)
  have h0 : q < 2 * (A 0).card := dense _ w (h 0 (by decide))
  have h1 : q < 2 * (A 1).card := dense _ w (h 1 (by decide))
  have hn : ¬ Disjoint (A 0) B := by
    intro hd
    have hu := card_le_univ (A 0 ∪ B)
    rw [card_union_of_disjoint hd, ZMod.card] at hu
    omega
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hn
  obtain ⟨y, hy, he⟩ := mem_image.mp hx'
  obtain ⟨S, hS, hs⟩ := mem_image.mp hx
  obtain ⟨T, hT, ht⟩ := mem_image.mp hy
  have hS' := mem_powerset.mp hS
  have hT' := mem_powerset.mp hT
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact zero_ne_one (((mem_filter.mp (hS' hi)).2).symm.trans (mem_filter.mp (hT' hj)).2)
  refine ⟨S ∪ T, union_subset (hS'.trans (filter_subset _ _))
    (hT'.trans (filter_subset _ _)), ?_⟩
  rw [sum_union hd, hs, ht]
  exact eq_sub_iff_add_eq.mp he.symm

private lemma room (d : ℕ) (hd : 2 ≤ d) : 19 + 76 * d < 19 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih => rw [pow_succ]; omega

private lemma lift_sums (N g L : ℕ)
    (h : ∀ z : ZMod (19 ^ g), ∃ S ⊆ range L,
      ∑ i ∈ S, (((N + 1).ascFactorial i : ℕ) : ZMod (19 ^ g)) = z) :
    ∀ y : ℤ, ∃ S ⊆ Ico N (N + L),
      (19 : ℤ) ^ (padicValNat 19 N.factorial + g) ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (19 : ℤ) ^ padicValNat 19 N.factorial * y := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let v := padicValNat 19 N.factorial
  obtain ⟨u, hu⟩ : 19 ^ v ∣ N.factorial := pow_padicValNat_dvd
  have hnd : ¬ 19 ∣ u := by
    intro hdiv
    apply pow_succ_padicValNat_not_dvd (p := 19) (Nat.factorial_ne_zero N)
    change 19 ^ (v + 1) ∣ N.factorial
    rw [hu, pow_succ]
    exact Nat.mul_dvd_mul_left _ hdiv
  have hunit : IsUnit (u : ZMod (19 ^ g)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr hnd).symm.pow_right g)
  obtain ⟨a, ha⟩ := hunit.exists_right_inv
  intro y
  obtain ⟨S, hS, hs⟩ := h (a * y)
  refine ⟨S.image (fun i => N + i), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_range.mp (hS hi)) _⟩
  have hu' : (N.factorial : ℤ) = (19 : ℤ) ^ v * u := by exact_mod_cast hu
  have he : (∑ i ∈ S.image (fun i => N + i), (i.factorial : ℤ)) =
      (19 : ℤ) ^ v * ((u : ℤ) * ∑ i ∈ S, ((N + 1).ascFactorial i : ℤ)) := by
    rw [sum_image (by intro i _ j _ hij; exact Nat.add_left_cancel hij),
      ← mul_assoc, ← hu', mul_sum]
    apply sum_congr rfl
    intro i _
    exact_mod_cast (Nat.factorial_mul_ascFactorial N i).symm
  change (19 : ℤ) ^ (v + g) ∣ _ - (19 : ℤ) ^ v * y
  rw [he, ← mul_sub, pow_add]
  apply mul_dvd_mul_left
  have hz : ((19 ^ g : ℕ) : ℤ) ∣
      (u : ℤ) * (∑ i ∈ S, ((N + 1).ascFactorial i : ℤ)) - y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hs, ← mul_assoc, ha, one_mul, sub_self]
  simpa using hz

/-- Valuation gain in a short window ending at a multiple of a prime power. -/
def H1 : Prop :=
  ∀ p E L : ℕ, p.Prime → 0 < E → 0 < L → L < p ^ padicValNat p E →
    padicValNat p E.factorial = padicValNat p (E - L).factorial +
      (padicValNat p E + padicValNat p (L - 1).factorial)

/-- A finite collision estimate at each depth. The parameter b represents
the endpoint divided by the prime power. The length may depend on depth
to avoid a large valuation jump near the start of the window. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ L : ℕ, 0 < L ∧ 19 ∣ L ∧ L ≤ 76 * d ∧
    ∀ b : ZMod (19 ^ gain d L), ∀ r : ℕ, r < 2 →
      let w := fun i : ℕ => ∏ j ∈ range i, (19 ^ d * b - L + 1 + j)
      let T := offsets L r
      19 ^ gain d L * collisions T w < 2 * T.powerset.card ^ 2

theorem main : H1 → H2 → OMA.R_erdos_404_R1_H1_R1.H1 := by
  intro jump energy
  have hp : Nat.Prime 19 := by decide
  have : Fact (Nat.Prime 19) := ⟨hp⟩
  refine ⟨19, hp, 4, 19, by decide, dvd_refl _, by decide, ?_⟩
  intro E hE hdvd
  let d := padicValNat 19 E
  have hd : 2 ≤ d := (padicValNat_dvd_iff_le (by omega : E ≠ 0)).mp hdvd
  obtain ⟨L, hL, hl, hb, hc⟩ := energy d hd
  have hroom := room d hd
  have hpow : 19 ^ d ∣ E := pow_padicValNat_dvd
  have hle := Nat.le_of_dvd (by omega : 0 < E) hpow
  let N := E - L
  have hNL : N + L = E := Nat.sub_add_cancel (by omega)
  have hn : 19 ∣ N := Nat.dvd_sub (dvd_trans (by decide : 19 ∣ 19 ^ 2) hdvd) hl
  refine ⟨N, by omega, by omega, hn, ?_, ?_⟩
  · change E ≤ N + 4 * 19 * d
    omega
  have hv : padicValNat 19 E.factorial = padicValNat 19 N.factorial + gain d L :=
    jump 19 E L hp (by omega) hL (show L < 19 ^ d by omega)
  rw [hv, ← hNL]
  apply lift_sums N (gain d L) L
  obtain ⟨b, he⟩ := hpow
  have heq : (19 : ZMod (19 ^ gain d L)) ^ d * b - L = N := by
    have hh : (19 : ZMod (19 ^ gain d L)) ^ d * b = (N : ZMod (19 ^ gain d L)) + L := by
      exact_mod_cast congrArg (fun x : ℕ => (x : ZMod (19 ^ gain d L))) (he.symm.trans hNL.symm)
    rw [hh, add_sub_cancel_right]
  intro z
  apply cover L _ _ z
  intro r hr
  have hh := hc b r hr
  dsimp only at hh
  simp only [heq] at hh
  simpa only [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hh

end OMA.R_erdos_404_R1_H1_R1_H1_R1
