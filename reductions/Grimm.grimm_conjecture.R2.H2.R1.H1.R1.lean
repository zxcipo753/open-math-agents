import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1
import Mathlib

/-!
Three numbers supported on the same two primes have opposite exponent
orders in an interval of ratio less than two. Write them in exponent
order as hBD, hAD, hAC. Each of A,B,C,D is at least n/w, where w is
the interval width. The determinant BC - AD is divisible by
min(A,C) min(B,D). In a short interval this forces it to vanish,
leaving only scaled squares and their geometric mean.
-/

namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1

private lemma small_factor {n w x y d : ℕ}
    (hx : n ≤ x ∧ x ≤ n + w) (hy : n ≤ y ∧ y ≤ n + w)
    (hne : x ≠ y) (hdx : d ∣ x) (hdy : d ∣ y) : d ≤ w := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub hdy hdx)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub hdx hdy)
    omega

private lemma spread {n w u v d : ℕ} (hu : n ≤ d * u ∧ d * u ≤ n + w)
    (hv : n ≤ d * v ∧ d * v ≤ n + w) (hne : d * u ≠ d * v) :
    n ≤ w * u ∧ n ≤ w * v := by
  have hd := small_factor hu hv hne (dvd_mul_right d u) (dvd_mul_right d v)
  exact ⟨hu.1.trans (Nat.mul_le_mul_right _ hd), hv.1.trans (Nat.mul_le_mul_right _ hd)⟩

private lemma narrow {n w : ℕ} (hw : 2 ≤ w) (h : 3 * w ^ 3 ≤ n ^ 2) : w < n := by
  have hsq : w ^ 2 < 3 * w ^ 3 := by nlinarith [Nat.mul_le_mul_left (w ^ 2) hw]
  by_contra! hle
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2))) (hsq.trans_le h)

private lemma det_bound {n w x y z t : ℕ} (hw : 2 ≤ w) (hw' : w < n)
    (hx : n ≤ x ∧ x ≤ n+w) (hy : n ≤ y ∧ y ≤ n+w) (hz : n ≤ z ∧ z ≤ n+w)
    (ht : x*z = y*t) : t < y + 3*w ∧ y < t + 3*w := by
  have hpos : 0 < w := by omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := y)
    calc
      y*t = x*z := ht.symm
      _ ≤ (y+w)*(y+w) := Nat.mul_le_mul (by omega) (by omega)
      _ < y*(y+3*w) := by nlinarith [Nat.mul_lt_mul_of_pos_right (show w < y by omega) hpos]
  · apply Nat.lt_of_mul_lt_mul_left (a := y)
    calc
      y*y ≤ (x+w)*y := Nat.mul_le_mul_right _ (by omega)
      _ = x*y + w*y := by ring
      _ ≤ x*(z+w) + w*y := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ < y*(t+3*w) := by
        nlinarith [Nat.mul_lt_mul_of_pos_right (show x < 2*y by omega) hpos]

private lemma min_power_dvd (p i j : ℕ) (hp : 0 < p) :
    min (p^i) (p^j) ∣ p^i ∧ min (p^i) (p^j) ∣ p^j := by
  rcases le_total i j with h | h
  · rw [min_eq_left (Nat.pow_le_pow_right (by omega) h)]
    exact ⟨dvd_refl _, Nat.pow_dvd_pow _ h⟩
  · rw [min_eq_right (Nat.pow_le_pow_right (by omega) h)]
    exact ⟨Nat.pow_dvd_pow _ h, dvd_refl _⟩

private lemma det_zero {n w h A B C D : ℕ} (hw : 2 ≤ w)
    (hs : 3*w^3 ≤ n^2) (hh : 0 < h)
    (hac : min A C ∣ A ∧ min A C ∣ C) (hbd : min B D ∣ B ∧ min B D ∣ D)
    (hx : n ≤ h*B*D ∧ h*B*D ≤ n+w) (hy : n ≤ h*A*D ∧ h*A*D ≤ n+w)
    (hz : n ≤ h*A*C ∧ h*A*C ≤ n+w)
    (hxy : h*B*D ≠ h*A*D) (hyz : h*A*D ≠ h*A*C) : C*B = A*D := by
  have hw' := narrow hw hs
  have hb := det_bound (t := h*C*B) hw hw' hx hy hz (by ring)
  have hd := spread hy hz hyz
  rw [mul_right_comm h B D] at hx hxy
  rw [mul_right_comm h A D] at hy hxy
  have ha := spread hx hy hxy
  let m := min A C * min B D
  have hm : 3*w ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < w^2 by positivity)
    calc
      3*w*w^2 = 3*w^3 := by ring
      _ ≤ n^2 := hs
      _ = n*n := by ring
      _ ≤ (w*min A C)*(w*min B D) := by
        apply Nat.mul_le_mul
        · rcases le_total A C with hle | hle
          · rw [min_eq_left hle]; exact ha.2
          · rw [min_eq_right hle]; exact hd.2
        · rcases le_total B D with hle | hle
          · rw [min_eq_left hle]; exact ha.1
          · rw [min_eq_right hle]; exact hd.1
      _ = m*w^2 := by unfold m; ring
  have ht : m ∣ h*C*B := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hac.2 hbd.1) _
  have hu : m ∣ h*A*D := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hac.1 hbd.2) _
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [← mul_assoc, ← mul_assoc]
  rcases lt_trichotomy (h*C*B) (h*A*D) with hlt | heq | hgt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hu ht)
    omega
  · exact heq
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub ht hu)
    omega

private lemma squares (hg :
    ∀ p q r s a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
      let h := p ^ r * q ^ s
      let L := h * (min (p ^ a) (q ^ b)) ^ 2
      let U := h * (max (p ^ a) (q ^ b)) ^ 2
      8 ≤ L → L < U → 3 * (U - L) ^ 3 ≤ L ^ 2 →
      ∃ l : ℕ, l.Prime ∧ L ≤ l ∧ l ≤ U) {n w p q r s a b c d : ℕ}
    (hn : 8 ≤ n) (hw : 2 ≤ w) (hs : 3*w^3 ≤ n^2)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hx : n ≤ p^r*q^s*q^b*q^d ∧ p^r*q^s*q^b*q^d ≤ n+w)
    (hy : n ≤ p^r*q^s*p^a*q^d ∧ p^r*q^s*p^a*q^d ≤ n+w)
    (hz : n ≤ p^r*q^s*p^a*p^c ∧ p^r*q^s*p^a*p^c ≤ n+w)
    (hxy : p^r*q^s*q^b*q^d ≠ p^r*q^s*p^a*q^d)
    (hyz : p^r*q^s*p^a*q^d ≠ p^r*q^s*p^a*p^c)
    (hxz : p^r*q^s*q^b*q^d ≠ p^r*q^s*p^a*p^c) :
    ∃ l : ℕ, l.Prime ∧ n ≤ l ∧ l ≤ n+w := by
  have he := det_zero hw hs (Nat.mul_pos (pow_pos hp.pos r) (pow_pos hq.pos s))
    (min_power_dvd p a c hp.pos) (min_power_dvd q b d hq.pos) hx hy hz hxy hyz
  have hca : p^c = p^a := by
    apply Nat.dvd_antisymm
    · apply (Nat.coprime_pow_primes c d hp hq hne).dvd_of_dvd_mul_right
      rw [← he]
      exact dvd_mul_right _ _
    · apply (Nat.coprime_pow_primes a b hp hq hne).dvd_of_dvd_mul_right
      rw [he]
      exact dvd_mul_right _ _
  rw [hca] at he
  have hdb := (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) he).symm
  rw [hdb, mul_assoc _ (q^b), ← pow_two] at hx hxz
  rw [hca, mul_assoc _ (p^a), ← pow_two] at hz hxz
  let L := p^r*q^s*(min (p^a) (q^b))^2
  let U := p^r*q^s*(max (p^a) (q^b))^2
  have hLU : n ≤ L ∧ L < U ∧ U ≤ n+w := by
    dsimp [L, U]
    rcases le_total (p^a) (q^b) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨hz.1, lt_of_le_of_ne (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) hxz.symm, hx.2⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨hx.1, lt_of_le_of_ne (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) hxz, hz.2⟩
  have hs' : 3*(U-L)^3 ≤ L^2 :=
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show U-L ≤ w by omega) 3)).trans
      (hs.trans (Nat.pow_le_pow_left hLU.1 2))
  obtain ⟨l, hl, hlL, hlU⟩ := hg p q r s a b hp hq hne ha hb (hn.trans hLU.1) hLU.2.1 hs'
  exact ⟨l, hl, hLU.1.trans hlL, hlU.trans hLU.2.2⟩

private lemma ordered_three {ι : Type} [DecidableEq ι] {T : Finset ι} (hc : T.card = 3)
    (f : ι → ℕ) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ f i ≤ f j ∧ f j ≤ f k := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T f (Finset.card_pos.mp (by omega))
  obtain ⟨j, k, hjk, he⟩ := Finset.card_eq_two.mp
    (show (T.erase i).card = 2 by rw [Finset.card_erase_of_mem hi, hc])
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp (show j ∈ T.erase i by simp [he])
  obtain ⟨hki,hk⟩ := Finset.mem_erase.mp (show k ∈ T.erase i by simp [he])
  rcases le_total (f j) (f k) with h | h
  · exact ⟨i, hi, j, hj, k, hk, hji.symm, hjk, hki.symm, hmin j hj, h⟩
  · exact ⟨i, hi, k, hk, j, hj, hki.symm, hjk.symm, hji.symm, hmin k hk, h⟩

private lemma expand_two {x p q : ℕ} (hx : x ≠ 0) (hne : p ≠ q)
    (hs : x.primeFactors ⊆ ({p,q} : Finset ℕ)) :
    x = p ^ x.factorization p * q ^ x.factorization q := by
  calc
    x = ∏ r ∈ x.primeFactors, r ^ x.factorization r :=
      Nat.prod_primeFactors_pow_factorization hx
    _ = ∏ r ∈ ({p,q} : Finset ℕ), r ^ x.factorization r := by
      apply Finset.prod_subset hs
      intro r _ hr
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hr
      rw [hr, pow_zero]
    _ = _ := by simp [hne]

private lemma opposite {n w p q a b c d : ℕ}
    (hw : w < n) (hx : n ≤ p^a*q^b ∧ p^a*q^b ≤ n+w)
    (hy : n ≤ p^c*q^d ∧ p^c*q^d ≤ n+w) (hne : p^a*q^b ≠ p^c*q^d)
    (hac : a ≤ c) : a < c ∧ d < b := by
  have hdb : d < b := by
    by_contra! h
    exact hne.symm (Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (mul_dvd_mul (Nat.pow_dvd_pow p hac) (Nat.pow_dvd_pow q h)) (by omega))
  refine ⟨?_, hdb⟩
  by_contra! h
  exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (mul_dvd_mul (Nat.pow_dvd_pow p h) (Nat.pow_dvd_pow q hdb.le)) (by omega))

private lemma short_interval (hg :
    ∀ p q r s a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
      let h := p ^ r * q ^ s
      let L := h * (min (p ^ a) (q ^ b)) ^ 2
      let U := h * (max (p ^ a) (q ^ b)) ^ 2
      8 ≤ L → L < U → 3 * (U - L) ^ 3 ≤ L ^ 2 →
      ∃ l : ℕ, l.Prime ∧ L ≤ l ∧ l ≤ U) {n w p q r s u v t z : ℕ}
    (hn : 8 ≤ n) (hw : 2 ≤ w) (hs : 3*w^3 ≤ n^2)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hx : n ≤ p^r*q^z ∧ p^r*q^z ≤ n+w)
    (hy : n ≤ p^u*q^v ∧ p^u*q^v ≤ n+w)
    (hz : n ≤ p^t*q^s ∧ p^t*q^s ≤ n+w)
    (hxy : p^r*q^z ≠ p^u*q^v) (hyz : p^u*q^v ≠ p^t*q^s) (hxz : p^r*q^z ≠ p^t*q^s)
    (hru : r ≤ u) (hut : u ≤ t) : ∃ l : ℕ, l.Prime ∧ n ≤ l ∧ l ≤ n+w := by
  obtain ⟨hru', hvz⟩ := opposite (narrow hw hs) hx hy hxy hru
  obtain ⟨_, hsv⟩ := opposite (narrow hw hs) hy hz hyz hut
  have ex : p^r*q^z = p^r*q^s*q^(z-v)*q^(v-s) := by
    rw [mul_assoc (p^r*q^s), ← pow_add, mul_assoc, ← pow_add]
    congr 2
    omega
  have ey : p^u*q^v = p^r*q^s*p^(u-r)*q^(v-s) := by
    rw [mul_right_comm (p^r) (q^s), ← pow_add, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hru, Nat.add_sub_of_le hsv.le]
  have ez : p^t*q^s = p^r*q^s*p^(u-r)*p^(t-u) := by
    rw [mul_right_comm (p^r) (q^s), ← pow_add, mul_right_comm _ (q^s), ← pow_add,
      Nat.add_sub_of_le hru, Nat.add_sub_of_le hut]
  rw [ex] at hx hxy hxz
  rw [ey] at hy hxy hyz
  rw [ez] at hz hxz hyz
  exact squares hg hn hw hs hp hq hne (Nat.sub_pos_of_lt hru') (Nat.sub_pos_of_lt hvz)
    hx hy hz hxy hyz hxz

/-- A prime in intervals of width above the cubic threshold. -/
def H1 : Prop :=
  ∀ n w : ℕ, 8 ≤ n → 2 ≤ w → n ^ 2 < 3 * w ^ 3 →
    ∃ l : ℕ, l.Prime ∧ n ≤ l ∧ l ≤ n + w

/-- Short intervals between two prime-power squares with a common scale
supported on those same primes. -/
def H2 : Prop :=
  ∀ p q r s a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    let h := p ^ r * q ^ s
    let L := h * (min (p ^ a) (q ^ b)) ^ 2
    let U := h * (max (p ^ a) (q ^ b)) ^ 2
    8 ≤ L → L < U → 3 * (U - L) ^ 3 ≤ L ^ 2 →
    ∃ l : ℕ, l.Prime ∧ L ≤ l ∧ l ≤ U

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2_H2_R1.H1 := by
  intro hgaps hg n k T hn hk hcomp hc _ _ _ htwo
  let w := k - 1
  have hw : 2 ≤ w := by unfold w; omega
  have noPrime : ¬ ∃ l : ℕ, l.Prime ∧ n ≤ l ∧ l ≤ n+w := by
    rintro ⟨l, hl, hlo, hhi⟩
    have hidx : l - n < k := by unfold w at hhi; omega
    have hbad := (hcomp ⟨l-n, hidx⟩).2
    change ¬ (n + (l-n)).Prime at hbad
    rw [Nat.add_sub_of_le hlo] at hbad
    exact hbad hl
  apply noPrime
  by_cases hs : 3*w^3 ≤ n^2
  · obtain ⟨p,q,hne,he⟩ := Finset.card_eq_two.mp htwo
    have prime (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) : r.Prime := by
      rw [← he] at hr
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
      exact Nat.prime_of_mem_primeFactors hi
    let f (i : Fin k) := (n + i.val).factorization p
    let g (i : Fin k) := (n + i.val).factorization q
    have val (i : Fin k) (hi : i ∈ T) : p^(f i)*q^(g i) = n + i.val := by
      apply Eq.symm
      apply expand_two (by omega) hne
      rw [← he]
      exact fun _ hr => Finset.mem_biUnion.mpr ⟨i, hi, hr⟩
    have inside (i : Fin k) (hi : i ∈ T) :
        n ≤ p^(f i)*q^(g i) ∧ p^(f i)*q^(g i) ≤ n+w := by
      rw [val i hi]
      unfold w
      omega
    have diff (i j : Fin k) (hi : i ∈ T) (hj : j ∈ T) (h : i ≠ j) :
        p^(f i)*q^(g i) ≠ p^(f j)*q^(g j) := by
      rw [val i hi, val j hj]
      exact fun heq => h (Fin.ext (Nat.add_left_cancel heq))
    obtain ⟨i,hi,j,hj,l,hl,hij,hjl,hil,h₁,h₂⟩ := ordered_three hc f
    exact short_interval hg hn hw hs (prime p (by simp)) (prime q (by simp)) hne
      (inside i hi) (inside j hj) (inside l hl)
      (diff i j hi hj hij) (diff j l hj hl hjl) (diff i l hi hl hil) h₁ h₂
  · exact hgaps n w hn hw (lt_of_not_ge hs)

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1

