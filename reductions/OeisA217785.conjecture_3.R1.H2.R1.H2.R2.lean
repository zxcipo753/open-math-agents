import OMAReductions.R_OeisA217785_conjecture_3_R1_H2_R1

/-!
# A homogeneous evaluation sieve for factors of the arithmetic progression polynomial

Write y = n+1. At (y+1,y) the homogeneous polynomial takes the value y^(n+2).
Reduction modulo y recovers the leading coefficient of each homogeneous factor.
Coprimality therefore allocates the entire power of each prime to a single factor.
Reduction modulo y+1 gives a second restriction, now from the constant term.
-/

open Polynomial OeisA217785 Finset PolyDisk

namespace OMA.R_OeisA217785_conjecture_3_R1_H2_R1_H2_R2

private lemma telescope (y : ℤ) (n : ℕ) :
    (∑ i ∈ range (n+1), ((i:ℤ)+1) * y^(n-i) * (y+1)^i) =
      y^(n+2) + ((n:ℤ)+1-y)*(y+1)^(n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ]
    have step : (∑ i ∈ range (n+1), ((i:ℤ)+1) * y^(n+1-i) * (y+1)^i) =
        y * (∑ i ∈ range (n+1), ((i:ℤ)+1) * y^(n-i) * (y+1)^i) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, pow_succ]
      ring
    rw [step, ih, Nat.sub_self, pow_zero, show n+1+2 = n+2+1 by omega,
      pow_succ y (n+2), pow_succ (y+1) (n+1)]
    push_cast
    ring

private lemma value (n : ℕ) :
    eval ((n:ℤ)+2) ((polyS n).scaleRoots ((n:ℤ)+1)) = ((n:ℤ)+1)^(n+2) := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, degreeS]
  simp_rw [coeff_scaleRoots, degreeS]
  have h := telescope ((n:ℤ)+1) n
  rw [sub_self, zero_mul, add_zero, show (n:ℤ)+1+1 = n+2 by ring] at h
  refine Eq.trans (sum_congr rfl fun i hi => ?_) h
  rw [coeffs, if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

private lemma lead_residue (p : ℤ[X]) (y : ℤ) :
    eval (y+1) (p.scaleRoots y) ≡ p.leadingCoeff [ZMOD y] := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, sum_range_succ]
  have hz : (∑ i ∈ range p.natDegree, (p.scaleRoots y).coeff i * (y+1)^i) ≡ 0 [ZMOD y] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun i hi => ?_
    rw [coeff_scaleRoots]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow_self _ (Nat.sub_pos_of_lt (mem_range.mp hi)).ne') _) _
  have h1 : y+1 ≡ 1 [ZMOD y] := Int.modEq_iff_dvd.mpr (by ring_nf; simp)
  rw [coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one]
  simpa only [one_pow, mul_one, zero_add, leadingCoeff] using
    hz.add ((Int.ModEq.refl (p.coeff p.natDegree)).mul (h1.pow p.natDegree))

private lemma alloc {a b u v : ℤ} {m : ℕ} (hc : IsCoprime a b)
    (hu : u ≡ a [ZMOD a*b]) (hv : v ≡ b [ZMOD a*b]) (h : u*v = (a*b)^m) :
    u.natAbs = a.natAbs^m := by
  have c : IsCoprime b u := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hu.symm
    rw [show u = a + b*(a*k) by linear_combination hk]
    exact hc.symm.add_mul_left_right _
  have d : IsCoprime a v := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hv.symm
    rw [show v = b + a*(b*k) by linear_combination hk]
    exact hc.add_mul_left_right _
  rw [mul_pow] at h
  rw [← Int.natAbs_pow, ← Int.associated_iff_natAbs]
  exact associated_of_dvd_dvd
    (c.symm.pow_right.dvd_of_dvd_mul_right (h ▸ dvd_mul_right u v : u ∣ a^m*b^m))
    (d.pow_left.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right (a^m) (b^m) : a^m ∣ u*v))

private lemma constant_residue (p : ℤ[X]) (y : ℤ) (hc : IsUnit (p.coeff 0)) :
    (eval (y+1) (p.scaleRoots y))^2 ≡ 1 [ZMOD y+1] := by
  have h : eval (y+1) (p.scaleRoots y) ≡ p.coeff 0 * y^p.natDegree [ZMOD y+1] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    simpa only [eval_X, eval_sub, eval_C, coeff_scaleRoots, Nat.sub_zero] using
      (eval_dvd (x := y+1) (X_dvd_sub_C (p := p.scaleRoots y)))
  have hy : y ≡ -1 [ZMOD y+1] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hu : (p.coeff 0)^2 = 1 := by
    rcases Int.isUnit_iff.mp hc with e | e <;> rw [e] <;> norm_num
  have hr := (h.trans ((hy.pow p.natDegree).mul_left (p.coeff 0))).pow 2
  rwa [mul_pow, hu, one_mul, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow] at hr

private lemma square_abs (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 :=
  Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast _)

private lemma sieve {n : ℕ} {p q : ℤ[X]} (hp : 2 ≤ p.natDegree) (hq : 2 ≤ q.natDegree)
    (hc : IsCoprime p.leadingCoeff q.leadingCoeff) (h : polyS n = p*q) :
    (eval ((n:ℤ)+2) (p.scaleRoots ((n:ℤ)+1))).natAbs = p.leadingCoeff.natAbs^(n+2) ∧
    (p.leadingCoeff.natAbs : ℤ)^(2*(n+2)) ≡ 1 [ZMOD (n:ℤ)+2] ∧
    (p.leadingCoeff.natAbs : ℤ)^(2*(n+1)) ≡ 1 [ZMOD (q.leadingCoeff.natAbs:ℤ)] := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have top : p.leadingCoeff * q.leadingCoeff = (n:ℤ)+1 := by
    rw [← leadingCoeff_mul, ← h, leadS]
  let U (r : ℤ[X]) := eval ((n:ℤ)+2) (r.scaleRoots ((n:ℤ)+1))
  have prod : U p * U q = (p.leadingCoeff * q.leadingCoeff)^(n+2) := by
    have hm := mul_scaleRoots p q ((n:ℤ)+1)
    rw [natDegree_mul hp0 hq0, Nat.sub_self, pow_zero, one_smul] at hm
    unfold U
    rw [← eval_mul, ← hm, ← h, top, value]
  have res (r : ℤ[X]) : U r ≡ r.leadingCoeff [ZMOD p.leadingCoeff*q.leadingCoeff] := by
    rw [top]
    exact lead_residue r ((n:ℤ)+1)
  have ha := alloc hc (res p) (res q) prod
  have sq : (p.leadingCoeff.natAbs:ℤ)^(2*(n+2)) = (U p)^2 := by
    rw [Nat.mul_comm, pow_mul, ← Nat.cast_pow, ← ha, square_abs]
  refine ⟨ha, ?_, ?_⟩
  · rw [sq]
    have hunit : IsUnit (p.coeff 0) := by
      rw [coeff_zero_eq_eval_zero]
      apply isUnit_of_dvd_one
      rw [← PolyDisk.eval_zero n]
      exact eval_dvd ⟨q,h⟩
    exact constant_residue p ((n:ℤ)+1) hunit
  · rw [Int.modEq_natAbs, Int.modEq_iff_dvd]
    apply hc.symm.pow_right.dvd_of_dvd_mul_right (z := p.leadingCoeff^2)
    have he := ((res p).of_mul_left _).pow 2
    rw [Int.modEq_iff_dvd, ← sq] at he
    rw [sub_mul, one_mul, show p.leadingCoeff^2 = (p.leadingCoeff.natAbs:ℤ)^2 from
      (square_abs _).symm, ← pow_add, show 2*(n+1)+2 = 2*(n+2) by omega, square_abs]
    exact he

private lemma shorten {a b n : ℕ} (hb : b.Prime) (he : a*b = n+1)
    (h : (a:ℤ)^(2*(n+1)) ≡ 1 [ZMOD (b:ℤ)]) :
    (a:ℤ)^(2*a) ≡ 1 [ZMOD (b:ℤ)] := by
  let : Fact b.Prime := ⟨hb⟩
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  rw [← he, ← Nat.mul_assoc, Nat.mul_comm (2*a), Int.cast_pow, pow_mul,
    ZMod.pow_card] at h
  rwa [Int.cast_pow]

private lemma exclude_two {a b n : ℕ} (ha : 1 < a) (hb : b.Prime) (he : a*b = n+1)
    (hn : ¬ (n+2).Prime) (h : (a:ℤ)^(2*a) ≡ 1 [ZMOD (b:ℤ)]) : 3 ≤ a := by
  by_contra! hlt
  obtain rfl : a = 2 := by omega
  have hd : (b:ℤ) ∣ -15 := by
    rw [Int.modEq_iff_dvd] at h
    norm_num at h ⊢
    exact h
  have h15 : b ∣ 3*5 := by exact_mod_cast (dvd_neg.mp hd)
  rcases hb.dvd_mul.mp h15 with d | d
  · have := (Nat.prime_dvd_prime_iff_eq hb (by decide : Nat.Prime 3)).mp d
    exact hn (by rw [show n+2 = 7 by omega]; decide)
  · have := (Nat.prime_dvd_prime_iff_eq hb (by decide : Nat.Prime 5)).mp d
    exact hn (by rw [show n+2 = 11 by omega]; decide)

/-- A prime complementary leading coefficient must divide a fixed number
depending only on the leading magnitude of the tested divisor. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 2 ≤ n → ¬ (n+2).Prime → 3 ≤ a → b.Prime → a.Coprime b → a*b = n+1 →
    (a:ℤ)^(2*a) ≡ 1 [ZMOD (b:ℤ)] →
    (a:ℤ)^(2*(n+2)) ≡ 1 [ZMOD (n:ℤ)+2] →
    (b:ℤ)^(2*(n+1)) ≡ 1 [ZMOD (a:ℤ)] →
    (b:ℤ)^(2*(n+2)) ≡ 1 [ZMOD (n:ℤ)+2] →
    ∀ p : ℤ[X], 2 ≤ p.natDegree → p.natDegree+2 ≤ n → p.leadingCoeff.natAbs = a →
      (eval ((n:ℤ)+2) (p.scaleRoots ((n:ℤ)+1))).natAbs = a^(n+2) → ¬ p ∣ polyS n

/-- For two composite leading magnitudes only the lower-degree divisor is needed.
Both complementary residue tests must hold before searching for this divisor. -/
def H2 : Prop :=
  ∀ n a b : ℕ, 2 ≤ n → ¬ (n+2).Prime → 1 < a → 1 < b → ¬ a.Prime → ¬ b.Prime →
    a.Coprime b → a*b = n+1 →
    (a:ℤ)^(2*(n+1)) ≡ 1 [ZMOD (b:ℤ)] →
    (a:ℤ)^(2*(n+2)) ≡ 1 [ZMOD (n:ℤ)+2] →
    (b:ℤ)^(2*(n+1)) ≡ 1 [ZMOD (a:ℤ)] →
    (b:ℤ)^(2*(n+2)) ≡ 1 [ZMOD (n:ℤ)+2] →
    ∀ p : ℤ[X], 2 ≤ p.natDegree → 2*p.natDegree ≤ n → p.leadingCoeff.natAbs = a →
      (eval ((n:ℤ)+2) (p.scaleRoots ((n:ℤ)+1))).natAbs = a^(n+2) → ¬ p ∣ polyS n

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_3_R1_H2_R1.H2 := by
  intro primeCase compositeCase n hn hcomp p q hp hq up uq hc h
  have oriented
      (p q : ℤ[X]) (hp : 2 ≤ p.natDegree) (hq : 2 ≤ q.natDegree)
      (up : ¬ IsUnit p.leadingCoeff) (uq : ¬ IsUnit q.leadingCoeff)
      (hc : IsCoprime p.leadingCoeff q.leadingCoeff) (h : polyS n = p*q)
      (hor : q.leadingCoeff.natAbs.Prime ∨
        (¬ p.leadingCoeff.natAbs.Prime ∧ p.natDegree ≤ q.natDegree)) : False := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have deg : p.natDegree + q.natDegree = n := by
      rw [← natDegree_mul hp0 hq0, ← h, degreeS]
    have he : p.leadingCoeff.natAbs * q.leadingCoeff.natAbs = n+1 := by
      rw [← Int.natAbs_mul, ← leadingCoeff_mul, ← h, leadS]
      exact_mod_cast Int.natAbs_natCast (n+1)
    have hcop := Int.isCoprime_iff_nat_coprime.mp hc
    rw [Int.isUnit_iff_natAbs_eq] at up uq
    have ha : 1 < p.leadingCoeff.natAbs := by
      have := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
      omega
    have hb : 1 < q.leadingCoeff.natAbs := by
      have := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)
      omega
    obtain ⟨valp, mp, cp⟩ := sieve hp hq hc h
    obtain ⟨_, mq, cq⟩ := sieve hq hp hc.symm (h.trans (mul_comm ..))
    by_cases hprime : q.leadingCoeff.natAbs.Prime
    · have hs := shorten hprime he cp
      exact primeCase n _ _ hn hcomp (exclude_two ha hprime he hcomp hs) hprime hcop he
        hs mp cq mq p hp (by omega) rfl valp ⟨q,h⟩
    · obtain ⟨hnot,hle⟩ := hor.resolve_left hprime
      exact compositeCase n _ _ hn hcomp ha hb hnot hprime hcop he
        cp mp cq mq p hp (by omega) rfl valp ⟨q,h⟩

  have forward := oriented p q hp hq up uq hc h
  have backward := oriented q p hq hp uq up hc.symm
    (h.trans (mul_comm ..))
  by_cases hq' : q.leadingCoeff.natAbs.Prime
  · exact forward (.inl hq')
  by_cases hp' : p.leadingCoeff.natAbs.Prime
  · exact backward (.inl hp')
  rcases le_total p.natDegree q.natDegree with hle | hle
  · exact forward (.inr ⟨hp',hle⟩)
  · exact backward (.inr ⟨hq',hle⟩)

end OMA.R_OeisA217785_conjecture_3_R1_H2_R1_H2_R2
