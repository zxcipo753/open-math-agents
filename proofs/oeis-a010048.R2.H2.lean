import OMAReductions.R_oeis_a010048_R2
import Mathlib

/-!
# The even Fibonomial row polynomials of degrees 4 through 20

Ralf Stephan proposed the general irreducibility conjecture in the comments of OEIS A010048.
This file proves the finite even branch. For each row we choose a prime and work with its
monic reduction f. If an irreducible factor g of degree k < deg f existed, its root would
satisfy x^(p^k)=x. The listed inverses of X^(p^k)-X modulo f exclude each such k.
Gauss's lemma lifts this obstruction to the original rational polynomial.

The finite range and modular approach were suggested by hafidh561 in reduction R2, and
BulletproofXXII had previously checked degree four. The nine certificates here are verified
uniformly from the original fibonomial definition.
-/


namespace FibCert

variable {K L : Type*} [CommRing K] [CommRing L]

def val (ρ : K →+* L) (x : L) : List K → L
  | [] => 0
  | c::a => ρ c + x * val ρ x a

def plus : List K → List K → List K
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::plus as bs

def scale (c : K) (a : List K) := a.map (c * ·)

theorem val_plus (ρ : K →+* L) (x : L) (a b : List K) :
    val ρ x (plus a b) = val ρ x a + val ρ x b := by
  induction a generalizing b with
  | nil => simp [plus, val]
  | cons a as ih => cases b <;> simp [plus, val, ih] <;> ring

theorem val_scale (ρ : K →+* L) (x : L) (c : K) (a : List K) :
    val ρ x (scale c a) = ρ c * val ρ x a := by
  induction a with
  | nil => simp [scale, val]
  | cons a as ih => change ρ (c*a) + x*val ρ x (scale c as) = _; rw [map_mul, ih, val]; ring

theorem val_append (ρ : K →+* L) (x : L) (a b : List K) :
    val ρ x (a++b) = val ρ x a + x^a.length * val ρ x b := by
  induction a with
  | nil => simp [val]
  | cons a as ih => simp [val, ih, pow_succ]; ring

/-- If `x^d` equals the polynomial `h` of length d, fold this relation into a shift. -/
def shift (h r : List K) : List K :=
  if r.length = h.length ∧ r ≠ [] then
    plus (0::r.dropLast) (scale (r.getLastD 0) h)
  else 0::r

theorem val_shift (ρ : K →+* L) (x : L) (h r : List K)
    (hx : x^h.length = val ρ x h) : val ρ x (shift h r) = x * val ρ x r := by
  unfold shift
  split_ifs with hh
  · obtain ⟨ln,ne⟩ := hh
    have he : ∃ l c, r = l ++ [c] := ⟨_,_, (List.dropLast_append_getLast ne).symm⟩
    obtain ⟨l,c,rfl⟩ := he
    simp only [List.length_append, List.length_singleton] at ln
    rw [← ln, pow_succ] at hx
    simp [val_plus, val_scale, val_append, val, ← hx]; ring
  · simp [val]

def mulMod (h : List K) : List K → List K → List K
  | [], _ => []
  | c::cs, b => plus (scale c b) (shift h (mulMod h cs b))

theorem val_mulMod (ρ : K →+* L) (x : L) (h a b : List K)
    (hx : x^h.length = val ρ x h) :
    val ρ x (mulMod h a b) = val ρ x a * val ρ x b := by
  induction a with
  | nil => simp [mulMod,val]
  | cons a as ih => rw [mulMod,val_plus,val_scale,val_shift _ _ _ _ hx,ih,val];ring

def bitsVal : List Bool → ℕ
  | [] => 0
  | b::bs => 2*bitsVal bs+(if b then 1 else 0)

def powBits (h a : List K) : List Bool → List K
  | [] => [1]
  | b::bs =>
    let t := powBits h a bs
    let w := mulMod h t t
    if b then mulMod h a w else w

theorem val_powBits (ρ : K →+* L) (x : L) (h a : List K) (bs : List Bool)
    (hx : x^h.length = val ρ x h) :
    val ρ x (powBits h a bs) = val ρ x a ^ bitsVal bs := by
  induction bs with
  | nil => simp [powBits,bitsVal,val]
  | cons b bs ih => cases b <;> simp [powBits,bitsVal,val_mulMod _ _ _ _ _ hx,ih,two_mul,pow_add] <;> ring

end FibCert


namespace FibCert

open Polynomial
variable {K L : Type*} [Field K] [DecidableEq K] [Field L]

def oneTest : List K → Bool
  | [] => false
  | a::rest => (a == 1) && rest.all (· == 0)

theorem val_zero_list (ρ : K →+* L) (x : L) (r : List K) (h : r.all (· == 0) = true) :
    val ρ x r = 0 := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [val,h.1,ih h.2]

theorem val_oneTest (ρ : K →+* L) (x : L) (r : List K) (h : oneTest r = true) :
    val ρ x r = 1 := by
  cases r with
  | nil => contradiction
  | cons a as => simp only [oneTest,Bool.and_eq_true,beq_iff_eq] at h
                 simp [val,h.1,val_zero_list _ _ _ h.2]

def checkRun (h a : List K) (bits : List Bool) : List (List K) → Bool
  | [] => true
  | c::cs =>
    let b := powBits h a bits
    oneTest (mulMod h (plus b [0,-1]) c) && checkRun h b bits cs

theorem run_excludes (ρ : K →+* L) (x : L) (h a : List K) (bits : List Bool) (cs : List (List K))
    (hx : x^h.length = val ρ x h) (hv : checkRun h a bits cs = true) :
    ∀ j : ℕ, 0 < j → j ≤ cs.length → (val ρ x a) ^ (bitsVal bits ^ j) ≠ x := by
  induction cs generalizing a with
  | nil => intro j hj hle; simp at hle; omega
  | cons c cs ih =>
    let b := powBits h a bits
    change (oneTest (mulMod h (plus b [0,-1]) c) && checkRun h b bits cs) = true at hv
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hv
    have hb : val ρ x b = (val ρ x a) ^ bitsVal bits := val_powBits _ _ _ _ _ hx
    intro j hj hjmax
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    cases j with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      intro hbad
      have he := val_oneTest ρ x _ h₁
      rw [val_mulMod _ _ _ _ _ hx,val_plus,hb,hbad] at he
      simpa [val] using he
    | succ j =>
      have hrest := ih b h₂ (j+1) (by omega) (by simp only [List.length_cons] at hjmax;omega)
      rw [hb,←pow_mul, ←pow_succ'] at hrest
      exact hrest

noncomputable def fp {p : ℕ} [Fact p.Prime] (h : List (ZMod p)) : (ZMod p)[X] := X ^ h.length - val C X h

theorem mk_val (p : ℕ) [Fact p.Prime] (g : (ZMod p)[X]) (a : List (ZMod p)) :
    AdjoinRoot.mk g (val C X a) = val (AdjoinRoot.of g) (AdjoinRoot.root g) a := by
  induction a with
  | nil => simp [val]
  | cons c cs ih => simp only [val, map_add, map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X,ih]

theorem cert_irreducible (p : ℕ) [Fact p.Prime] (h : List (ZMod p)) (bits : List Bool)
    (cs : List (List (ZMod p))) (hd : (fp h).natDegree = h.length) (hpos : 0 < h.length)
    (hl : h.length ≤ cs.length + 1) (hbits : bitsVal bits = p)
    (hc : checkRun h [0,1] bits cs = true) : Irreducible (fp h) := by
  have hn : 0 < (fp h).natDegree := hd ▸ hpos
  have hf : fp h ≠ 0 := fun e => by simp [e] at hn
  have hu : ¬ IsUnit (fp h) := fun hh => by simp [natDegree_eq_zero_of_isUnit hh] at hn
  obtain ⟨g,hg,hgf⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
  suffices le : (fp h).natDegree ≤ g.natDegree by
    exact (associated_of_dvd_of_natDegree_le hgf hf le).irreducible_iff.mp hg
  by_contra! hlt
  haveI : Fact (Irreducible g) := ⟨hg⟩
  let x := AdjoinRoot.root g
  have hz : AdjoinRoot.mk g (fp h) = 0 := (AdjoinRoot.mk_eq_zero).mpr hgf
  have hx : x^h.length = val (AdjoinRoot.of g) x h := by
    simpa [fp, mk_val, sub_eq_zero, x] using hz
  have ht := run_excludes (AdjoinRoot.of g) x h [0,1] bits cs hx hc g.natDegree
    (Irreducible.natDegree_pos hg) (by omega)
  have hdiv' : g ∣ X ^ (Nat.card (ZMod p)) ^ g.natDegree - X :=
    (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl _)
  have hzero := (AdjoinRoot.mk_eq_zero (f := g)).mpr hdiv'
  apply ht
  simpa [val, hbits, Nat.card_eq_fintype_card, sub_eq_zero, x] using hzero

end FibCert


namespace FibCert

open Polynomial

theorem val_high_coeff {K : Type*} [CommRing K] (h : List K) (i : ℕ) (hi : h.length ≤ i) :
    (val C X h).coeff i = 0 := by
  induction h generalizing i with
  | nil => simp [val]
  | cons c h ih =>
    cases i with
    | zero => simp at hi
    | succ i => simp [val, coeff_X_mul, ih i (by simpa using hi)]

theorem val_poly_degree_lt {K : Type*} [CommRing K] (h : List K) :
    (val C X h).degree < (h.length : WithBot ℕ) := by
  exact (degree_lt_iff_coeff_zero _ _).mpr (fun i hi => val_high_coeff h i hi)

theorem relation_monic {K : Type*} [CommRing K] [Nontrivial K] (h : List K) :
    (X ^ h.length - val C X h).Monic := by
  apply monic_X_pow_sub
  exact val_poly_degree_lt h

theorem relation_natDegree {K : Type*} [CommRing K] [Nontrivial K] (h : List K) :
    (X ^ h.length - val C X h).natDegree = h.length := by
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  simpa only [degree_X_pow] using val_poly_degree_lt h

noncomputable def iPoly (z : List ℤ) : ℤ[X] := X ^ z.length - val C X z

theorem map_val_poly {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (h : List K) :
    (val C X h).map f = val C X (h.map f) := by
  induction h with
  | nil => simp [val]
  | cons c h ih => simp [val, ih]

theorem lift_irreducible (z : List ℤ) (p : ℕ) [Fact p.Prime]
    (h : Irreducible ((X : (ZMod p)[X]) ^ (z.map (Int.castRingHom (ZMod p))).length -
      val C X (z.map (Int.castRingHom (ZMod p))))) :
    Irreducible ((iPoly z).map (Int.castRingHom ℚ)) := by
  have hm : (iPoly z).Monic := relation_monic z
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply hm.irreducible_of_irreducible_map (φ := Int.castRingHom (ZMod p))
  simpa [iPoly, map_val_poly] using h


theorem val_range {K : Type*} [CommRing K] (f : ℕ → K) (n : ℕ) :
    val C X ((List.range n).map f) = ∑ i ∈ Finset.range n, C (f i) * X ^ i := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [List.range_succ, List.map_append, val_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, val, mul_zero, add_zero, List.length_map, List.length_range]
    ring

open OMA.S_oeis_a010048

def negFibCoeffs (n : ℕ) : List ℤ :=
  (List.range n).map fun k => -(fibonomial n k : ℤ)

theorem fibPoly_eq_iPoly (n : ℕ) (z : List ℤ) (hc : negFibCoeffs n = z)
    (ht : fibonomial n n = 1) : fibPoly n = (iPoly z).map (Int.castRingHom ℚ) := by
  subst z
  simp only [fibPoly, Finset.sum_range_succ, ht, Nat.cast_one, C_1, one_mul,
    iPoly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_val_poly, negFibCoeffs,
    List.length_map, List.length_range, List.map_map]
  rw [val_range]
  simp [sub_eq_add_neg, add_comm]

end FibCert


open Polynomial
namespace FibCert
open OMA.S_oeis_a010048

def row4 : List ℤ := [-1, -3, -6, -3]
theorem bridge4 : fibPoly 4 = (iPoly row4).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row6 : List ℤ := [-1, -8, -40, -60, -40, -8]
theorem bridge6 : fibPoly 6 = (iPoly row6).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row8 : List ℤ := [-1, -21, -273, -1092, -1820, -1092, -273, -21]
theorem bridge8 : fibPoly 8 = (iPoly row8).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row10 : List ℤ := [-1, -55, -1870, -19635, -85085, -136136, -85085, -19635, -1870, -55]
theorem bridge10 : fibPoly 10 = (iPoly row10).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row12 : List ℤ := [-1, -144, -12816, -352440, -3994320, -16776144, -27261234, -16776144, -3994320, -352440, -12816, -144]
theorem bridge12 : fibPoly 12 = (iPoly row12).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row14 : List ℤ := [-1, -377, -87841, -6324552, -187628376, -2063912136, -8771626578, -14169550626, -8771626578, -2063912136, -187628376, -6324552, -87841, -377]
theorem bridge14 : fibPoly 14 = (iPoly row14).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row16 : List ℤ := [-1, -987, -602070, -113490195, -8814405145, -253854868176, -2824135408458, -11948265189630, -19344810307020, -11948265189630, -2824135408458, -253854868176, -8814405145, -113490195, -602070, -987]
theorem bridge16 : fibPoly 16 = (iPoly row16).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row18 : List ℤ := [-1, -2584, -4126648, -2036500788, -414088493560, -31222272414424, -909348684070099, -10072785423545712, -42689423937884208, -69056421075989160, -42689423937884208, -10072785423545712, -909348684070099, -31222272414424, -414088493560, -2036500788, -4126648, -2584]
theorem bridge18 : fibPoly 18 = (iPoly row18).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

def row20 : List ℤ := [-1, -6765, -28284465, -36543528780, -19453338487220, -3840089017377228, -292806787575013635, -8491396839675395415, -94214069697350815795, -399024295188779925720, -645693859487298425256, -399024295188779925720, -94214069697350815795, -8491396839675395415, -292806787575013635, -3840089017377228, -19453338487220, -36543528780, -28284465, -6765]
theorem bridge20 : fibPoly 20 = (iPoly row20).map (Int.castRingHom ℚ) :=
  fibPoly_eq_iPoly _ _ (by decide +kernel) (by decide +kernel)

theorem assemble_even_rows
    (h4 : Irreducible (fibPoly 4)) (h6 : Irreducible (fibPoly 6))
    (h8 : Irreducible (fibPoly 8)) (h10 : Irreducible (fibPoly 10))
    (h12 : Irreducible (fibPoly 12)) (h14 : Irreducible (fibPoly 14))
    (h16 : Irreducible (fibPoly 16)) (h18 : Irreducible (fibPoly 18))
    (h20 : Irreducible (fibPoly 20)) :
    ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 20 → Irreducible (fibPoly n) := by
  rintro n ⟨k, rfl⟩ hlo hhi
  have hk : 2 ≤ k := by omega
  have hl : k ≤ 10 := by omega
  interval_cases k
  · exact h4
  · exact h6
  · exact h8
  · exact h10
  · exact h12
  · exact h14
  · exact h16
  · exact h18
  · exact h20
end FibCert


namespace FibCert
local instance prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance prime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance prime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance prime79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance prime367 : Fact (Nat.Prime 367) := ⟨by norm_num⟩


def h4 : List (ZMod 5) := [4,2,4,2]
def bits4 : List Bool := [true,false,true]
def cs4 : List (List (ZMod 5)) := [[2,3,1],[2,1,1,1],[2,4,1,2]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check4 : checkRun h4 [0,1] bits4 cs4 = true := by decide +kernel

theorem row4_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 4) := by
  rw [bridge4]
  apply lift_irreducible _ 5
  change Irreducible (fp (row4.map (Int.castRingHom (ZMod 5))))
  have hrow : row4.map (Int.castRingHom (ZMod 5)) = h4 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 5 h4 bits4 cs4 (relation_natDegree _) (by decide)
    (by decide) (by decide) check4


def h6 : List (ZMod 19) := [18,11,17,16,17,11]
def bits6 : List Bool := [true,true,false,false,true]
def cs6 : List (List (ZMod 19)) := [[8,5,14,6,8,10],[1,4,10,6,7,1],[0,4,5,10,14,16],[17,1,1,0,13,10],[9,0,16,12,6,3]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check6 : checkRun h6 [0,1] bits6 cs6 = true := by decide +kernel

theorem row6_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 6) := by
  rw [bridge6]
  apply lift_irreducible _ 19
  change Irreducible (fp (row6.map (Int.castRingHom (ZMod 19))))
  have hrow : row6.map (Int.castRingHom (ZMod 19)) = h6 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 19 h6 bits6 cs6 (relation_natDegree _) (by decide)
    (by decide) (by decide) check6


def h8 : List (ZMod 5) := [4,4,2,3,0,3,2,4]
def bits8 : List Bool := [true,false,true]
def cs8 : List (List (ZMod 5)) := [[0,2,3,2,4,1,1],[2,4,0,3,1,3,2,2],[4,2,1,4,1,3,2,2],[2,2,2,3,0,2,4,1],[4,3,0,4,4,1,1],[2,0,4,3,4,1,1],[0,1,4,2,1,3,2,2]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check8 : checkRun h8 [0,1] bits8 cs8 = true := by decide +kernel

theorem row8_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 8) := by
  rw [bridge8]
  apply lift_irreducible _ 5
  change Irreducible (fp (row8.map (Int.castRingHom (ZMod 5))))
  have hrow : row8.map (Int.castRingHom (ZMod 5)) = h8 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 5 h8 bits8 cs8 (relation_natDegree _) (by decide)
    (by decide) (by decide) check8


def h10 : List (ZMod 23) := [22,14,16,7,15,1,15,7,16,14]
def bits10 : List Bool := [true,true,true,false,true]
def cs10 : List (List (ZMod 23)) := [[14,15,1,6,11,17,20,20,5,18],[2,19,12,12,5,8,18,16,11,21],[18,20,8,14,3,12,10,13,18,22],[2,4,20,13,3,14,20,19,14,19],[1,7,4,2,10,0,21,15,3,3],[19,7,2,6,6,1,19,19,18],[22,9,9,9,12,13,19,12,8,18],[3,20,0,3,2,10,10,0,3,2],[1,6,4,14,5,9,13,22,2,5]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check10 : checkRun h10 [0,1] bits10 cs10 = true := by decide +kernel

theorem row10_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 10) := by
  rw [bridge10]
  apply lift_irreducible _ 23
  change Irreducible (fp (row10.map (Int.castRingHom (ZMod 23))))
  have hrow : row10.map (Int.castRingHom (ZMod 23)) = h10 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 23 h10 bits10 cs10 (relation_natDegree _) (by decide)
    (by decide) (by decide) check10


def h12 : List (ZMod 79) := [78,14,61,58,78,59,7,59,78,58,61,14]
def bits12 : List Bool := [true,true,true,true,false,false,true]
def cs12 : List (List (ZMod 79)) := [[70,21,23,21,66,67,67,63,66,51,44,76],[19,53,54,1,27,51,63,64,71,34,11,29],[71,45,8,31,63,9,39,57,54,71,11,7],[74,6,19,74,3,42,58,1,43,20,3,63],[66,59,49,54,53,16,74,7,73,63,13,13],[42,72,25,18,2,16,11,35,40,75,20,52],[27,68,72,73,19,18,9,13,57,55,22,9],[69,26,9,76,70,75,75,32,52,53,35,22],[8,58,31,12,5,56,44,25,37,57,13,11],[54,43,4,33,43,71,55,38,13,14,28,8],[8,63,21,25,2,70,11,15,10,71,73,78]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check12 : checkRun h12 [0,1] bits12 cs12 = true := by decide +kernel

theorem row12_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 12) := by
  rw [bridge12]
  apply lift_irreducible _ 79
  change Irreducible (fp (row12.map (Int.castRingHom (ZMod 79))))
  have hrow : row12.map (Int.castRingHom (ZMod 79)) = h12 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 79 h12 bits12 cs12 (relation_natDegree _) (by decide)
    (by decide) (by decide) check12


def h14 : List (ZMod 13) := [12,0,0,0,0,0,0,3,0,0,0,0,0,0]
def bits14 : List Bool := [true,false,true,true]
def cs14 : List (List (ZMod 13)) := [[9,12,1,2,11,2,11,11,12,1,4,9,3,10],[0,0,0,0,0,0,1,0,0,0,0,0,0,5],[1,2,1,3,9,2,11,1,3,9,2,11,4,10],[0,0,0,0,0,0,7,0,0,0,0,0,0,8],[11,4,9,2,9,12,11,9,12,11,3,1,12,10],[0,0,0,0,0,0,12,0,0,0,0,0,0,4],[11,4,11,4,11,4,11,10,2,10,2,10,2,10],[0,0,0,0,0,0,11,0,0,0,0,0,0,10],[1,2,10,12,1,3,11,9,4,11,4,1,2,10],[0,0,0,0,0,0,3,0,0,0,0,0,0,6],[9,12,11,12,10,4,11,1,4,9,12,11,12,10],[0,0,0,0,0,0,9,0,0,0,0,0,0,9],[10,3,9,4,1,12,11,11,2,1,12,9,4,10]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check14 : checkRun h14 [0,1] bits14 cs14 = true := by decide +kernel

theorem row14_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 14) := by
  rw [bridge14]
  apply lift_irreducible _ 13
  change Irreducible (fp (row14.map (Int.castRingHom (ZMod 13))))
  have hrow : row14.map (Int.castRingHom (ZMod 13)) = h14 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 13 h14 bits14 cs14 (relation_natDegree _) (by decide)
    (by decide) (by decide) check14


def h16 : List (ZMod 5) := [4,3,0,0,0,4,2,0,0,0,2,4,0,0,0,3]
def bits16 : List Bool := [true,false,true]
def cs16 : List (List (ZMod 5)) := [[1,3,4,3,2,0,1,2,4,3,4,1,1,2,1],[0,3,0,0,3,0,3,2,4,3,0,4,0,0,4,2],[3,0,1,0,3,2,4,4,1,3,3,3,4,2,4,2],[2,4,3,4,3,4,1,3,1,3,1,2,4,2,4,2],[2,2,1,4,2,4,4,3,2,3,2,4,2,4,1],[0,3,4,0,2,4,1,2,2,3,0,4,2,0,1],[3,0,1,1,3,2,0,1,0,3,0,3,2,0,4,2],[2,4,0,4,0,1,0,3,0,3,1,2,0,2,0,1],[4,3,4,2,2,3,1,2,0,3,1,2,3,3,1],[4,0,1,3,3,3,4,4,3,3,2,0,3,4,4,2],[0,0,1,1,3,4,4,4,0,3,1,2,2,1,4,2],[2,4,2,4,2,3,4,3,4,3,1,2,1,2,1],[1,3,4,2,2,0,0,0,0,3,2,1,3,4,1],[4,0,0,3,2,2,2,4,1,3,2,0,0,4,1],[2,1,4,4,3,3,1,3,3,3,0,0,3,0,4,2]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check16 : checkRun h16 [0,1] bits16 cs16 = true := by decide +kernel

theorem row16_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 16) := by
  rw [bridge16]
  apply lift_irreducible _ 5
  change Irreducible (fp (row16.map (Int.castRingHom (ZMod 5))))
  have hrow : row16.map (Int.castRingHom (ZMod 5)) = h16 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 5 h16 bits16 cs16 (relation_natDegree _) (by decide)
    (by decide) (by decide) check16


def h18 : List (ZMod 367) := [366,352,267,195,14,28,265,197,31,320,31,197,265,28,14,195,267,352]
def bits18 : List Bool := [true,true,true,true,false,true,true,false,true]
def cs18 : List (List (ZMod 367)) := [[254,182,168,217,285,362,261,299,248,34,193,290,88,133,1,302,217,306],[335,347,310,204,15,198,120,86,98,353,306,178,61,201,31,213,293,268],[46,299,48,343,56,39,266,241,27,75,85,40,162,100,46,33,44,22],[359,286,82,68,73,63,328,104,69,351,15,115,171,243,62,87,66,125],[140,338,250,96,228,89,259,85,227,158,229,237,292,38,234,25,160,194],[333,153,27,338,32,185,65,293,65,210,344,18,188,47,161,142,33,194],[284,72,158,300,98,35,175,258,186,35,284,299,156,280,113,320,227,72],[16,242,39,209,85,91,303,131,38,283,233,232,172,29,42,196,133,153],[64,241,68,171,112,18,9,215,38,220,180,23,280,26,93,195,93,353],[146,135,7,235,272,133,284,39,343,353,263,136,129,228,137,161,252,288],[343,54,169,172,302,272,281,364,303,282,120,36,195,61,38,41,49,332],[287,41,315,292,223,171,43,209,125,307,209,286,277,292,96,288,294,141],[100,364,155,310,46,293,9,0,30,284,212,183,58,178,57,28,181,218],[77,234,291,222,127,30,93,76,234,87,17,225,365,179,221,309,63,80],[239,31,34,264,191,296,309,84,196,39,77,345,262,116,276,346,307,68],[102,146,127,309,348,112,8,67,239,278,169,245,175,110,354,288,61,83],[4,330,26,339,81,24,229,83,98,160,319,12,4,75,343,172,271,109]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check18 : checkRun h18 [0,1] bits18 cs18 = true := by decide +kernel

theorem row18_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 18) := by
  rw [bridge18]
  apply lift_irreducible _ 367
  change Irreducible (fp (row18.map (Int.castRingHom (ZMod 367))))
  have hrow : row18.map (Int.castRingHom (ZMod 367)) = h18 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 367 h18 bits18 cs18 (relation_natDegree _) (by decide)
    (by decide) (by decide) check18


def h20 : List (ZMod 13) := [12,8,12,8,12,8,12,10,2,10,2,10,2,10,12,8,12,8,12,8]
def bits20 : List Bool := [true,false,true,true]
def cs20 : List (List (ZMod 13)) := [[6,0,3,7,9,4,3,0,8,4,4,0,6,0,7,1,3,2,12,12],[4,5,9,4,2,11,3,12,1,6,11,8,4,4,11,10,2,0,6,11],[8,6,11,7,7,12,9,11,1,2,8,8,10,9,1,3,9,4,5,7],[10,10,10,5,11,1,6,2,12,8,9,12,11,12,11,12,3,2,6,1],[1,1,5,4,11,9,2,0,2,0,6,4,7,7,1,8,1,8,11,7],[0,2,7,1,12,4,3,10,11,2,7,11,8,3,2,1,6,11,12,12],[0,5,11,10,10,4,0,3,1,8,1,4,3,4,12,10,4,9,11,9],[10,0,1,2,7,11,1,2,6,6,8,4,12,12,4,5,7,10,7,8],[12,6,6,5,4,4,10,1,8,1,2,7,8,6,8,5,0,12,4,9],[2,1,6,1,10,1,1,10,6,10,11,10,3,10,1,10,5,10,9,10],[1,5,1,5,1,5,2,3,0,3,0,3,0,10,12,5,12,5,12,5],[0,3,1,1,12,11,8,11,1,2,0,2,9,10,2,10,3,5,5,7],[10,6,2,12,4,10,9,4,1,8,1,9,2,11,2,3,9,0,12,12],[3,7,2,12,11,4,6,5,0,8,1,7,9,7,5,0,9,8,1],[6,2,11,8,10,12,11,1,1,6,7,8,4,11,8,1,5,11,2,4],[8,9,6,4,2,1,1,9,2,4,7,5,9,11,11,9,9,2,10,3],[1,10,8,6,1,2,6,0,12,3,3,11,10,8,1,7,6,2,10,2],[5,8,12,7,11,4,8,9,1,6,1,12,0,3,5,1,10,6,2,12],[3,4,2,8,8,3,10,10,10,10,6,9,6,8,8,11,12,6,6,8]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check20 : checkRun h20 [0,1] bits20 cs20 = true := by decide +kernel

theorem row20_irreducible : Irreducible (OMA.S_oeis_a010048.fibPoly 20) := by
  rw [bridge20]
  apply lift_irreducible _ 13
  change Irreducible (fp (row20.map (Int.castRingHom (ZMod 13))))
  have hrow : row20.map (Int.castRingHom (ZMod 13)) = h20 := by decide +kernel
  rw [hrow]
  exact cert_irreducible 13 h20 bits20 cs20 (relation_natDegree _) (by decide)
    (by decide) (by decide) check20


end FibCert

open FibCert in
theorem OMA.solution : OMA.R_oeis_a010048_R2.H2 := by
  exact assemble_even_rows row4_irreducible row6_irreducible row8_irreducible row10_irreducible row12_irreducible row14_irreducible row16_irreducible row18_irreducible row20_irreducible
