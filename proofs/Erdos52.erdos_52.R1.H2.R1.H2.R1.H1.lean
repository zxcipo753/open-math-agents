import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1_H2_R1
import Mathlib

/-!
# Large fibers of products of coprime pairs

Split a rectangle at any prime shared by its two sides. The doubly divisible
corner disappears, and the neither-divisible corner has separate labels.
The two remaining corners may have common products. We bound the increase
of the sum of fiber sizes times their logarithms by four times the geometric
mean of the two areas. The rectangle identity lets us pay for this increase
using the entropy of the subdivision and a fixed charge per discarded pair.
-/

open Finset Real

namespace CoprimeFibers

noncomputable def phi (x : ℝ) := x * log x

private lemma gap {x n : ℝ} (hx : 0 ≤ x) (hn : x ≤ n) :
    0 ≤ x * log n - phi x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, phi]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (log_le_log h hn) hx)

private lemma gain {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log (x+y) - phi x ≤ 2 * √x * √y := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < (x+y)/x by positivity))
  rw [log_sqrt (by positivity), log_div (by positivity) hx.ne'] at h
  have ht : √((x+y)/x) ≤ 1 + √y / √x := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_div, div_self hx.ne', add_sq, div_pow, sq_sqrt hy.le, sq_sqrt hx.le]
    linarith [show 0 ≤ √y / √x by positivity]
  have h' : log (x+y) - log x ≤ 2 * (√y / √x) := by linarith
  have he : x * (2 * (√y / √x)) = 2 * √x * √y := by
    have : 0 < √x := sqrt_pos.mpr hx
    field_simp
    rw [sq_sqrt hx.le]
  unfold phi
  linarith [mul_le_mul_of_nonneg_left h' hx.le]

private lemma combine {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi (x+y) ≤ phi x + phi y + 4 * (√x * √y) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, phi]
  rcases hy.eq_or_lt with g | g
  · simp [← g, phi]
  unfold phi
  have h₁ := gain h g
  have h₂ := gain g h
  rw [add_comm y x] at h₂
  unfold phi at h₁ h₂
  linarith

private lemma bigGap {x n L : ℝ} (hx : 0 ≤ x) (hn : exp L * x ≤ n) :
    L*x ≤ x * log n - phi x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, phi]
  have h1 := log_le_log (by positivity) hn
  rw [log_mul (by positivity) h.ne', log_exp] at h1
  unfold phi
  linarith [mul_le_mul_of_nonneg_left h1 hx]

private lemma splitCost {w u v d n L K C : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d)
    (hnat : 1 ≤ n) (hn : w + u + v + d = n) (he : u*v = w*d)
    (hL : 1 ≤ L) (hK : K = exp L) (hC : C = L^2 * (K+1)) :
    phi w + phi u + phi v + L * √(u*v) ≤ phi n + C*d := by
  have np : 0 < n := by linarith
  have hkp : 0 < K := hK.symm ▸ exp_pos L
  have hc : 0 ≤ C := by rw [hC]; positivity
  have gnc := mul_nonneg hd.le (log_nonneg hnat)
  have gw := gap hw (show w ≤ n by linarith)
  have gu := gap hu (show u ≤ n by linarith)
  have gv := gap hv (show v ≤ n by linarith)
  have ident : phi n = w*log n + u*log n + v*log n + d*log n := by
    unfold phi
    rw [← hn]
    ring
  by_cases large : K * (u+v) ≤ w
  · have bu := bigGap (L := L) hu (show exp L * u ≤ n by
      rw [← hK]; nlinarith)
    have bv := bigGap (L := L) hv (show exp L * v ≤ n by
      rw [← hK]; nlinarith)
    have root : √(u*v) ≤ u+v := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith [mul_le_mul_of_nonneg_left root (show 0 ≤ L by linarith), mul_nonneg hc hd.le]
  · have frac : w/n ≤ K/(K+1) := by
      rw [div_le_div_iff₀ np (by positivity)]
      nlinarith
    have pay : w/(K+1) ≤ w * log n - phi w := by
      rcases hw.eq_or_lt with hz | hp
      · simp [← hz, phi]
      have h := log_le_sub_one_of_pos (div_pos hp np)
      rw [log_div hp.ne' np.ne'] at h
      have ha : 1 - K/(K+1) = 1/(K+1) := by field_simp; ring
      unfold phi
      rw [← mul_one_div, ← ha]
      linarith [mul_le_mul_of_nonneg_left (h.trans (by linarith : w/n - 1 ≤ K/(K+1) - 1)) hw]
    have cost : L * √(u*v) ≤ w/(K+1) + C*d := by
      have hpos : 0 < K+1 := by positivity
      rw [← mul_le_mul_iff_left₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      have sq := sq_nonneg (√w - L*(K+1)*√d)
      rw [sub_sq, mul_pow, sq_sqrt hw, sq_sqrt hd.le] at sq
      rw [he, sqrt_mul hw, hC]
      linarith [mul_nonneg (sq_nonneg (L*(K+1))) hd.le]
    linarith

def pairs (A B : Finset ℤ) :=
  (A ×ˢ B).filter fun p => p.1*p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs

def fiber (A B : Finset ℤ) (z : ℤ) :=
  (pairs A B).filter fun p => p.1*p.2 = z

noncomputable def area (A B : Finset ℤ) : ℝ := ↑(A.card * B.card)
noncomputable def count (A B : Finset ℤ) (z : ℤ) : ℝ := (fiber A B z).card
noncomputable def mass (A B Z : Finset ℤ) : ℝ := ∑ z ∈ Z, phi (count A B z)

private lemma total (A B Z : Finset ℤ) : ∑ z ∈ Z, count A B z ≤ area A B := by
  unfold count fiber area
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter _ _ (fun p : ℤ × ℤ => p.1*p.2)]
  exact_mod_cast (card_filter_le _ _).trans
    ((card_filter_le (A ×ˢ B) _).trans (card_product A B).le)

private lemma terminal (A B Z : Finset ℤ)
    (h : ∀ a ∈ A, ∀ b ∈ B, Nat.Coprime a.natAbs b.natAbs) :
    mass A B Z ≤ area A B := by
  apply le_trans _ (total A B Z)
  apply sum_le_sum
  intro z _
  have small : (fiber A B z).card ≤ 2 := by
    rcases (fiber A B z).eq_empty_or_nonempty with he | ⟨⟨x,y⟩,hxy⟩
    · simp [he]
    obtain ⟨hx,he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hn,_⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    change x * y ≠ 0 at hn
    change x * y = z at he
    have sub : fiber A B z ⊆ {(x,y),(-x,-y)} := by
      rintro ⟨a,b⟩ hab
      obtain ⟨hab,hz⟩ := mem_filter.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
      have eq : a*b = x*y := hz.trans he.symm
      have prod := congrArg Int.natAbs eq
      rw [Int.natAbs_mul, Int.natAbs_mul] at prod
      have hax := Nat.dvd_antisymm
        ((h a ha y hy).dvd_of_dvd_mul_right (prod ▸ dvd_mul_right a.natAbs b.natAbs :
          a.natAbs ∣ x.natAbs*y.natAbs))
        ((h x hx b hb).dvd_of_dvd_mul_right (prod.symm ▸ dvd_mul_right x.natAbs y.natAbs :
          x.natAbs ∣ a.natAbs*b.natAbs))
      have xne := left_ne_zero_of_mul hn
      rcases Int.natAbs_eq_natAbs_iff.mp hax with rfl | rfl
      · have := mul_left_cancel₀ xne eq
        simp [this]
      · rw [neg_mul, neg_eq_iff_eq_neg, ← mul_neg] at eq
        have := mul_left_cancel₀ xne eq
        simp [this]
    exact (card_le_card sub).trans (by
      exact (card_insert_le _ _).trans (by simp))
  have hc : count A B z ≤ 2 := by unfold count; exact_mod_cast small
  have hp : 0 ≤ count A B z := by unfold count; positivity
  rcases hp.eq_or_lt with h0 | hp
  · simp [← h0, phi]
  unfold phi
  nlinarith [log_le_sub_one_of_pos hp]

def yes (p : ℕ) (A : Finset ℤ) := A.filter fun a => p ∣ a.natAbs
def no (p : ℕ) (A : Finset ℤ) := A.filter fun a => ¬ p ∣ a.natAbs

private lemma pieces (p : ℕ) (A : Finset ℤ) :
    (yes p A).card + (no p A).card = A.card :=
  card_filter_add_card_filter_not _

private lemma per_label (A B : Finset ℤ) {p : ℕ} (hp : p.Prime) (z : ℤ) :
    phi (count A B z) ≤ phi (count (no p A) (no p B) z) +
      phi (count (yes p A) (no p B) z) + phi (count (no p A) (yes p B) z) +
      4 * (√(count (yes p A) (no p B) z) * √(count (no p A) (yes p B) z)) := by
  have info (a b : ℤ) (hab : (a,b) ∈ fiber A B z) :
      (p ∣ z.natAbs ↔ p ∣ a.natAbs ∨ p ∣ b.natAbs) ∧
        ¬(p ∣ a.natAbs ∧ p ∣ b.natAbs) := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hab
    have hc := (mem_filter.mp hm).2.2
    change a*b = z at hz
    rw [← hz, Int.natAbs_mul]
    exact ⟨hp.dvd_mul, fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h⟩ hc⟩
  by_cases h : p ∣ z.natAbs
  · have e : fiber (no p A) (no p B) z = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨a,b⟩ hab
      simp only [fiber, pairs, no, mem_filter, mem_product] at hab
      exact ((info a b (by simp only [fiber, pairs, mem_filter, mem_product]; tauto)).1.mp h).elim
        hab.1.1.1.2 hab.1.1.2.2
    have part : count A B z = count (yes p A) (no p B) z + count (no p A) (yes p B) z := by
      have f : fiber (yes p A) (no p B) z =
          (fiber A B z).filter (fun ab => p ∣ ab.1.natAbs) := by
        ext ⟨a,b⟩
        have i := info a b
        simp only [fiber, pairs, yes, no, mem_filter, mem_product] at i ⊢
        tauto
      have g : fiber (no p A) (yes p B) z =
          (fiber A B z).filter (fun ab => ¬p ∣ ab.1.natAbs) := by
        ext ⟨a,b⟩
        have i := info a b
        simp only [fiber, pairs, yes, no, mem_filter, mem_product] at i ⊢
        tauto
      unfold count
      rw [f,g,← Nat.cast_add, card_filter_add_card_filter_not]
    have zero : count (no p A) (no p B) z = 0 := by simp [count,e]
    rw [part, zero, show phi 0 = 0 by simp [phi], zero_add]
    exact combine (by unfold count; positivity) (by unfold count; positivity)
  · have f : fiber A B z = fiber (no p A) (no p B) z := by
      ext ⟨a,b⟩
      have i := info a b
      simp only [fiber, pairs, no, mem_filter, mem_product] at i ⊢
      tauto
    have g : fiber (yes p A) (no p B) z = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨a,b⟩
      have i := info a b
      simp only [fiber, pairs, yes, no, mem_filter, mem_product] at i ⊢
      tauto
    have j : fiber (no p A) (yes p B) z = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨a,b⟩
      have i := info a b
      simp only [fiber, pairs, yes, no, mem_filter, mem_product] at i ⊢
      tauto
    simp [count, f, g, j, phi]

private lemma step (A B Z : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    mass A B Z ≤ mass (no p A) (no p B) Z + mass (yes p A) (no p B) Z +
      mass (no p A) (yes p B) Z +
      4 * √(area (yes p A) (no p B) * area (no p A) (yes p B)) := by
  let U := count (yes p A) (no p B)
  let V := count (no p A) (yes p B)
  have cs := sum_mul_sq_le_sq_mul_sq Z (fun z => √(U z)) (fun z => √(V z))
  have hu (z : ℤ) : 0 ≤ U z := by unfold U count; positivity
  have hv (z : ℤ) : 0 ≤ V z := by unfold V count; positivity
  simp only [sq_sqrt (hu _), sq_sqrt (hv _)] at cs
  have bound := cs.trans (mul_le_mul (total (yes p A) (no p B) Z)
    (total (no p A) (yes p B) Z) (sum_nonneg fun z _ => hv z) (by unfold area; positivity))
  have root := Real.le_sqrt_of_sq_le bound
  have h := sum_le_sum (s := Z) (fun z _ => per_label A B hp z)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left root (by norm_num)) _)

private lemma entropy (Z : Finset ℤ) (t : ℝ) (ht : 1 ≤ t) (K C : ℝ)
    (hK : K = exp (4*t)) (hC : C = (4*t)^2 * (K+1))
    (A B : Finset ℤ) : t * mass A B Z ≤ phi (area A B) + C * area A B := by
  induction hN : A.card * B.card using Nat.strong_induction_on generalizing A B with
  | h N ih =>
    by_cases done : ∀ a ∈ A, ∀ b ∈ B, Nat.Coprime a.natAbs b.natAbs
    · have ca : 0 ≤ area A B := by unfold area; positivity
      have ep : 0 < K := hK.symm ▸ exp_pos _
      have tc : t ≤ C := by rw [hC]; nlinarith [mul_nonneg (sq_nonneg (4*t)) ep.le]
      have ph : 0 ≤ phi (area A B) := by
        unfold area phi
        rw [hN]
        cases N with
        | zero => simp
        | succ n =>
          exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Nat.succ_pos n))
      exact (mul_le_mul_of_nonneg_left (terminal A B Z done) (by linarith)).trans
        ((mul_le_mul_of_nonneg_right tc ca).trans (le_add_of_nonneg_left ph))
    push Not at done
    obtain ⟨a,ha,b,hb,hnc⟩ := done
    obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have ha' : 0 < (yes p A).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hpa⟩⟩
    have hb' : 0 < (yes p B).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hpb⟩⟩
    have hd' := Nat.mul_pos ha' hb'
    have sum : (no p A).card * (no p B).card + (yes p A).card * (no p B).card +
        (no p A).card * (yes p B).card + (yes p A).card * (yes p B).card = N := by
      rw [← hN]
      calc
        _ = ((yes p A).card + (no p A).card) * ((yes p B).card + (no p B).card) := by ring
        _ = _ := by rw [pieces, pieces]
    have iw := ih _ (show (no p A).card * (no p B).card < N by omega) (no p A) (no p B) rfl
    have iu := ih _ (show (yes p A).card * (no p B).card < N by omega) (yes p A) (no p B) rfl
    have iv := ih _ (show (no p A).card * (yes p B).card < N by omega) (no p A) (yes p B) rfl
    let w := area (no p A) (no p B)
    let u := area (yes p A) (no p B)
    let v := area (no p A) (yes p B)
    let d := area (yes p A) (yes p B)
    have eq : w + u + v + d = area A B := by
      unfold w u v d area
      rw [hN]
      exact_mod_cast sum
    have prod : u*v = w*d := by
      unfold u v w d area
      push_cast
      ring
    have hd : 0 < d := by unfold d area; exact_mod_cast hd'
    have hn : 1 ≤ area A B := by unfold area; rw [hN]; exact_mod_cast (show 1 ≤ N by omega)
    have cost := splitCost (by unfold w area; positivity) (by unfold u area; positivity)
      (by unfold v area; positivity) hd hn eq prod (by linarith : 1 ≤ 4*t) hK hC
    have sm := mul_le_mul_of_nonneg_left (step A B Z hp) (show 0 ≤ t by linarith)
    unfold w u v d at cost eq
    linarith only [cost, sm, iw, iu, iv, congrArg (fun x => C*x) eq]

end CoprimeFibers

open CoprimeFibers
open scoped Pointwise

private lemma denseBound (m : ℕ) (hm : 1 ≤ m) (K C : ℝ)
    (hK : K = exp (4*(32*(m : ℝ)))) (hC : C = (4*(32*(m : ℝ)))^2 * (K+1))
    (S : Finset ℤ) (E : Finset (ℤ × ℤ)) (sub : E ⊆ pairs S S)
    (hd : S.card^2 ≤ 8 * E.card)
    (hf : ∀ q ∈ E, S.card < (fiber S S (q.1*q.2)).card ^ m) :
    (S.card : ℝ) ≤ exp C := by
  rcases S.eq_empty_or_nonempty with h0 | hs
  · simp [h0, (exp_pos C).le]
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hs
  have hn' : (0 : ℝ) < S.card := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let f : ℤ × ℤ → ℤ := fun q => q.1*q.2
  let Z := (pairs S S).image f
  let W : ℤ × ℤ → ℝ := fun q => log (count S S (f q))
  have pos (q : ℤ × ℤ) (hq : q ∈ pairs S S) : 1 ≤ count S S (f q) := by
    unfold count
    exact_mod_cast (show 1 ≤ (fiber S S (f q)).card from card_pos.mpr
      ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩)
  have eq : ∑ q ∈ pairs S S, W q = mass S S Z := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := Z) (fun q hq => mem_image_of_mem f hq) W]
    unfold mass
    apply sum_congr rfl
    intro z _
    calc
      _ = ∑ _q ∈ fiber S S z, log (count S S z) := by
        apply sum_congr rfl
        intro q hq
        unfold W
        rw [show f q = z from (mem_filter.mp hq).2]
      _ = phi (count S S z) := by rw [sum_const, nsmul_eq_mul]; rfl
  have lower : (E.card : ℝ) * log S.card ≤ (m : ℝ) * mass S S Z := by
    calc
      _ = ∑ _q ∈ E, log (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ E, (m : ℝ) * W q := by
        apply sum_le_sum
        intro q hq
        unfold W
        rw [← log_pow]
        apply log_le_log hn'
        unfold count f
        exact_mod_cast (hf q hq).le
      _ ≤ ∑ q ∈ pairs S S, (m : ℝ) * W q := by
        apply sum_le_sum_of_subset_of_nonneg sub
        exact fun q hq _ => mul_nonneg (by positivity) (log_nonneg (pos q hq))
      _ = _ := by rw [← mul_sum, eq]
  have up := CoprimeFibers.entropy Z (32*(m : ℝ)) (by linarith) K C hK hC S S
  have ar : area S S = (S.card : ℝ)^2 := by simp [area,sq]
  unfold phi at up
  rw [ar, log_pow] at up
  norm_num at up
  have dens : (S.card : ℝ)^2 ≤ 8 * E.card := by exact_mod_cast hd
  apply (log_le_iff_le_exp hn').mp
  apply le_of_mul_le_mul_left _ (show 0 < (S.card : ℝ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right dens (log_nonneg hn), lower, up,
    mul_nonneg (sq_nonneg (S.card : ℝ)) (log_nonneg hn)]

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  let K := exp (4*(32*(m : ℝ)))
  let C := (4*(32*(m : ℝ)))^2 * (K+1)
  obtain ⟨D,hD⟩ := exists_nat_gt (exp C)
  have hd : 0 < D := by exact_mod_cast (exp_pos C).trans hD
  refine ⟨D^2, by positivity, ?_⟩
  intro S M _ _ hsum _ _ _ hmany
  let E := (pairs S S).filter fun p =>
    S.card < ((S ×ˢ S).filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (fiber S S (p.1*p.2)).card ^ m
  have bound := denseBound m hm K C rfl rfl S E (filter_subset _ _) hmany
    (fun _ h => (mem_filter.mp h).2.2)
  have nD : S.card ≤ D := by exact_mod_cast bound.trans hD.le
  rcases S.eq_empty_or_nonempty with he | hs
  · rw [he, card_empty, zero_pow (by omega : 2*m-1 ≠ 0)]
    exact Nat.zero_le _
  have hmpos : 1 ≤ M := (card_pos.mpr (hs.add hs)).trans_le hsum
  calc
    S.card ^ (2*m-1) ≤ S.card ^ (2*m) := Nat.pow_le_pow_right (card_pos.mpr hs) (by omega)
    _ = (S.card^2)^m := pow_mul _ _ _
    _ ≤ (D^2*M)^m := Nat.pow_le_pow_left ((Nat.pow_le_pow_left nD 2).trans
      (by simpa using Nat.mul_le_mul_left (D^2) hmpos)) m
