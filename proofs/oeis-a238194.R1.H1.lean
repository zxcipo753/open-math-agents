import OMAReductions.R_oeis_a238194_R1
import Mathlib

/-! Reduction of the alternating discriminant expression to two modular powers.
We inspect one period per prime. Only 59 and 83 have exceptional residues. -/

namespace OMA.SmallSquareResidues
open OMA.S_oeis_a238194

private def mpow (q : ℕ) : ℕ → ℤ → ℕ → ℤ
  | 0, _, _ => 1
  | s+1, a, n =>
    let w := mpow q s ((a*a) % (q:ℤ)) (n/2)
    if n%2 = 0 then w else (a*w) % (q:ℤ)

private theorem mpow_spec (q : ℕ) (s : ℕ) (a : ℤ) (n : ℕ) (hn : n < 2^s) :
    ((mpow q s a n : ℤ) : ZMod q) = (a : ZMod q)^n := by
  induction s generalizing a n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, mpow]
  | succ s ih =>
    have hhalf : n/2 < 2^s := by rw [pow_succ] at hn; omega
    have h := ih ((a*a) % (q:ℤ)) (n/2) hhalf
    rw [ZMod.intCast_mod, Int.cast_mul, ← sq (a : ZMod q), ← pow_mul] at h
    by_cases e : n%2 = 0
    · rw [mpow, if_pos e, h]
      congr 1; omega
    · rw [mpow, if_neg e, ZMod.intCast_mod, Int.cast_mul, h, ← pow_succ']
      congr 1; omega

private def exceptions (p : ℕ) : List ℕ :=
  if p = 59 then [255,485,526,813,895,1174,1223,1371,2048,2196,2245,2524,2606,2893,2934,3164]
  else if p = 83 then [128,1318,2082,2956,3847,4721,5485,6675] else []

private def delta (p t : ℕ) : ℤ :=
  let n := t+2
  mpow (p*p) 13 n n - mpow (p*p) 13 (1-(n:ℤ)) (n-1)

private theorem delta_spec (p t : ℕ) (h : t+2 < 8192) :
    ((delta p t : ℤ) : ZMod (p*p)) = ((v (t+2) : ℤ) : ZMod (p*p)) := by
  have h1 : t+2 < 2^13 := by omega
  have h2 : t+2-1 < 2^13 := by omega
  simp only [delta, Int.cast_sub, mpow_spec _ _ _ _ h1, mpow_spec _ _ _ _ h2]
  have bridge (z : ZMod (p*p)) (j : ℕ) :
      z^(j+1) - (1-z)^j = z^(j+1) + (-1)^(j+1)*(z-1)^j := by
    have hz : 1-z = (-1)*(z-1) := by ring
    rw [hz, mul_pow, pow_succ (-1)]; ring
  simpa only [v, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_one,
    Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, show t+1+1=t+2 by omega,
    show t+2-1 = t+1 by omega] using bridge ((t+2 : ℕ) : ZMod (p*p)) (t+1)

private def check (p t : ℕ) : Bool :=
  decide (delta p t % ((p*p:ℕ):ℤ) ≠ 0) || (exceptions p).contains t

private def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | s+1, a => block f s a && block f s (a+2^s)

private theorem block_sound (f : ℕ → Bool) (s a t : ℕ)
    (ok : block f s a = true) (lo : a ≤ t) (hi : t < a+2^s) : f t = true := by
  induction s generalizing a with
  | zero => have : t = a := by simpa using (show t = a by simp at hi; omega)
            exact this.symm ▸ ok
  | succ s ih =>
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases hh : t < a+2^s
    · exact ih a h0 lo hh
    · exact ih (a+2^s) h1 (by omega) (by omega)

private def inPeriod (p t : ℕ) := if t < p*(p-1) then check p t else true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table2 : block (inPeriod 2) 1 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table3 : block (inPeriod 3) 3 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table5 : block (inPeriod 5) 5 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table7 : block (inPeriod 7) 6 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table11 : block (inPeriod 11) 7 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table13 : block (inPeriod 13) 8 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table17 : block (inPeriod 17) 9 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table19 : block (inPeriod 19) 9 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table23 : block (inPeriod 23) 9 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table29 : block (inPeriod 29) 10 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table31 : block (inPeriod 31) 10 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table37 : block (inPeriod 37) 11 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table41 : block (inPeriod 41) 11 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table43 : block (inPeriod 43) 11 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table47 : block (inPeriod 47) 12 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table53 : block (inPeriod 53) 12 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table59 : block (inPeriod 59) 12 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table61 : block (inPeriod 61) 12 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table67 : block (inPeriod 67) 13 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table71 : block (inPeriod 71) 13 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table73 : block (inPeriod 73) 13 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem table83 : block (inPeriod 83) 13 0 = true := by decide +kernel

private theorem table (p t : ℕ) (hp : p.Prime) (hn : p ≠ 79) (hbound : p*(p-1) ≤ 7100) (ht : t < p*(p-1)) : check p t = true := by
  have hp85 : p < 85 := by
    by_contra! high
    have h := Nat.mul_le_mul high (show 84 ≤ p-1 by omega)
    omega
  have sieve : ∀ x : Fin 85, x.val.Prime → x.val ≠ 79 → x.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83] : List ℕ) := by decide +kernel
  have hp' := sieve ⟨p, hp85⟩ hp hn
  change p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83] : List ℕ) at hp'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht' : t < 2 := ht
    simpa [inPeriod, ht] using block_sound _ 1 0 t table2 (Nat.zero_le _) (by omega)
  · have ht' : t < 6 := ht
    simpa [inPeriod, ht] using block_sound _ 3 0 t table3 (Nat.zero_le _) (by omega)
  · have ht' : t < 20 := ht
    simpa [inPeriod, ht] using block_sound _ 5 0 t table5 (Nat.zero_le _) (by omega)
  · have ht' : t < 42 := ht
    simpa [inPeriod, ht] using block_sound _ 6 0 t table7 (Nat.zero_le _) (by omega)
  · have ht' : t < 110 := ht
    simpa [inPeriod, ht] using block_sound _ 7 0 t table11 (Nat.zero_le _) (by omega)
  · have ht' : t < 156 := ht
    simpa [inPeriod, ht] using block_sound _ 8 0 t table13 (Nat.zero_le _) (by omega)
  · have ht' : t < 272 := ht
    simpa [inPeriod, ht] using block_sound _ 9 0 t table17 (Nat.zero_le _) (by omega)
  · have ht' : t < 342 := ht
    simpa [inPeriod, ht] using block_sound _ 9 0 t table19 (Nat.zero_le _) (by omega)
  · have ht' : t < 506 := ht
    simpa [inPeriod, ht] using block_sound _ 9 0 t table23 (Nat.zero_le _) (by omega)
  · have ht' : t < 812 := ht
    simpa [inPeriod, ht] using block_sound _ 10 0 t table29 (Nat.zero_le _) (by omega)
  · have ht' : t < 930 := ht
    simpa [inPeriod, ht] using block_sound _ 10 0 t table31 (Nat.zero_le _) (by omega)
  · have ht' : t < 1332 := ht
    simpa [inPeriod, ht] using block_sound _ 11 0 t table37 (Nat.zero_le _) (by omega)
  · have ht' : t < 1640 := ht
    simpa [inPeriod, ht] using block_sound _ 11 0 t table41 (Nat.zero_le _) (by omega)
  · have ht' : t < 1806 := ht
    simpa [inPeriod, ht] using block_sound _ 11 0 t table43 (Nat.zero_le _) (by omega)
  · have ht' : t < 2162 := ht
    simpa [inPeriod, ht] using block_sound _ 12 0 t table47 (Nat.zero_le _) (by omega)
  · have ht' : t < 2756 := ht
    simpa [inPeriod, ht] using block_sound _ 12 0 t table53 (Nat.zero_le _) (by omega)
  · have ht' : t < 3422 := ht
    simpa [inPeriod, ht] using block_sound _ 12 0 t table59 (Nat.zero_le _) (by omega)
  · have ht' : t < 3660 := ht
    simpa [inPeriod, ht] using block_sound _ 12 0 t table61 (Nat.zero_le _) (by omega)
  · have ht' : t < 4422 := ht
    simpa [inPeriod, ht] using block_sound _ 13 0 t table67 (Nat.zero_le _) (by omega)
  · have ht' : t < 4970 := ht
    simpa [inPeriod, ht] using block_sound _ 13 0 t table71 (Nat.zero_le _) (by omega)
  · have ht' : t < 5256 := ht
    simpa [inPeriod, ht] using block_sound _ 13 0 t table73 (Nat.zero_le _) (by omega)
  · have ht' : t < 6806 := ht
    simpa [inPeriod, ht] using block_sound _ 13 0 t table83 (Nat.zero_le _) (by omega)

private def compatible (p n : ℕ) : Bool :=
  !(exceptions p).contains ((n-2)%(p*(p-1))) || decide (n ∈ listed)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem ex59 : block (fun n => if 2 ≤ n && n ≤ 7101 then compatible 59 n else true) 13 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem ex83 : block (fun n => if 2 ≤ n && n ≤ 7101 then compatible 83 n else true) 13 0 = true := by decide +kernel

private theorem transfer (p n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 7101)
    (hx : (exceptions p).contains ((n-2)%(p*(p-1))) = true) : n ∈ listed := by
  by_cases hp : p = 59
  · subst p
    have h := block_sound _ 13 0 n ex59 (Nat.zero_le _) (by omega)
    have hc : compatible 59 n = true := by simpa [lo,hi] using h
    rw [compatible,hx] at hc
    simpa using hc
  by_cases hp' : p = 83
  · subst p
    have h := block_sound _ 13 0 n ex83 (Nat.zero_le _) (by omega)
    have hc : compatible 83 n = true := by simpa [lo,hi] using h
    rw [compatible,hx] at hc
    simpa using hc
  simp [exceptions,hp,hp'] at hx

end OMA.SmallSquareResidues

open OMA.SmallSquareResidues in
theorem OMA.solution : OMA.R_oeis_a238194_R1.H1 := by
  intro n p lo hi hlist hp h79 bound hd
  let t := (n-2)%(p*(p-1))
  have hpp : 0 < p*(p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  have ht : t < p*(p-1) := Nat.mod_lt _ hpp
  have hg := table p t hp h79 bound ht
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p*p)).2 hd
  have hz' : ((delta p t : ℤ) : ZMod (p*p)) = 0 := by
    rw [delta_spec _ _ (by omega)]
    simpa [t, Nat.add_comm] using hz
  have hmod := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p*p)).1 hz')
  change (decide (delta p t % ((p*p:ℕ):ℤ) ≠ 0) || (exceptions p).contains t) = true at hg
  have hx := (Bool.or_eq_true_iff.mp hg).resolve_left (fun e => (of_decide_eq_true e) hmod)
  exact hlist (transfer p n lo hi hx)
