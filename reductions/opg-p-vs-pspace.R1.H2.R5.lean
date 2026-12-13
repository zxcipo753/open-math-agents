import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# The padding argument for the alternating bit game: `EXP ≠ EXPSPACE` implies `R1.H2`

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ d + d)` (with `n` the bit length of the input) defines a language outside `P`, i.e.
`P ≠ PSPACE` in the alternating characterisation of the statement. This step proves the classical
upward translation by padding: if every polynomial-horizon game language is in `P`, then every
exponential-horizon game language is in deterministic exponential time. Contrapositively, an
exponential-horizon game language outside `EXP` gives `R1.H2`. That separation is `H1`; by the
alternating characterisation `AEXPTIME = EXPSPACE` (Chandra–Kozen–Stockmeyer), it is the open
separation `EXPSPACE ⊄ EXP`.

The exponential-horizon game of `H1`: for `k d : ℕ` and a polynomial-time referee `V`, the input
`x` of bit length `n` is played for `2 * ((N + 1) ^ d + d)` rounds with `N = 2 ^ n ^ (k + 1)`, and
the first player wins iff `V ⟨x, r⟩` for the code `r` of the play. `EXP` is the class of
languages decided by a multi-stack Turing machine (`Turing.TM2ComputableInTime`, same encodings
as `InP`) in time `2 ^ q(n)` for a polynomial `q`.

The proof of `main`. Pad `x` to `y = 2 ^ N + x`. Since `x < 2 ^ N`, `y` has bit length exactly
`N + 1` and `x = y - 2 ^ log₂ y` (strip the leading bit). So the exponential-horizon game on `x`
is literally the polynomial-horizon game of degree `d` on `y`, with the referee
`V' ⟨y, r⟩ = V ⟨y - 2 ^ log₂ y, r⟩`. `V'` is polynomial-time (`H2`: unpair, strip the leading
bit, pair, run `V`; `⟨x, r⟩` is no longer than `⟨y, r⟩`). If `R1.H2` failed, the degree-`d`
game language `L'` of `V'` would be in `P`. Deciding the original language then means writing
down `2 ^ N + x`, which takes exponential time, and running the polynomial-time decider of `L'`
on it, which takes time polynomial in `N`: this is `H3`. So the exponential-horizon game language
is in `EXP`, contradicting `H1`.

`H2` and `H3` are closure properties of the Turing-machine model; `H1` is the open core.
The arithmetic of the padding (`pad_lt`, `log_pad`, `len_pad`) is proved here.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R5

open OMA.S_opg_p_vs_pspace Computability

/-- `EXPSPACE ⊄ EXP`, in the alternating characterisation: for some `k`, `d` and
polynomial-time referee `V`, the game language of horizon `2 * ((N + 1) ^ d + d)` with
`N = 2 ^ n ^ (k + 1)` (`n` the bit length of the input) is not decided by any Turing machine
running in time `2 ^ q(n)` for a polynomial `q`. -/
def H1 : Prop :=
  ∃ (k d : ℕ) (V : ℕ → Bool), InP V ∧
    (fun x : ℕ => gameVal (fun r => V (Nat.pair x r))
        (2 * ((2 ^ (encodeNat x).length ^ (k + 1) + 1) ^ d + d)) []) ∉
      {L : ℕ → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime encodingNatBool.encode encodingBoolBool.encode L),
        ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- The padded referee is polynomial-time: unpair the input into `⟨y, r⟩`, strip the leading
bit of `y`, and run the polynomial-time referee `V` on the re-paired result. -/
def H2 : Prop :=
  ∀ V : ℕ → Bool, InP V →
    InP (fun z : ℕ =>
      V (Nat.pair ((Nat.unpair z).1 - 2 ^ Nat.log 2 (Nat.unpair z).1) (Nat.unpair z).2))

/-- Padding an input `x` to `2 ^ 2 ^ n ^ (k + 1) + x` (`n` the bit length of `x`) and running a
polynomial-time decider on the result takes time `2 ^ q(n)` for some polynomial `q`. -/
def H3 : Prop :=
  ∀ (k : ℕ) (D : ℕ → Bool), InP D →
    (fun x : ℕ => D (2 ^ 2 ^ (encodeNat x).length ^ (k + 1) + x)) ∈
      {L : ℕ → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime encodingNatBool.encode encodingBoolBool.encode L),
        ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

theorem len_encodePosNum (m : PosNum) : (encodePosNum m).length = m.natSize := by
  induction m with
  | one => rfl
  | bit0 m ih => simp [encodePosNum, PosNum.natSize, ih]
  | bit1 m ih => simp [encodePosNum, PosNum.natSize, ih]

/-- The bit length of `n` is `Nat.size n`. -/
theorem len_encodeNat (n : ℕ) : (encodeNat n).length = Nat.size n := by
  have h := Num.natSize_to_nat (n : Num)
  rw [Num.to_of_nat] at h
  rw [← h]
  unfold encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos m => exact len_encodePosNum m

/-- The padding length dominates the input: `x < 2 ^ N` for `N = 2 ^ n ^ (k + 1)`. -/
theorem pad_lt (k x : ℕ) : x < 2 ^ 2 ^ (encodeNat x).length ^ (k + 1) := by
  have h1 : (encodeNat x).length ≤ (encodeNat x).length ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos (encodeNat x).length with h | h
    · rw [h]; exact Nat.zero_le _
    · exact Nat.le_self_pow (Nat.succ_ne_zero k) _
  have h2 : (encodeNat x).length ^ (k + 1) < 2 ^ (encodeNat x).length ^ (k + 1) :=
    Nat.lt_two_pow_self
  have h3 : x < 2 ^ (encodeNat x).length := by
    rw [len_encodeNat]; exact Nat.lt_size_self x
  exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Stripping the leading bit of `2 ^ N + x` recovers `x` when `x < 2 ^ N`. -/
theorem log_pad (N x : ℕ) (hx : x < 2 ^ N) : Nat.log 2 (2 ^ N + x) = N := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_add_right _ _
  · rw [pow_succ]; omega

/-- `2 ^ N + x` has bit length `N + 1` when `x < 2 ^ N`. -/
theorem len_pad (N x : ℕ) (hx : x < 2 ^ N) : (encodeNat (2 ^ N + x)).length = N + 1 := by
  rw [len_encodeNat]
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]; omega
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.le_add_right _ _))

theorem main : H1 → H2 → H3 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro ⟨k, d, V, hV, hnot⟩ h2 h3
  by_contra hne
  have hall : ∀ W : ℕ → Bool, InP W →
      InP (fun y : ℕ =>
        gameVal (fun r => W (Nat.pair y r)) (2 * ((encodeNat y).length ^ d + d)) []) := by
    intro W hW
    by_contra hW'
    exact hne ⟨d, W, hW, hW'⟩
  apply hnot
  convert h3 k _ (hall _ (h2 V hV)) using 1
  funext x
  have hx := pad_lt k x
  simp only [Nat.unpair_pair, log_pad _ x hx, Nat.add_sub_cancel_left, len_pad _ x hx]

end OMA.R_opg_p_vs_pspace_R1_H2_R5
