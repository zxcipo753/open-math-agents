import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1
import Mathlib

/-!
# Uniform lists for the XOR game on random tapes

A move consists of 6(m+1) tapes of length m. Two moves play by running the
verifier on all pairwise XORs and taking a strict majority. A stable move
forces the same output against every opponent, separately for every input
of the given length. Stability can be tested for failure by exhibiting one
input and two opponents.

We prove that more than half the moves are stable under the common-tape
promise. Weight each bad tape by three and each good tape by one, then sum
products of weights over moves. This bounds failures of strict majority
even after a union bound over all translations. A move surviving every
translation forces the correct answer in either position.

The open hitting step only asks for a list containing a stable move in
this dense case. It need not identify one or approximate acceptance rates.
The other step concerns polynomial time evaluation of a finite game.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1

open Finset ComplexityTheory


/-- A strict majority of moves retain a strict majority of good tapes
after every common XOR translation. -/
private theorem many_moves {m : ℕ} (good : Finset (Fin m → Bool))
    (hg : 3 * 2 ^ m ≤ 4 * good.card) :
    let k := 3 * (m + 1) * 2
    let S := Fin m → Bool
    Fintype.card (Fin k → S) <
      2 * (univ.filter fun a : Fin k → S =>
        ∀ z : S, k < 2 * (univ.filter fun i =>
          (fun l => a i l ^^ z l) ∈ good).card).card := by
  classical
  let S := Fin m → Bool
  let d := 3 * (m + 1)
  let k := d * 2
  let N := 2 ^ m
  let w := fun x : S => if x ∈ good then 1 else 3
  have hN : Fintype.card S = N := by simp [S, N]
  have hsum : 2 * (∑ x, w x) ≤ 3 * N := by
    have he (x : S) : w x + 2 * (if x ∈ good then 1 else 0) = 3 := by
      unfold w
      split <;> decide
    have h := sum_congr (s₁ := univ) rfl (fun x _ => he x)
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, hN] at h
    simp only [filter_mem_eq_inter, univ_inter, Nat.cast_id, smul_eq_mul] at h
    change 3 * N ≤ 4 * good.card at hg
    omega
  let B := fun z : S => univ.filter fun a : Fin k → S =>
    ¬ k < 2 * (univ.filter fun i => (fun l => a i l ^^ z l) ∈ good).card
  have oneShift (z : S) : (B z).card * 3 ^ d ≤ (∑ x, w x) ^ k := by
    let e : S ≃ S := Equiv.mk (fun x l => x l ^^ z l) (fun x l => x l ^^ z l)
      (by intro x; funext l; simp)
      (by intro x; funext l; simp)
    let W := fun a : Fin k → S => ∏ i, w (e (a i))
    have hW (a : Fin k → S) (ha : a ∈ B z) : 3 ^ d ≤ W a := by
      have h := (mem_filter.mp ha).2
      change ¬ k < 2 * (univ.filter fun i => e (a i) ∈ good).card at h
      have hcard := card_filter_add_card_filter_not (s := univ)
        (fun i => e (a i) ∈ good)
      rw [card_univ, Fintype.card_fin] at hcard
      unfold W w
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      apply Nat.pow_le_pow_right (by decide)
      have hk : k = d * 2 := rfl
      omega
    calc
      _ = ∑ _a ∈ B z, 3 ^ d := by simp
      _ ≤ ∑ a ∈ B z, W a := sum_le_sum hW
      _ ≤ ∑ a, W a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = ∏ _i : Fin k, ∑ x, w (e x) :=
        (Fintype.prod_sum (fun (_ : Fin k) (x : S) => w (e x))).symm
      _ = _ := by rw [e.sum_comp]; simp
  let bad := univ.biUnion B
  have hub : bad.card * 3 ^ d ≤ N * (∑ x, w x) ^ k := by
    calc
      _ ≤ (∑ z, (B z).card) * 3 ^ d := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ z, (B z).card * 3 ^ d := sum_mul _ _ _
      _ ≤ ∑ _z : S, (∑ x, w x) ^ k := sum_le_sum fun z _ => oneShift z
      _ = _ := by rw [sum_const, card_univ, hN, smul_eq_mul]
  -- The per-block ratio after allowing for translations is 54/64.
  have hratio : 2 * N * 3 ^ k < 3 ^ d * 2 ^ k := by
    change 2 * 2 ^ m * 3 ^ (3 * (m + 1) * 2) < 3 ^ (3 * (m + 1)) * 2 ^ (3 * (m + 1) * 2)
    rw [← pow_succ', mul_right_comm 3 (m + 1) 2, pow_mul 3 (3 * 2), pow_mul 3 3 (m + 1), pow_mul 2 (3 * 2),
      ← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hbad : 2 * bad.card < Fintype.card (Fin k → S) := by
    rw [Fintype.card_fun, Fintype.card_fin, hN]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (3 ^ d * 2 ^ k))
    calc
      _ = 2 * (bad.card * 3 ^ d) * 2 ^ k := by ring
      _ ≤ 2 * (N * (∑ x, w x) ^ k) * 2 ^ k := by gcongr
      _ = 2 * N * (2 * (∑ x, w x)) ^ k := by rw [mul_pow]; ring
      _ ≤ 2 * N * (3 * N) ^ k := by gcongr
      _ = N ^ k * (2 * N * 3 ^ k) := by rw [mul_pow]; ring
      _ < N ^ k * (3 ^ d * 2 ^ k) :=
        Nat.mul_lt_mul_of_pos_left hratio (by unfold N; positivity)
  let P := fun a : Fin k → S =>
    ∀ z : S, k < 2 * (univ.filter fun i => (fun l => a i l ^^ z l) ∈ good).card
  have he : univ.filter (fun a => ¬ P a) = bad := by
    ext a
    simp [P, bad, B]
  have hc := card_filter_add_card_filter_not (s := univ) P
  rw [he, card_univ] at hc
  change Fintype.card (Fin k → S) < 2 * (univ.filter P).card
  omega


private theorem force_vote {m k : ℕ} (hk : 0 < k)
    (good : Finset (Fin m → Bool)) (a b : Fin k → Fin m → Bool)
    (ha : ∀ z : Fin m → Bool, k < 2 * (univ.filter fun i =>
      (fun l => a i l ^^ z l) ∈ good).card)
    (test : (Fin m → Bool) → Bool) (v : Bool)
    (ht : ∀ u ∈ good, test u = v) :
    decide (k * k < 2 * ∑ j, ∑ i, (test (fun l => a i l ^^ b j l)).toNat) = v := by
  let f := fun (j i : Fin k) => test (fun l => a i l ^^ b j l)
  have hrow (j : Fin k) : k < 2 * (univ.filter fun i => f j i = v).card := by
    apply (ha (b j)).trans_le
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, ht _ (mem_filter.mp hi).2⟩
  have hcount (j : Fin k) : ∑ i, (f j i).toNat =
      (univ.filter fun i => f j i = true).card := by
    rw [← Nat.cast_id (univ.filter fun i => f j i = true).card, ← sum_boole]
    exact sum_congr rfl fun i _ => by cases f j i <;> rfl
  change decide (k * k < 2 * ∑ j, ∑ i, (f j i).toNat) = v
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [mul_sum]
  have hkk : k * k = ∑ _j : Fin k, k := by simp
  rw [hkk]
  cases v
  · apply decide_eq_false
    apply not_lt.mpr
    apply sum_le_sum
    intro j _
    rw [hcount]
    have he := card_filter_add_card_filter_not (s := univ) (fun i => f j i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at he
    have := hrow j
    omega
  · apply decide_eq_true
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro j _
    rw [hcount]
    exact hrow j

/-- A polynomial list hitting stable moves when at least half the moves are stable.
The list is indexed by the input length and does not depend on the input. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ × ℕ → List Bool), IsPolyTime G ∧
    ∀ n : ℕ,
      let m := p.eval n
      let k := 3 * (m + 1) * 2
      let A := Fin k → Fin m → Bool
      let play := fun (x : List Bool) (a b : A) => decide (k * k <
        2 * ∑ j, ∑ i, (R (x, List.ofFn fun l => a i l ^^ b j l)).toNat)
      let stable := fun a : A => ∀ x : Fin n → Bool, ∀ b c : A,
        play (List.ofFn x) a b = play (List.ofFn x) a c
      Fintype.card A ≤ 2 * (univ.filter stable).card →
        ∃ r : Fin (q.eval n), stable (fun i l =>
          (G (List.replicate n false, r.val, i.val))[l.val]?.getD false)

/-- Polynomial time evaluation of the finite game on the generated moves.
Accept when one listed row wins against every listed column. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (G : List Bool × ℕ × ℕ → List Bool), IsPolyTime R → IsPolyTime G →
    IsPolyTime (fun x : List Bool =>
      let n := x.length
      let m := p.eval n
      let k := 3 * (m + 1) * 2
      let move := fun (r : Fin (q.eval n)) (i : Fin k) (l : Fin m) =>
        (G (List.replicate n false, r.val, i.val))[l.val]?.getD false
      decide (∃ r, ∀ s, k * k < 2 * ∑ j, ∑ i,
        (R (x, List.ofFn fun l => move r i l ^^ move s j l)).toNat))



theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H2 := by
  rintro hit evaluate L ⟨p, R, hR, hcommon⟩
  obtain ⟨q, G, hG, hhit⟩ := hit p R hR
  change IsPolyTime L
  convert evaluate p q R G hR hG using 1
  funext x
  let n := x.length
  let m := p.eval n
  let k := 3 * (m + 1) * 2
  let A := Fin k → Fin m → Bool
  let move := fun (r : Fin (q.eval n)) (i : Fin k) (l : Fin m) =>
    (G (List.replicate n false, r.val, i.val))[l.val]?.getD false
  let play := fun (y : List Bool) (a b : A) => decide (k * k <
    2 * ∑ j, ∑ i, (R (y, List.ofFn fun l => a i l ^^ b j l)).toNat)
  let stable := fun a : A => ∀ y : Fin n → Bool, ∀ b c : A,
    play (List.ofFn y) a b = play (List.ofFn y) a c
  let good := univ.filter fun u : Fin m → Bool =>
    ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn u) = L (List.ofFn y)
  let robust := fun a : A => ∀ z : Fin m → Bool,
    k < 2 * (univ.filter fun i => (fun l => a i l ^^ z l) ∈ good).card
  have hmany : Fintype.card A < 2 * (univ.filter robust).card :=
    many_moves good (hcommon n)
  have force (a : A) (ha : robust a) (y : Fin n → Bool) (b : A) :
      play (List.ofFn y) a b = L (List.ofFn y) :=
    force_vote (by unfold k; omega) good a b ha
      (fun u => R (List.ofFn y, List.ofFn u)) _ (fun _ hu => (mem_filter.mp hu).2 y)
  have hsub : univ.filter robust ⊆ univ.filter stable := by
    intro a ha
    have h := force a (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, fun y b c => (h y b).trans (h y c).symm⟩
  obtain ⟨r, hr⟩ := hhit n (hmany.le.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
  change stable (move r) at hr
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (univ.filter robust).card by omega)
  have symm (b c : A) : play x b c = play x c b := by
    unfold play
    rw [sum_comm]
    simp_rw [Bool.xor_comm (b _ _) (c _ _)]
  have win (b : A) : play x (move r) b = L x := by
    have hab := hr x.get b a
    have hac := force a (mem_filter.mp ha).2 x.get (move r)
    rw [List.ofFn_get] at hab hac
    exact hab.trans ((symm _ _).trans hac)
  change L x = decide (∃ t, ∀ s, k * k < 2 * ∑ j, ∑ i,
    (R (x, List.ofFn fun l => move t i l ^^ move s j l)).toNat)
  cases h : L x
  · symm
    apply decide_eq_false
    rintro ⟨t, ht⟩
    have he : play x (move t) (move r) = true := decide_eq_true (ht r)
    rw [symm, win, h] at he
    contradiction
  · symm
    apply decide_eq_true
    exact ⟨r, fun s => of_decide_eq_true ((win (move s)).trans h)⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1
