import OMAStatements.S_arxiv_2408_03836
import Mathlib

namespace OMA.R_arxiv_2408_03836_R1
open Polynomial NumberField

/-- The consecutive-square obstruction for a quadratic over the rationals. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Irreducible (X ^ 2 - C ((m ^ 2 + 1 : ℕ) : ℚ))

/-- A first moment bound for the size of the p-torsion subgroup on
arbitrarily late dyadic intervals of exponents. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) →
    let f := fun r : ℕ => X ^ 2 - C ((p ^ (2 * r) + 1 : ℕ) : ℚ)
    ∀ h : ∀ r, Irreducible (f r), ∀ B : ℕ, ∃ N : ℕ, B < N ∧
      (∑ r ∈ Finset.Ico N (2 * N),
        letI : Fact (Irreducible (f r)) := ⟨h r⟩
        Nat.card {x : ClassGroup (RingOfIntegers (AdjoinRoot (f r))) // x ^ p = 1}) ≤ 2 * N

lemma torsion_lower (G : Type) [CommGroup G] [Fintype G] (p : ℕ)
    (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    p ≤ Nat.card {x : G // x ^ p = 1} := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hd
  let f : Fin p → {y : G // y ^ p = 1} := fun i => ⟨x ^ i.val, by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show x ^ p = 1 from hx ▸ pow_orderOf_eq_one x, one_pow]⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := x) _ _ (congrArg Subtype.val h)
    · simpa only [Set.mem_Iio, hx] using i.isLt
    · simpa only [Set.mem_Iio, hx] using j.isLt
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_03836.main := by
  intro irr moment p hp h3 hw
  let f := fun r : ℕ => X ^ 2 - C ((p ^ (2 * r) + 1 : ℕ) : ℚ)
  have hf (r : ℕ) : Irreducible (f r) := by
    unfold f
    rw [Nat.mul_comm 2 r, pow_mul]
    exact irr _ (pow_pos hp.pos _)
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hn, hsum⟩ := moment p hp h3 hw hf (B + 1)
  by_contra hbad
  have hlow : (∑ _r ∈ Finset.Ico N (2 * N), p) ≤ 2 * N := by
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro r hr
    have hr' := (Finset.mem_Ico.mp hr).1
    let : Fact (Irreducible (f r)) := ⟨hf r⟩
    apply torsion_lower _ p hp
    by_contra hd
    exact hbad ⟨r, ⟨by omega, hf r, hd⟩, by omega⟩
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, show 2 * N - N = N by omega] at hlow
  nlinarith

end OMA.R_arxiv_2408_03836_R1
