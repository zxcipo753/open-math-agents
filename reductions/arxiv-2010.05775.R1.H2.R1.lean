import OMAReductions.R_arxiv_2010_05775_R1

/-!
Clear a common denominator d and sieve the positive values of
n d⁴ - a u⁴ - b v⁴. The small-prime input counts triples, with
multiplicity for equal values. The large-prime input counts incidences,
so one triple with several obstructions contributes several times.
-/

namespace OMA.R_arxiv_2010_05775_R1_H2_R1

open Finset

/-- A lower bound along unbounded box sizes after sieving through X. -/
def H1 : Prop :=
  ∀ a b n : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Odd n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
  let rem (t : ℕ × ℕ × ℕ) := n * t.1^4 - (a * t.2.1^4 + b * t.2.2^4)
  let bad (r : ℕ) := r.primeFactors.filter fun p =>
    p % 4 = 3 ∧ ¬ Even (padicValNat p r)
  let pool (X : ℕ) := ((Icc 1 X) ×ˢ (Icc 0 X) ×ˢ (Icc 0 X)).filter fun t =>
    0 < rem t ∧ ∀ p ∈ bad (rem t), X < p
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧ X^2 ≤ (pool X).card

/-- A first moment bound for the remaining prime obstructions. -/
def H2 : Prop :=
  ∀ a b n : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Odd n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
  let rem (t : ℕ × ℕ × ℕ) := n * t.1^4 - (a * t.2.1^4 + b * t.2.2^4)
  let bad (r : ℕ) := r.primeFactors.filter fun p =>
    p % 4 = 3 ∧ ¬ Even (padicValNat p r)
  let pool (X : ℕ) := ((Icc 1 X) ×ˢ (Icc 0 X) ×ˢ (Icc 0 X)).filter fun t =>
    0 < rem t ∧ ∀ p ∈ bad (rem t), X < p
  ∃ B : ℕ, ∀ X : ℕ, B < X →
    10 * (∑ t ∈ pool X, ((bad (rem t)).filter fun p => X < p).card) ≤ 9 * (pool X).card

theorem main : H1 → H2 → OMA.R_arxiv_2010_05775_R1.H2 := by
  intro supply tailBound a b n ha hb hc ho hns
  let rem (t : ℕ × ℕ × ℕ) := n * t.1^4 - (a * t.2.1^4 + b * t.2.2^4)
  let bad (r : ℕ) := r.primeFactors.filter fun p =>
    p % 4 = 3 ∧ ¬ Even (padicValNat p r)
  let pool (X : ℕ) := ((Icc 1 X) ×ˢ (Icc 0 X) ×ˢ (Icc 0 X)).filter fun t =>
    0 < rem t ∧ ∀ p ∈ bad (rem t), X < p
  obtain ⟨B,hB⟩ := tailBound a b n ha hb hc ho hns
  obtain ⟨X,hX,hsize⟩ := supply a b n ha hb hc ho hns B
  let count (t : ℕ × ℕ × ℕ) := ((bad (rem t)).filter fun p => X < p).card
  have ht : 10 * (∑ t ∈ pool X, count t) ≤ 9 * (pool X).card := hB X hX
  have hs : X^2 ≤ (pool X).card := hsize
  have clean : ∃ t ∈ pool X, count t = 0 := by
    by_contra! h
    have hle : (pool X).card ≤ ∑ t ∈ pool X, count t := by
      calc
        _ = ∑ _t ∈ pool X, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun t hmem => Nat.one_le_iff_ne_zero.mpr (h t hmem)
    have hp : 0 < X^2 := pow_pos (Nat.zero_lt_of_lt hX) _
    omega
  obtain ⟨⟨d,u,v⟩,hmem,hzero⟩ := clean
  obtain ⟨hbox,hpos,hlarge⟩ := mem_filter.mp hmem
  have hd : 0 < d := (mem_Icc.mp (mem_product.mp hbox).1).1
  have squares : ∃ y z : ℕ, rem (d,u,v) = y^2 + z^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hp3
    by_contra hodd
    have hbad : p ∈ bad (rem (d,u,v)) := mem_filter.mpr ⟨hp,hp3,hodd⟩
    have hpos' : 0 < count (d,u,v) :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hbad,hlarge p hbad⟩⟩
    exact hpos'.ne' hzero
  obtain ⟨y,z,hyz⟩ := squares
  change 0 < n*d^4 - (a*u^4 + b*v^4) at hpos
  change n*d^4 - (a*u^4 + b*v^4) = y^2 + z^2 at hyz
  have eq : n*d^4 = a*u^4 + b*v^4 + y^2 + z^2 := by omega
  have eq' : (n : ℚ)*d^4 = (a : ℚ)*u^4 + (b : ℚ)*v^4 + (y : ℚ)^2 + (z : ℚ)^2 := by
    exact_mod_cast eq
  have hd' : (d : ℚ) ≠ 0 := by positivity
  refine ⟨(u : ℚ)/d, (v : ℚ)/d, (y : ℚ)/d^2, (z : ℚ)/d^2, ?_⟩
  field_simp
  exact eq'

end OMA.R_arxiv_2010_05775_R1_H2_R1
