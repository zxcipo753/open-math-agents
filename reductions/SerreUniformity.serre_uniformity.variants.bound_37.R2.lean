import FormalConjectures.Paper.SerreUniformity

/-!
# Reduce Serre's explicit uniformity conjecture (`p > 37`) via the Lemos–Tate `j`-invariant integrality dichotomy

Proves directly that every prime `p > 37` satisfies `41 ≤ p` and `Odd p`, and decomposes non-CM
elliptic curves over `ℚ` according to whether the `j`-invariant is non-integral (`1 < E.j.den`,
`H1`, where `E` has potential multiplicative reduction at primes dividing `E.j.den` and Tate
uniformization produces inertia transvections) versus integral (`E.j.den = 1`, `H2`, potentially
good reduction everywhere).
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R2

open SerreUniformity

private theorem prime_ge_41_of_gt_37 {p : ℕ} (hp : p.Prime) (hgt : 37 < p) : 41 ≤ p := by
  by_contra hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private theorem odd_of_prime_ge_41 {p : ℕ} (hp : p.Prime) (h41 : 41 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact Nat.odd_iff.mpr hodd

private theorem j_den_eq_one_iff_exists_int (q : ℚ) : q.den = 1 ↔ ∃ z : ℤ, q = z := by
  constructor
  · intro h1
    refine ⟨q.num, ?_⟩
    rw [← Rat.num_div_den q, h1]
    simp
  · rintro ⟨z, rfl⟩
    simp

/-- Non-integral `j`-invariant regime (`1 < E.j.den`): potential multiplicative reduction at primes
dividing `E.j.den` gives surjectivity of mod-`p` Galois representations for all primes `p ≥ 41`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants → 1 < E.j.den →
    ∀ p : ℕ, p.Prime → 41 ≤ p → Odd p → HasFullTorsionAction E p

/-- Integral `j`-invariant regime (`∃ z : ℤ, E.j = z`): potentially good reduction everywhere
gives surjectivity of mod-`p` Galois representations for all primes `p ≥ 41`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants → (∃ z : ℤ, E.j = z) →
    ∀ p : ℕ, p.Prime → 41 ≤ p → Odd p → HasFullTorsionAction E p

theorem main : H1 → H2 → type_of% @SerreUniformity.serre_uniformity.variants.bound_37 := by
  intro h1 h2 E _ hncm p hp hgt
  have h41 : 41 ≤ p := prime_ge_41_of_gt_37 hp hgt
  have hodd : Odd p := odd_of_prime_ge_41 hp h41
  by_cases hden : E.j.den = 1
  · exact h2 E hncm ((j_den_eq_one_iff_exists_int E.j).mp hden) p hp h41 hodd
  · have hgt1 : 1 < E.j.den := by
      have hpos := E.j.pos
      omega
    exact h1 E hncm hgt1 p hp h41 hodd

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R2
