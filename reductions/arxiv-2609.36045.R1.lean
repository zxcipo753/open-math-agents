import OMAStatements.S_arxiv_2609_36045

/-!
# Intersecting two sets of primes of relative density one

For the lower weight it suffices to exclude zero traces, provided the
trace bound puts every nonzero trace strictly between minus p and p.
The two density estimates need no independence assumption.
-/

namespace OMA.R_arxiv_2609_36045_R1

open OMA.S_arxiv_2609_36045 Filter Set

/-- The weight four form and its individual ordinary density. -/
def H1 : Prop :=
  ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 14) 4) (a : ℕ → ℤ),
    (∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = (a n : ℂ)) ∧
    HasCoefficients a [1, -2, 8, 4, -14, -16, -7, -8] ∧
    Tendsto (fun N : ℕ =>
      ({p : ℕ | p ≤ N ∧ p.Prime ∧ 5 < p ∧ p ≠ 7 ∧ ¬ (p : ℤ) ∣ a p}.ncard : ℝ) /
        ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ)) atTop (nhds 1)

/-- The weight two form with small traces and density one nonvanishing. -/
def H2 : Prop :=
  ∃ (g : CuspForm (CongruenceSubgroup.Gamma0 14) 2) (b : ℕ → ℤ),
    (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n = (b n : ℂ)) ∧
    HasCoefficients b [1, -1, -2, 1] ∧
    (∀ p : ℕ, p.Prime → 5 < p → p ≠ 7 → (b p).natAbs < p) ∧
    Tendsto (fun N : ℕ =>
      ({p : ℕ | p ≤ N ∧ p.Prime ∧ b p ≠ 0}.ncard : ℝ) /
        ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ)) atTop (nhds 1)

lemma counting {A B D P : Set ℕ} (hP : P.Finite) (ha : A ⊆ P) (hb : B ⊆ P)
    (hd : A ∩ B ⊆ D) (hp : D ⊆ P) (hne : P.Nonempty) :
    (A.ncard : ℝ) / P.ncard + (B.ncard : ℝ) / P.ncard - 1 ≤
      (D.ncard : ℝ) / P.ncard ∧ (D.ncard : ℝ) / P.ncard ≤ 1 := by
  have pos : 0 < (P.ncard : ℝ) := by exact_mod_cast (ncard_pos hP).mpr hne
  have eq := ncard_union_add_ncard_inter A B (hP.subset ha) (hP.subset hb)
  have le := ncard_le_ncard (union_subset ha hb) hP
  have li := ncard_le_ncard hd (hP.subset hp)
  constructor
  · rw [← add_div, sub_le_iff_le_add, ← div_self pos.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show A.ncard + B.ncard ≤
      D.ncard + P.ncard by omega)) pos.le
  · rw [div_le_one pos]
    exact_mod_cast ncard_le_ncard hp hP

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_36045.main := by
  rintro ⟨f, a, hf, ha, da⟩ ⟨g, b, hg, hb, bound, db⟩
  refine ⟨f, g, a, b, hf, hg, ha, hb, ?_⟩
  have lim := (da.add db).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at lim
  have both := fun (N : ℕ) (hN : 2 ≤ N) =>
    counting (P := {p : ℕ | p ≤ N ∧ p.Prime})
      (A := {p : ℕ | p ≤ N ∧ p.Prime ∧ 5 < p ∧ p ≠ 7 ∧ ¬ (p : ℤ) ∣ a p})
      (B := {p : ℕ | p ≤ N ∧ p.Prime ∧ b p ≠ 0})
      (D := {p : ℕ | p ≤ N ∧ p.Prime ∧ 5 < p ∧ p ≠ 7 ∧ ¬ (p : ℤ) ∣ a p * b p})
      ((finite_Iic N).subset fun _ h => h.1)
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => ⟨h.1, h.2.1⟩)
      (by
        rintro p ⟨⟨hle, prime, large, good, first⟩, _, _, nz⟩
        refine ⟨hle, prime, large, good, fun h => ?_⟩
        have pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp prime
        exact nz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
          ((pr.dvd_or_dvd h).resolve_left first) (by simpa using bound p prime large good)))
      (fun _ h => ⟨h.1, h.2.1⟩) ⟨2, hN, Nat.prime_two⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    ((eventually_ge_atTop 2).mono fun n hn => (both n hn).1)
    ((eventually_ge_atTop 2).mono fun n hn => (both n hn).2)

end OMA.R_arxiv_2609_36045_R1
