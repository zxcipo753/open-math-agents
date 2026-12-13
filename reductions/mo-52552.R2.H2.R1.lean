import OMAReductions.R_mo_52552_R2
import Mathlib

/-!
# Solvable, Prime-Power, and Semiprime Elimination & Simple/Non-Simple Split for `mo-52552.R2.H2`

Unconditionally proves:
1. **Solvable-perfect impossibility** (`subsingleton_of_isSolvable_of_perfect`):
   if `commutator G = ⊤`, then `derivedSeries G k = ⊤` for every `k : ℕ`, so any solvable perfect
   group is trivial.
2. **Prime-power and semiprime order elimination** (`not_prime_pow_of_perfect`,
   `not_prime_mul_prime_of_perfect`):
   no nontrivial finite perfect group has order `p ^ k` (via `IsPGroup.isSolvable`) or `p * q`
   for primes `p, q` (via normality of the unique Sylow `max p q`-subgroup and extension closure
   of solvability).
3. **Simple / non-simple decomposition**:
   combining `H1` (uniform higher-homology vanishing bound for finite simple perfect groups of
   order `≥ 60`) and `H2` (uniform higher-homology vanishing bound for non-simple non-solvable
   finite perfect groups of order `≥ 60`) yields `OMA.R_mo_52552_R2.H2` with `N = max N₁ N₂`.
-/

namespace OMA.R_mo_52552_R2_H2_R1

open scoped Classical

/-- Uniform higher-homology vanishing bound for finite simple perfect groups of order `≥ 60`. -/
def H1 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ (G : Type) [Group G] [Finite G], 60 ≤ Nat.card G →
    IsSimpleGroup G → commutator G = ⊤ →
    (∀ i : ℕ, 2 ≤ i → i ≤ N → Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) i)) →
      Subsingleton G

/-- Uniform higher-homology vanishing bound for non-simple non-solvable finite perfect groups of
order `≥ 60`. -/
def H2 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ (G : Type) [Group G] [Finite G], 60 ≤ Nat.card G →
    ¬ Group.IsSolvable G → ¬ IsSimpleGroup G → commutator G = ⊤ →
    (∀ i : ℕ, 2 ≤ i → i ≤ N → Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) i)) →
      Subsingleton G

lemma derivedSeries_eq_top_of_perfect (G : Type*) [Group G] (hperf : commutator G = ⊤) :
    ∀ k : ℕ, derivedSeries G k = ⊤ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [derivedSeries_succ, ih]
    exact hperf

lemma subsingleton_of_isSolvable_of_perfect (G : Type*) [Group G]
    (hsolv : Group.IsSolvable G) (hperf : commutator G = ⊤) : Subsingleton G := by
  obtain ⟨k, hk⟩ := hsolv.solvable
  have htop : (⊤ : Subgroup G) = ⊥ := by
    rw [← derivedSeries_eq_top_of_perfect G hperf k, hk]
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top y
  rw [Subgroup.mem_bot] at hx hy
  rw [hx, hy]

lemma not_prime_pow_of_perfect (G : Type*) [Group G] [Finite G]
    (p k : ℕ) (hp : p.Prime) (hcard : Nat.card G = p ^ k)
    (hperf : commutator G = ⊤) : Subsingleton G := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hpg.isNilpotent
  exact subsingleton_of_isSolvable_of_perfect G inferInstance hperf

lemma isSolvable_of_prime_mul_prime (G : Type*) [Group G] [Finite G]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    Group.IsSolvable G := by
  wlog hle : p ≤ q generalizing p q
  · exact this q p hq hp (by rw [mul_comm]; exact hcard) (by omega)
  by_cases heq : p = q
  · subst heq
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card (by rw [hcard, sq])
    have : Group.IsNilpotent G := hpg.isNilpotent
    exact inferInstance
  · have hlt : p < q := lt_of_le_of_ne hle heq
    have : Fact q.Prime := ⟨hq⟩
    let : Fintype G := Fintype.ofFinite G
    have hq_not_dvd_p : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt hp.pos hlt
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q G))
    have hP_card : Nat.card P = q := by
      have h1 := P.card_eq_multiplicity
      rw [hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero] at h1
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self hq] at h1
      have hpq : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_p
      rw [hpq, zero_add, pow_one] at h1
      exact h1
    have hP_idx : P.toSubgroup.index = p := by
      have hm := Subgroup.card_mul_index P.toSubgroup
      rw [hP_card, hcard] at hm
      exact Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_comm] using hm)
    have hcard_sylow : Nat.card (Sylow q G) = 1 := by
      have hdvd : Nat.card (Sylow q G) ∣ p := by
        have h1 := P.card_dvd_index
        rwa [hP_idx] at h1
      have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact h1
      · rw [hp_eq] at hmod
        have hrem : p % q = 1 % q := hmod
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq.one_lt] at hrem
        exact False.elim (hp.ne_one hrem)
    have : Subsingleton (Sylow q G) :=
      Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard_sylow)
    have : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
    have : Group.IsNilpotent P.toSubgroup := P.2.isNilpotent
    have : Group.IsSolvable P.toSubgroup := inferInstance
    have hQ_card : Nat.card (G ⧸ P.toSubgroup) = p := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup P.toSubgroup] at hcard
      rw [hP_card] at hcard
      exact Nat.eq_of_mul_eq_mul_right hq.pos hcard
    have : Fact p.Prime := ⟨hp⟩
    have hQp : IsPGroup p (G ⧸ P.toSubgroup) :=
      IsPGroup.of_card (by rw [hQ_card, pow_one])
    have : Group.IsNilpotent (G ⧸ P.toSubgroup) := hQp.isNilpotent
    have : Group.IsSolvable (G ⧸ P.toSubgroup) := inferInstance
    exact Group.isSolvable_of_ker_le_range (Subgroup.subtype P.toSubgroup)
      (QuotientGroup.mk' P.toSubgroup)
      (by intro x hx; rw [QuotientGroup.ker_mk'] at hx; exact ⟨⟨x, hx⟩, rfl⟩)

lemma not_prime_mul_prime_of_perfect (G : Type*) [Group G] [Finite G]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q)
    (hperf : commutator G = ⊤) : Subsingleton G :=
  subsingleton_of_isSolvable_of_perfect G (isSolvable_of_prime_mul_prime G p q hp hq hcard) hperf

theorem main : H1 → H2 → OMA.R_mo_52552_R2.H2 := by
  rintro ⟨N₁, hN₁, h1⟩ ⟨N₂, hN₂, h2⟩
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left N₁ N₂), ?_⟩
  intro G _ _ hcard hperf hhom
  by_cases hsolv : Group.IsSolvable G
  · exact subsingleton_of_isSolvable_of_perfect G hsolv hperf
  · by_cases hsimp : IsSimpleGroup G
    · exact h1 G hcard hsimp hperf (fun i hi1 hi2 =>
        hhom i hi1 (le_trans hi2 (le_max_left N₁ N₂)))
    · exact h2 G hcard hsolv hsimp hperf (fun i hi1 hi2 =>
        hhom i hi1 (le_trans hi2 (le_max_right N₁ N₂)))

end OMA.R_mo_52552_R2_H2_R1
