import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1

/-!
# Root-Parity Split (`Even m` vs. `Odd m`) for `Erdos1108.erdos_1108.parts.i.R1.H1.R1.H2`

Unconditionally proves that for every `a = ∑ n ∈ S, n! = m ^ 2` whose small part
`s₀ = ∑ n ∈ S.filter (· < 7), n!` lies in `{0, 1, 9, 25, 121, 144, 721, 729, 841, 865}`:
since `7! = 5040` is divisible by `2`, every factorial `n!` with `n ≥ 7` is even, so `a` has the
exact same parity as `s₀`!
- When `Even m`, `s₀` must be even, forcing `s₀ ∈ {0, 144}` (2 residues instead of 10)!
- When `Odd m`, `s₀` must be odd, forcing `s₀ ∈ {1, 9, 25, 121, 721, 729, 841, 865}` (8 residues)!

Splits `Erdos1108.erdos_1108.parts.i.R1.H1.R1.H2` cleanly into:
- `H1`: even squares (`Even m`, `s₀ ∈ {0, 144}`);
- `H2`: odd squares (`Odd m`, `s₀ ∈ {1, 9, 25, 121, 721, 729, 841, 865}`).
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1_H2_R2

private lemma two_dvd_large_part (S : Finset ℕ) :
    2 ∣ ∑ n ∈ S.filter (fun n => ¬ n < 7), n.factorial := by
  refine Finset.dvd_sum fun n hn => ?_
  have h7 : 7 ≤ n := by
    have := (Finset.mem_filter.mp hn).2
    omega
  exact Nat.dvd_factorial (by omega) (by omega)

/-- Even squares (`Even m`), forcing the small part mod `7!` into `{0, 144}`. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ a = ∑ n ∈ S, n.factorial ∧
    (∑ n ∈ S.filter (· < 7), n.factorial) ∈ ({0, 144} : Finset ℕ) ∧
    ∃ m : ℕ, Even m ∧ m ^ 2 = a}

/-- Odd squares (`Odd m`), forcing the small part mod `7!` into
`{1, 9, 25, 121, 721, 729, 841, 865}`. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ a = ∑ n ∈ S, n.factorial ∧
    (∑ n ∈ S.filter (· < 7), n.factorial) ∈ ({1, 9, 25, 121, 721, 729, 841, 865} : Finset ℕ) ∧
    ∃ m : ℕ, Odd m ∧ m ^ 2 = a}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1.H2 := by
  intro hev hodd
  refine (hev.union hodd).subset ?_
  rintro a ⟨S, hS, ha, hmem, m, hm⟩
  have hsplit : ∑ n ∈ S, n.factorial =
      (∑ n ∈ S.filter (· < 7), n.factorial) + (∑ n ∈ S.filter (fun n => ¬ n < 7), n.factorial) :=
    (Finset.sum_filter_add_sum_filter_not S (· < 7) Nat.factorial).symm
  obtain ⟨k, hk⟩ := two_dvd_large_part S
  rcases Nat.even_or_odd m with hm_ev | hm_odd
  · left
    refine ⟨S, hS, ha, ?_, m, hm_ev, hm⟩
    obtain ⟨r, rfl⟩ := hm_ev
    have ha_ev : a % 2 = 0 := by
      have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
      omega
    have hs_ev : (∑ n ∈ S.filter (· < 7), n.factorial) % 2 = 0 := by omega
    revert hs_ev
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega
  · right
    refine ⟨S, hS, ha, ?_, m, hm_odd, hm⟩
    obtain ⟨r, rfl⟩ := hm_odd
    have ha_odd : a % 2 = 1 := by
      have : (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + 2 * r) + 1 := by ring
      omega
    have hs_odd : (∑ n ∈ S.filter (· < 7), n.factorial) % 2 = 1 := by omega
    revert hs_odd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1_H2_R2
