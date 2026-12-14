import FormalConjectures.ErdosProblems.«770»

/-!
# Unconditional Odd-n Discharge and Mod-4 Even Split of Erdos Problem 770 (Part iii)

Unconditionally proves that for every odd `n`, the greatest prime `p` with `p - 1 ∣ n` is `2`,
which violates `p > n ^ ε` for all sufficiently large `n`. Thus all odd `n` are discharged
directly, leaving singly even (`n % 4 = 2`) and doubly even (`4 ∣ n`) moduli.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R3

open Filter Erdos770

/-- Singly even integers `n ≡ 2 [MOD 4]`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n % 4 = 2 →
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    (p : ℝ) > (n : ℝ) ^ ε → h n = p

/-- Doubly even integers `4 ∣ n`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 4 ∣ n →
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    (p : ℝ) > (n : ℝ) ^ ε → h n = p

private lemma sSup_prime_pred_dvd_of_odd {n : ℕ} (hodd : Odd n) :
    sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} = 2 := by
  have hset : {m : ℕ | m.Prime ∧ m - 1 ∣ n} = {2} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, hdvd⟩
      by_contra hne
      have hm_odd : Odd m := hm.odd_of_ne_two hne
      have h2m : 2 ∣ m - 1 := by
        rcases hm_odd with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      have h2n : 2 ∣ n := h2m.trans hdvd
      rcases hodd with ⟨r, rfl⟩
      omega
    · rintro rfl
      exact ⟨Nat.prime_two, one_dvd n⟩
  rw [hset, csSup_singleton]

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.iii := by
  intro h1 h2 ε hε
  have hpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 2
  filter_upwards [h1 ε hε, h2 ε hε, hpow] with n hn1 hn2 hn2le
  intro _p hp
  rcases Nat.even_or_odd n with hev | hodd
  · rcases hev with ⟨k, rfl⟩
    by_cases hk : Even k
    · rcases hk with ⟨r, rfl⟩
      exact hn2 ⟨r, by omega⟩ hp
    · have hmod : (k + k) % 4 = 2 := by
        rw [Nat.not_even_iff_odd] at hk
        rcases hk with ⟨r, rfl⟩
        omega
      exact hn1 hmod hp
  · exfalso
    have hs : sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} = 2 := sSup_prime_pred_dvd_of_odd hodd
    have hp' : (n : ℝ) ^ ε < ((sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} : ℕ) : ℝ) := hp
    rw [hs] at hp'
    norm_num at hp'
    linarith

end OMA.R_Erdos770_erdos_770_parts_iii_R3
