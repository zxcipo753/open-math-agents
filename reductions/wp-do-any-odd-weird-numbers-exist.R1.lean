import OMAStatements.S_wp_do_any_odd_weird_numbers_exist

/-!
# Reduce existence of odd weird numbers via complement duality and the Kravitz–Melfi abundance-2 prime-lifting theorem

Proves three structural number-theoretic theorems unconditionally:
1. No finite set of odd positive integers sums to `2`.
2. Every odd integer `n` of exact abundance `2` (`n.properDivisors.sum id = n + 2`) is automatically
   weird (`IsWeird n`), via exact subset-complement duality on `n.properDivisors`.
3. Kravitz–Melfi prime lifting: if `m` is odd and deficient (`σ(m) < 2m`) with deficiency
   `d = 2m - σ(m)`, and `p = (σ(m) - 2) / d` is an odd prime coprime to `m` with `d * p + 2 = σ(m)`,
   then `p * m` is an odd integer of abundance `2`, hence an odd weird number.

Reduces the existence of an odd weird number to the infinitude of admissible odd deficient Kravitz
bases (`H1`) and prime realization of `q(m) = (σ(m) - 2) / (2m - σ(m))` on infinite admissible
families (`H2`).
-/

namespace OMA.R_wp_do_any_odd_weird_numbers_exist_R1

open OMA.S_wp_do_any_odd_weird_numbers_exist

private theorem no_odd_finset_sum_two {t : Finset ℕ} (hodd : ∀ x ∈ t, Odd x) :
    t.sum id ≠ 2 := by
  intro hsum
  by_cases h0 : t.card = 0
  · rw [Finset.card_eq_zero.mp h0] at hsum
    simp at hsum
  by_cases h1 : t.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    simp only [Finset.sum_singleton, id_eq] at hsum
    have hx := hodd x (Finset.mem_singleton_self x)
    rcases hx with ⟨k, hk⟩
    omega
  · have hge2 : 2 ≤ t.card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < t.card) with ⟨a, ha, b, hb, hab⟩
    have ha_odd := hodd a ha
    have hb_odd := hodd b hb
    have hsub : {a, b} ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : ({a, b} : Finset ℕ).sum id ≤ t.sum id := Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hab, id_eq, id_eq] at hle
    rcases ha_odd with ⟨ka, hka⟩
    rcases hb_odd with ⟨kb, hkb⟩
    omega

private theorem weird_of_odd_abundance_two {n : ℕ} (hodd : Odd n)
    (hab : n.properDivisors.sum id = n + 2) : IsWeird n := by
  refine ⟨by omega, ?_⟩
  rintro ⟨s, hsub, hsum⟩
  let t : Finset ℕ := n.properDivisors \ s
  have hcomp : t.sum id + s.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hsub
  have ht_sum : t.sum id = 2 := by omega
  have ht_odd : ∀ x ∈ t, Odd x := by
    intro x hx
    have hxdvd : x ∣ n := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hx).1).1
    exact Odd.of_dvd_nat hodd hxdvd
  exact no_odd_finset_sum_two ht_odd ht_sum

private theorem divisors_sum_mul_prime {m p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime m p) :
    (p * m).divisors.sum id = (p + 1) * m.divisors.sum id := by
  have hcop' : Nat.Coprime p m := hcop.symm
  have hbij : (p * m).divisors = (p.divisors ×ˢ m.divisors).image (fun ab => ab.1 * ab.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd, hne⟩
      have hp0 : p ≠ 0 := hp.ne_zero
      have hm0 : m ≠ 0 := fun h => hne (by simp [h])
      rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, b, ⟨⟨ha, hp0⟩, ⟨hb, hm0⟩⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hp0⟩, ⟨hb, hm0⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ha hb, mul_ne_zero hp0 hm0⟩
  have hinj : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (p.divisors ×ˢ m.divisors : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at h1 h2
    have hcop12 : Nat.Coprime a₁ b₂ := Nat.Coprime.coprime_dvd_left h1.1.1 (Nat.Coprime.coprime_dvd_right h2.2.1 hcop')
    have hcop21 : Nat.Coprime a₂ b₁ := Nat.Coprime.coprime_dvd_left h2.1.1 (Nat.Coprime.coprime_dvd_right h1.2.1 hcop')
    have ha12 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
    have ha21 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
    have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
    subst ha
    have ha0 : a₁ ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos h1.1.1 hp.pos)
    have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) heq
    exact Prod.ext rfl hb
  rw [hbij, Finset.sum_image (by simpa using hinj)]
  simp only [id_eq]
  rw [Finset.sum_product, ← Finset.sum_mul_sum]
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [add_comm]

private theorem properDivisors_sum_add_self {n : ℕ} (hn : 0 < n) :
    n.properDivisors.sum id + n = n.divisors.sum id := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, ne_of_gt hn⟩
  have hcons : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (ne_of_gt hn)
  rw [← hcons, Finset.sum_insert (by simp [Nat.mem_properDivisors]), id_eq, add_comm]

private theorem kravitz_odd_weird {m p : ℕ} (hm_odd : Odd m) (hp_odd : Odd p) (hp : p.Prime)
    (hcop : Nat.Coprime m p) (hdef : m.divisors.sum id < 2 * m)
    (heq : (2 * m - m.divisors.sum id) * p + 2 = m.divisors.sum id) :
    Odd (p * m) ∧ IsWeird (p * m) := by
  have hm_pos : 0 < m := by rcases hm_odd with ⟨k, rfl⟩; omega
  have hpm_pos : 0 < p * m := mul_pos hp.pos hm_pos
  have hpm_odd : Odd (p * m) := hp_odd.mul hm_odd
  have hsig : (p * m).divisors.sum id = (p + 1) * m.divisors.sum id :=
    divisors_sum_mul_prime hp hcop
  have hprop := properDivisors_sum_add_self hpm_pos
  have hab : (p * m).properDivisors.sum id = p * m + 2 := by
    have hmul : 2 * m * p = m.divisors.sum id * p + (2 * m - m.divisors.sum id) * p := by
      have : 2 * m = m.divisors.sum id + (2 * m - m.divisors.sum id) := by omega
      calc 2 * m * p = (m.divisors.sum id + (2 * m - m.divisors.sum id)) * p := by rw [← this]
        _ = m.divisors.sum id * p + (2 * m - m.divisors.sum id) * p := add_mul _ _ _
    have hmul2 : (p + 1) * m.divisors.sum id = p * m.divisors.sum id + m.divisors.sum id := by ring
    have hmul3 : p * m.divisors.sum id = m.divisors.sum id * p := mul_comm _ _
    have hmul4 : 2 * (p * m) = 2 * m * p := by ring
    omega
  exact ⟨hpm_odd, weird_of_odd_abundance_two hpm_odd hab⟩

/-- Infinitely many odd deficient Kravitz bases `m` exist: `d = 2m - σ(m)` divides `σ(m) - 2`
with an odd quotient coprime to `m`. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | Odd m ∧ 2 ≤ m.divisors.sum id ∧ m.divisors.sum id < 2 * m ∧
    (2 * m - m.divisors.sum id) ∣ (m.divisors.sum id - 2) ∧
    Nat.Coprime m ((m.divisors.sum id - 2) / (2 * m - m.divisors.sum id)) ∧
    Odd ((m.divisors.sum id - 2) / (2 * m - m.divisors.sum id))}

/-- Every infinite family of odd deficient Kravitz bases contains at least one base whose
Kravitz quotient `(σ(m) - 2) / (2m - σ(m))` is prime. -/
def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite →
    (∀ m ∈ S, Odd m ∧ 2 ≤ m.divisors.sum id ∧ m.divisors.sum id < 2 * m ∧
      (2 * m - m.divisors.sum id) ∣ (m.divisors.sum id - 2) ∧
      Nat.Coprime m ((m.divisors.sum id - 2) / (2 * m - m.divisors.sum id)) ∧
      Odd ((m.divisors.sum id - 2) / (2 * m - m.divisors.sum id))) →
    ∃ m ∈ S, ((m.divisors.sum id - 2) / (2 * m - m.divisors.sum id)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_wp_do_any_odd_weird_numbers_exist.main := by
  intro h1 h2
  rcases h2 _ h1 (fun _ hm => hm) with ⟨m, hm, hp⟩
  rcases hm with ⟨hm_odd, hge2, hdef, hdvd, hcop, hp_odd⟩
  let d := 2 * m - m.divisors.sum id
  let p := (m.divisors.sum id - 2) / d
  have heq : d * p + 2 = m.divisors.sum id := by
    have hmul : d * p = m.divisors.sum id - 2 := Nat.mul_div_cancel' hdvd
    omega
  exact ⟨p * m, kravitz_odd_weird hm_odd hp_odd hp hcop hdef heq⟩

end OMA.R_wp_do_any_odd_weird_numbers_exist_R1
