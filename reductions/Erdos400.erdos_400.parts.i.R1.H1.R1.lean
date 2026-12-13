import OMAReductions.R_Erdos400_erdos_400_parts_i_R1

/-!
# Fixed prime cutoffs for the factorial excess

Write the budget for a prime as a digit-sum inequality. At a fixed cutoff
only finitely many bases occur. To remove the cutoff it suffices, outside
a set of small density, to recover each feasible level after a common
downward shift. The binary budget controls the entire exceptional set.
-/

namespace OMA.R_Erdos400_erdos_400_parts_i_R1_H1_R1

open Nat Finset Filter
open scoped Topology Classical

private lemma digit_identity (m p : ℕ) (hp : p.Prime) :
    (p - 1) * (m !).factorization p + (p.digits m).sum = m := by
  have h := Nat.sum_le_ofDigits (p.digits m) hp.one_le
  rw [Nat.ofDigits_digits] at h
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel h]

private lemma budget_iff {k n t p : ℕ} (a : Fin k → ℕ) (he : n + t = ∑ i, a i)
    (hp : p.Prime) :
    (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p ↔
      t + (p.digits n).sum ≤ ∑ i, (p.digits (a i)).sum := by
  have hs : (p - 1) * (∑ i, ((a i)!).factorization p) +
      (∑ i, (p.digits (a i)).sum) = n + t := by
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => digit_identity _ _ hp
  have hn := digit_identity n p hp
  constructor
  · intro h
    have := Nat.mul_le_mul_left (p - 1) h
    omega
  · intro h
    exact Nat.le_of_mul_le_mul_left (c := p - 1) (by omega) (by have := hp.two_le; omega)

private lemma binary_sum (m x : ℕ) (hm : m ≤ x) :
    ((2 : ℕ).digits m).sum ≤ Nat.log 2 x + 1 := by
  by_cases h : m = 0
  · simp [h]
  have aux : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → l.sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro hd
      have := ih (fun a ha => hd a (by simp [ha]))
      have := hd d (by simp)
      simp only [List.sum_cons, List.length_cons]
      omega
  have hb := aux (Nat.digits 2 m) fun _ hd => Nat.digits_lt_base (by decide : 1 < 2) hd
  rw [Nat.length_digits 2 m (by decide) h] at hb
  exact hb.trans (Nat.add_le_add (Nat.log_mono_right hm) le_rfl)

private lemma binary_bound {k x n : ℕ} {s : Finset ℕ} (hx : 4 ≤ x) (hn : n ≤ x)
    (h : ∀ t ∈ s, 1 ≤ t ∧ t ≤ k * n ∧ (4 ≤ n →
      ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧ t ≤ ∑ i, (Nat.digits 2 (a i)).sum)) :
    (s.card : ℝ) ≤ 4 * k * Real.log x := by
  have hsub : s ⊆ Icc 1 (k * (Nat.log 2 x + 1)) := by
    intro t ht
    obtain ⟨ht1, htn, ha⟩ := h t ht
    refine mem_Icc.mpr ⟨ht1, ?_⟩
    by_cases hn4 : 4 ≤ n
    · obtain ⟨a, hb, hs⟩ := ha hn4
      apply hs.trans
      simpa using Finset.sum_le_sum (s := univ) (fun i _ => binary_sum (a i) x ((hb i).trans hn))
    · have hl : 2 ≤ Nat.log 2 x :=
        (show 2 ≤ Nat.log 2 4 by decide).trans (Nat.log_mono_right hx)
      exact htn.trans (Nat.mul_le_mul_left k (by omega))
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hpow : (2 : ℝ) ^ Nat.log 2 x ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hx' := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ x by exact_mod_cast (show 2 ≤ x by omega))
  have hlog : (Nat.log 2 x : ℝ) + 1 ≤ 4 * Real.log x := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
  calc
    (s.card : ℝ) ≤ k * ((Nat.log 2 x : ℝ) + 1) := by exact_mod_cast hc
    _ ≤ (k : ℝ) * (4 * Real.log x) := by gcongr
    _ = _ := by ring

private lemma shift_bound (s u : Finset ℕ) (r : ℕ)
    (h : ¬ ∃ t ∈ s, r < t ∧ t - r ∉ u) (hs : ∀ t ∈ s, 1 ≤ t) :
    s.card ≤ r + u.card := by
  have hsub : s ⊆ Icc 1 r ∪ u.image (fun t => t + r) := by
    intro t ht
    by_cases hr : t ≤ r
    · exact mem_union_left _ (mem_Icc.mpr ⟨hs t ht, hr⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨t - r, by
        by_contra hh
        exact h ⟨t, ht, by omega, hh⟩, by omega⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.add_le_add_left card_image_le _

private lemma mean_bound (f g : ℕ → Finset ℕ) (k x : ℕ) (hx : 4 ≤ x)
    (hf : ∀ n ≤ x, ((f n).card : ℝ) ≤ 4 * k * Real.log x)
    (hpos : ∀ n t, t ∈ f n → 1 ≤ t)
    (δ : ℝ) (hd : 0 < δ)
    (hbad : let r := ⌊δ * Real.log x⌋₊
            (((Icc 1 x).filter fun n =>
              ∃ t ∈ f n, r < t ∧ t - r ∉ g n).card : ℝ) ≤ δ * x) :
    (∑ n ∈ Icc 1 x, ((f n).card : ℝ)) / (x * Real.log x) ≤
    (∑ n ∈ Icc 1 x, ((g n).card : ℝ)) / (x * Real.log x) + δ * (1 + 4 * k) := by
  let r := ⌊δ * Real.log x⌋₊
  let bad (n : ℕ) := ∃ t ∈ f n, r < t ∧ t - r ∉ g n
  let s := Icc 1 x
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx'
  have hden : 0 < (x : ℝ) * Real.log x := by positivity
  have hr : (r : ℝ) ≤ δ * Real.log x := Nat.floor_le (by positivity)
  have hpoint (n : ℕ) (hn : n ∈ s) :
      ((f n).card : ℝ) ≤ ((g n).card : ℝ) + δ * Real.log x +
        (if bad n then 4 * k * Real.log x else 0) := by
    by_cases hb : bad n
    · rw [if_pos hb]
      exact (hf n (mem_Icc.mp hn).2).trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg hb, add_zero]
      have hc : ((f n).card : ℝ) ≤ r + ((g n).card : ℝ) := by
        exact_mod_cast shift_bound (f n) (g n) r hb (hpos n)
      linarith
  have hs : s.card = x := by simp [s, Nat.card_Icc]
  have hb : ((s.filter bad).card : ℝ) ≤ δ * x := hbad
  have hsum := Finset.sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hs] at hsum
  have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * (k : ℝ) * Real.log x by positivity)
  rw [div_le_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
  change (∑ n ∈ s, ((f n).card : ℝ)) ≤ (∑ n ∈ s, ((g n).card : ℝ)) + _
  linarith

private lemma cutoff_limit (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (k : ℕ)
    (hlim : ∃ b : ℝ, 0 < b ∧ ∀ P : ℕ, 2 ≤ P → ∃ c : ℝ, b ≤ c ∧
      Tendsto (F P) atTop (𝓝 c))
    (hupper : ∀ P : ℕ, 2 ≤ P → ∀ᶠ x in atTop, G x ≤ F P x)
    (hlower : ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, 2 ≤ P ∧ ∀ᶠ x in atTop,
      F P x ≤ G x + δ * (1 + 4 * k)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto G atTop (𝓝 c) := by
  obtain ⟨b, hb, hF⟩ := hlim
  let S := {c : ℝ | b ≤ c ∧ ∃ P : ℕ, 2 ≤ P ∧ Tendsto (F P) atTop (𝓝 c)}
  have hne : S.Nonempty := by
    obtain ⟨c, hc, ht⟩ := hF 2 le_rfl
    exact ⟨c, hc, 2, le_rfl, ht⟩
  have hbound : ∀ c ∈ S, b ≤ c := fun _ hc => hc.1
  refine ⟨sInf S, hb.trans_le (le_csInf hne hbound), Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨u, ⟨_, Q, hQ, hu⟩, hu'⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + ε / 2 by linarith)
  let δ := ε / 2 / (1 + 4 * (k : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ * (1 + 4 * k) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨P, hP, hlow⟩ := hlower δ hδ
  obtain ⟨v, hv, ht⟩ := hF P hP
  have hv' : sInf S ≤ v := csInf_le ⟨b, hbound⟩ (show v ∈ S from ⟨hv, P, hP, ht⟩)
  filter_upwards [hupper Q hQ, hlow,
    hu.eventually (gt_mem_nhds (show u < sInf S + ε by linarith)),
    ht.eventually (lt_mem_nhds (show sInf S - ε / 2 < v by linarith))]
    with x h1 h2 h3 h4
  rw [Real.dist_eq, abs_lt]
  rw [heq] at h2
  constructor <;> linarith

/-- The means for finitely many bases converge, with a common positive lower bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let levels (P n : ℕ) := (Icc 1 (k * n)).filter fun t =>
      ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
        ∀ p : ℕ, p.Prime → p ^ 2 ≤ n → p ≤ P →
          t + (p.digits n).sum ≤ ∑ i, (p.digits (a i)).sum
    ∃ b : ℝ, 0 < b ∧ ∀ P : ℕ, 2 ≤ P → ∃ c : ℝ, b ≤ c ∧
      Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x, ((levels P n).card : ℝ)) /
        (x * Real.log x)) atTop (𝓝 c)

/-- Outside a small exceptional set a fixed cutoff suffices after a shift.
The witnesses for the shifted levels may be chosen afresh. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let levels (P n : ℕ) := (Icc 1 (k * n)).filter fun t =>
      ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
        ∀ p : ℕ, p.Prime → p ^ 2 ≤ n → p ≤ P →
          t + (p.digits n).sum ≤ ∑ i, (p.digits (a i)).sum
    ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, 2 ≤ P ∧ ∀ᶠ x : ℕ in atTop,
      let r := ⌊δ * Real.log x⌋₊
      (((Icc 1 x).filter fun n =>
        ∃ t ∈ levels P n, r < t ∧ t - r ∉ levels n n).card : ℝ) ≤ δ * x

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_i_R1.H1 := by
  intro hfixed htail k hk
  let levels (P n : ℕ) := (Icc 1 (k * n)).filter fun t =>
    ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n → p ≤ P →
        t + (p.digits n).sum ≤ ∑ i, (p.digits (a i)).sum
  let avg (f : ℕ → Finset ℕ) (x : ℕ) :=
    (∑ n ∈ Icc 1 x, ((f n).card : ℝ)) / (x * Real.log x)
  let full (n : ℕ) := levels n n
  have hsub (P n : ℕ) : full n ⊆ levels P n := by
    intro t ht
    obtain ⟨ht', a, ha, he, hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht', a, ha, he, fun p hpr hpn _ =>
      hp p hpr hpn (by nlinarith)⟩
  have hup (P : ℕ) (_ : 2 ≤ P) : ∀ᶠ x in atTop, avg full x ≤ avg (levels P) x := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
    have hl := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x by omega))
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun n _ => Nat.cast_le.mpr (card_le_card (hsub P n))
  have hlo (δ : ℝ) (hd : 0 < δ) : ∃ P : ℕ, 2 ≤ P ∧ ∀ᶠ x in atTop,
      avg (levels P) x ≤ avg full x + δ * (1 + 4 * k) := by
    obtain ⟨P, hP, hmass⟩ := htail k hk δ hd
    refine ⟨P, hP, ?_⟩
    filter_upwards [eventually_ge_atTop (4 : ℕ), hmass] with x hx hm
    apply mean_bound (levels P) full k x hx _ _ δ hd hm
    · intro n hn
      apply binary_bound hx hn
      intro t ht
      obtain ⟨ht', a, ha, _, hp⟩ := mem_filter.mp ht
      obtain ⟨ht1, htn⟩ := mem_Icc.mp ht'
      exact ⟨ht1, htn, fun hn4 => ⟨a, ha, (Nat.le_add_right _ _).trans
        (hp 2 Nat.prime_two hn4 hP)⟩⟩
    · exact fun _ _ ht => (mem_Icc.mp (mem_filter.mp ht).1).1
  obtain ⟨c, hc, ht⟩ := cutoff_limit (fun P => avg (levels P)) (avg full) k
    (hfixed k hk) hup hlo
  refine ⟨c, hc, ?_⟩
  intro candidate target
  have heq (n : ℕ) : target n = full n := by
    ext t
    simp only [target, candidate, full, levels, mem_filter]
    constructor
    · rintro ⟨ht', a, ha, he, hp⟩
      exact ⟨ht', a, ha, he, fun p hpr hpn _ =>
        (budget_iff a he hpr).mp (hp p hpr hpn)⟩
    · rintro ⟨ht', a, ha, he, hp⟩
      exact ⟨ht', a, ha, he, fun p hpr hpn =>
        (budget_iff a he hpr).mpr (hp p hpr hpn (by nlinarith))⟩
  rw [show target = full from funext heq]
  exact ht

end OMA.R_Erdos400_erdos_400_parts_i_R1_H1_R1
