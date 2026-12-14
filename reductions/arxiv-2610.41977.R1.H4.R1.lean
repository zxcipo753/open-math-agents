import OMAReductions.R_arxiv_2610_41977_R1

namespace OMA.R_arxiv_2610_41977_R1_H4_R1

open SimpleGraph OMA.S_arxiv_2610_41977

/-- Long codes with a uniform positive fraction of separating coordinates.
The denominator may depend on the rate but not on the graph. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, 0 < d ∧ ∃ T : ℝ, 0 < T ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), T ≤ orCapacity G →
    (∀ f : G →g G, Function.Injective f) →
    ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧
      ∃ x : Fin (k ^ r) → Fin r → Fin n,
      ∀ a b, a ≠ b → ∃ S : Finset (Fin r), r ≤ d * S.card ∧
        ∀ i ∈ S, G.Adj (x a i) (x b i)

/-- List separation with exceptional messages. Each ordered pair has its own
list of permissible coordinates. A small set of messages may be discarded. -/
def H2 : Prop :=
  ∀ k d : ℕ, 2 ≤ k → 0 < d → ∃ T : ℝ, 0 < T ∧
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)), T ≤ orCapacity H →
    (∀ f : H →g H, Function.Injective f) →
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∀ L : Fin ((2*k)^r) → Fin ((2*k)^r) → Finset (Fin r),
      (∀ a b, a ≠ b → r ≤ d * (L a b).card) →
      ∃ (y : Fin ((2*k)^r) → Fin r → Fin m) (E : Finset (Fin ((2*k)^r))),
        E.card ≤ k^r ∧ ∀ a ∉ E, ∀ b ∉ E, a ≠ b →
          ∃ i ∈ L a b, H.Adj (y a i) (y b i)

lemma rate {V : Type} [Fintype V] (G : SimpleGraph V) {r k : ℕ} (hr : 0 < r)
    (hk : k ^ r ≤ (orPower G r).cliqueNum) : (k : ℝ) ≤ orCapacity G := by
  have hb : BddAbove {c : ℝ | ∃ s : ℕ, 0 < s ∧
      c = ((orPower G s).cliqueNum : ℝ) ^ (1 / (s : ℝ))} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := (orPower G s).exists_isNClique_cliqueNum
    have h := Finset.card_le_univ t
    rw [ht.card_eq, Fintype.card_fun, Fintype.card_fin] at h
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    calc
      _ ≤ ((Fintype.card V : ℝ)^s) ^ (1 / (s : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel hs', Real.rpow_one]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  calc
    _ = ((k : ℝ)^r) ^ (1 / (r : ℝ)) := by
      rw [← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel hr', Real.rpow_one]
    _ ≤ ((orPower G r).cliqueNum : ℝ) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by positivity)
    _ ≤ _ := le_csSup hb ⟨r, hr, rfl⟩

theorem main : H1 → H2 → OMA.R_arxiv_2610_41977_R1.H4 := by
  classical
  intro dense lists B hB
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hk2 : 2 ≤ k := by exact_mod_cast (hB.trans hk.le)
  obtain ⟨d, hd, U, hu, code⟩ := dense (2*k) (by omega)
  obtain ⟨T, ht, sep⟩ := lists k d hk2 hd
  refine ⟨max U T, hu.trans_le (le_max_left _ _), ?_⟩
  intro n m G H high cg ch _ _ _
  obtain ⟨R, hR⟩ := sep m H ((le_max_right _ _).trans (high.trans (min_le_right _ _))) ch
  obtain ⟨r, hr, x, hx⟩ := code n G ((le_max_left _ _).trans (high.trans (min_le_left _ _))) cg (R+1)
  have hr0 : 0 < r := by omega
  let L := fun a b => Finset.univ.filter (fun i => G.Adj (x a i) (x b i))
  have large (a b) (ne : a ≠ b) : r ≤ d * (L a b).card := by
    obtain ⟨S, hs, adj⟩ := hx a b ne
    exact hs.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj i hi⟩))
  obtain ⟨y, E, he, hy⟩ := hR r (by omega) L large
  let z := fun a i => (x a i, y a i)
  let P := orPower (categoricalProduct G H) r
  have edge : ∀ a ∈ Eᶜ, ∀ b ∈ Eᶜ, a ≠ b → P.Adj (z a) (z b) := by
    intro a ha b hb ne
    obtain ⟨i, hi, hh⟩ := hy a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb) ne
    exact iSup_adj.mpr ⟨i, (Finset.mem_filter.mp hi).2, hh⟩
  have cl : P.IsClique (Eᶜ.image z : Set _) := by
    intro u hu v hv ne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact edge a ha b hb (ne_of_apply_ne _ ne)
  refine hk.trans_le (rate _ hr0 (le_trans ?_ cl.card_le_cliqueNum))
  have inj : Set.InjOn z (Eᶜ : Finset _) := by
    intro a ha b hb eq
    exact Classical.byContradiction fun ne => (edge a ha b hb ne).ne eq
  rw [Finset.card_image_of_injOn inj, Finset.card_compl, Fintype.card_fin]
  have hpow := mul_pow (2 : ℕ) k r
  have hp : 2 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr0
  have := Nat.mul_le_mul_right (k^r) hp
  omega

end OMA.R_arxiv_2610_41977_R1_H4_R1
