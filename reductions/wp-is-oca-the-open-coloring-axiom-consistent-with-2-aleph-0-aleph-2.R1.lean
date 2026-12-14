import OMAStatements.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

/-!
# Relative-consistency split (`Con(ZFC)` vs forcing extension) and internal powerset/foundation lemmas for `OCA + 2^{ℵ₀} > ℵ₂`

Reduces `OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2.main` by
proving unconditionally inside any countable model `E : Membership` of `ModelsZFC E`:
1. **Irreflexivity (`∀ a, ¬ E a a`)** and **asymmetry (`∀ a b, E a b → ¬ E b a`)** of internal
   membership, derived from the pairing and foundation axioms.
2. **Existence and uniqueness of the internal powerset** `reals` of `omega` from the powerset
   and extensionality axioms.
3. Splits the consistency statement into:
   * `H1`: Existence of a countable model of ZFC (`∃ E₀, ModelsZFC E₀`).
   * `H2`: Relative forcing consistency: from any countable model `E₀` of ZFC (with irreflexive,
     asymmetric membership), there is a countable model `E` of ZFC with `omega`, `alephOne`,
     `alephTwo` on which every internal powerset `reals` of `omega` satisfies
     `¬ HasInjection E reals alephTwo ∧ ModelsOpenColoring E omega reals`.
-/

namespace OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R1

open OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

private lemma mem_irrefl_of_zfc {E : Membership} (hE : ModelsZFC E) (a : ℕ) : ¬ E a a := by
  intro haa
  have hpair := hE.2.2.1 a a
  obtain ⟨p, hp⟩ := hpair
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  have hma : m = a := by
    rcases (hp m).mp hm_mem with rfl | rfl <;> rfl
  subst hma
  exact hm_min m hm_mem haa

private lemma mem_asymm_of_zfc {E : Membership} (hE : ModelsZFC E) {a b : ℕ}
    (hab : E a b) : ¬ E b a := by
  intro hba
  obtain ⟨p, hp⟩ := hE.2.2.1 a b
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  rcases (hp m).mp hm_mem with rfl | rfl
  · exact hm_min b ((hp b).mpr (Or.inr rfl)) hba
  · exact hm_min a ((hp a).mpr (Or.inl rfl)) hab

private lemma exists_unique_powerset_of_zfc {E : Membership} (hE : ModelsZFC E) (a : ℕ) :
    ∃! p : ℕ, ∀ x, E x p ↔ IsSubset E x a := by
  obtain ⟨p, hp⟩ := hE.2.2.2.2.1 a
  refine ⟨p, hp, fun q hq => ?_⟩
  exact hE.1 q p (fun x => (hq x).trans (hp x).symm)

/-- Ground-model existence: there exists a countable model of ZFC. -/
def H1 : Prop :=
  ∃ E₀ : Membership, ModelsZFC E₀

/-- Relative forcing consistency: from any countable model `E₀` of ZFC (with irreflexive,
asymmetric membership), there is a countable model `E` of ZFC with cardinals
`omega < alephOne < alephTwo` whose internal powerset of `omega` satisfies
`¬ HasInjection E reals alephTwo` and `ModelsOpenColoring E omega reals`. -/
def H2 : Prop :=
  ∀ E₀ : Membership, ModelsZFC E₀ →
    (∀ a, ¬ E₀ a a) →
    (∀ a b, E₀ a b → ¬ E₀ b a) →
    ∃ (E : Membership) (omega alephOne alephTwo : ℕ),
      ModelsZFC E ∧
      IsOmega E omega ∧
      IsNextCardinal E omega alephOne ∧
      IsNextCardinal E alephOne alephTwo ∧
      ∀ reals : ℕ, (∀ a, E a reals ↔ IsSubset E a omega) →
        ¬ HasInjection E reals alephTwo ∧ ModelsOpenColoring E omega reals

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2.main := by
  intro h1 h2
  obtain ⟨E₀, hE₀⟩ := h1
  obtain ⟨E, omega, alephOne, alephTwo, hE, hom, ha1, ha2, hreals⟩ :=
    h2 E₀ hE₀ (mem_irrefl_of_zfc hE₀) (fun _ _ h => mem_asymm_of_zfc hE₀ h)
  obtain ⟨reals, hpow, _⟩ := exists_unique_powerset_of_zfc hE omega
  obtain ⟨hnoinj, hoca⟩ := hreals reals hpow
  exact ⟨E, hE, omega, alephOne, alephTwo, reals, hom, ha1, ha2, hpow, hnoinj, hoca⟩

end OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R1
