import OMAReductions.R_wp_szymanski_s_conjecture_R1

/-!
# Bit-Fixing Translation Discharge and `n = 4` vs. `n ≥ 5` Frontier Split for Szymanski's Conjecture (`R1.H2`)

Unconditionally proves that every hypercube translation `σ v = v ⊕ c` (for any constant bitmask
`c : Fin n → Bool`, including the identity `c = 0` and the antipodal involution `c = 1`) is
edge-disjointly routable in `hypercube n` via canonical bit-fixing routing: each vertex flips the
coordinates where `c i = true` in increasing coordinate order `0, 1, ..., n - 1`. Since the
unique flipped coordinate of a traversed dart recovers the step index `j`, the dart tail uniquely
recovers the origin vertex `v`, guaranteeing dart-disjointness for all `u ≠ v`.

Reduces `wp-szymanski-s-conjecture.R1.H2` (`∀ n ≥ 4, ∀ σ, IsRoutable n σ`) cleanly into:
- `H1`: dimension `n = 4` (finite verified frontier) for non-translation permutations;
- `H2`: dimensions `n ≥ 5` (the open frontier) for non-translation permutations.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R2

open OMA.S_wp_szymanski_s_conjecture

private def bitFixState {n : ℕ} (c v : Fin n → Bool) (k : ℕ) : Fin n → Bool :=
  fun i => if (i : ℕ) < k then xor (v i) (c i) else v i

private lemma bitFixState_zero {n : ℕ} (c v : Fin n → Bool) :
    bitFixState c v 0 = v := by
  funext i
  simp [bitFixState]

private lemma bitFixState_eq_of_false {n : ℕ} (c v : Fin n → Bool) {k : ℕ}
    (hk : k < n) (hc : c ⟨k, hk⟩ = false) :
    bitFixState c v (k + 1) = bitFixState c v k := by
  funext i
  unfold bitFixState
  by_cases hi : (i : ℕ) < k
  · have hi1 : (i : ℕ) < k + 1 := by omega
    simp [hi, hi1]
  · by_cases heq : (i : ℕ) = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
      simp [hfin, hc]
    · have hi1 : ¬ (i : ℕ) < k + 1 := by omega
      simp [hi, hi1]

private lemma bitFixState_adj_of_true {n : ℕ} (c v : Fin n → Bool) {k : ℕ}
    (hk : k < n) (hc : c ⟨k, hk⟩ = true) :
    (hypercube n).Adj (bitFixState c v k) (bitFixState c v (k + 1)) := by
  show hammingDist (bitFixState c v k) (bitFixState c v (k + 1)) = 1
  unfold hammingDist
  have hfilt : Finset.univ.filter (fun i : Fin n => bitFixState c v k i ≠ bitFixState c v (k + 1) i) =
      {⟨k, hk⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    unfold bitFixState
    by_cases heq : i = ⟨k, hk⟩
    · subst heq
      simp [hc]
    · have hval : (i : ℕ) ≠ k := fun h => heq (Fin.ext h)
      have hiff : ((i : ℕ) < k) ↔ ((i : ℕ) < k + 1) := by omega
      by_cases hi : (i : ℕ) < k
      · have hi1 : (i : ℕ) < k + 1 := hiff.mp hi
        simp [hi, hi1, heq]
      · have hi1 : ¬ (i : ℕ) < k + 1 := fun h => hi (hiff.mpr h)
        simp [hi, hi1, heq]
  rw [hfilt, Finset.card_singleton]

private def bitFixPrefix {n : ℕ} (c v : Fin n → Bool) :
    (k : ℕ) → k ≤ n → (hypercube n).Walk v (bitFixState c v k)
  | 0, _ => (SimpleGraph.Walk.nil).copy rfl (bitFixState_zero c v).symm
  | k + 1, hk =>
    let hk' : k < n := by omega
    let prev := bitFixPrefix c v k (by omega)
    if hc : c ⟨k, hk'⟩ = true then
      prev.concat (bitFixState_adj_of_true c v hk' hc)
    else
      have hcf : c ⟨k, hk'⟩ = false := Bool.eq_false_iff.mpr hc
      prev.copy rfl (bitFixState_eq_of_false c v hk' hcf).symm

private lemma mem_bitFixPrefix_darts {n : ℕ} (c v : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (d : (hypercube n).Dart),
      d ∈ (bitFixPrefix c v k hk).darts →
      ∃ j : Fin n, (j : ℕ) < k ∧ c j = true ∧
        d.fst = bitFixState c v j ∧ d.snd = bitFixState c v (j + 1)
  | 0, hk, d, hd => by
    simp [bitFixPrefix] at hd
  | k + 1, hk, d, hd => by
    have hk' : k < n := by omega
    dsimp only [bitFixPrefix] at hd
    split_ifs at hd with hc
    · rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with hprev | rfl
      · obtain ⟨j, hj, hcj, h1, h2⟩ := mem_bitFixPrefix_darts c v k (by omega) d hprev
        exact ⟨j, by omega, hcj, h1, h2⟩
      · exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, hc, rfl, rfl⟩
    · rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨j, hj, hcj, h1, h2⟩ := mem_bitFixPrefix_darts c v k (by omega) d hd
      exact ⟨j, by omega, hcj, h1, h2⟩

private lemma isRoutable_translation {n : ℕ} (c : Fin n → Bool)
    (σ : Equiv.Perm (Fin n → Bool)) (hσ : ∀ v i, σ v i = xor (v i) (c i)) :
    IsRoutable n σ := by
  have hend : ∀ v, bitFixState c v n = σ v := by
    intro v
    funext i
    simp [bitFixState, i.isLt, hσ]
  refine ⟨fun v => (bitFixPrefix c v n le_rfl).copy rfl (hend v), ?_⟩
  intro u v huv
  rw [List.disjoint_left]
  intro d hdu hdv
  rw [SimpleGraph.Walk.darts_copy] at hdu hdv
  obtain ⟨j₁, _, hc₁, h1f, h1s⟩ := mem_bitFixPrefix_darts c u n le_rfl d hdu
  obtain ⟨j₂, _, hc₂, h2f, h2s⟩ := mem_bitFixPrefix_darts c v n le_rfl d hdv
  have hj : j₁ = j₂ := by
    by_contra hne
    have hdiff : d.fst j₁ ≠ d.snd j₁ := by
      rw [h1f, h1s]
      unfold bitFixState
      simp [hc₁]
    have hsame : d.fst j₁ = d.snd j₁ := by
      rw [h2f, h2s]
      unfold bitFixState
      have hval : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hne (Fin.ext h)
      by_cases hlt : (j₁ : ℕ) < (j₂ : ℕ)
      · have hlt1 : (j₁ : ℕ) < (j₂ : ℕ) + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ (j₁ : ℕ) < (j₂ : ℕ) + 1 := by omega
        simp [hlt, hlt1]
    exact hdiff hsame
  subst hj
  apply huv
  funext i
  have hfi : bitFixState c u j₁ i = bitFixState c v j₁ i := by
    rw [← h1f, h2f]
  unfold bitFixState at hfi
  by_cases hi : (i : ℕ) < (j₁ : ℕ)
  · simp only [hi, ↓reduceIte] at hfi
    cases hu : u i <;> cases hv : v i <;> cases hc : c i <;> simp_all
  · simpa [hi] using hfi

/-- Finite verified frontier `n = 4` for non-translation permutations. -/
def H1 : Prop :=
  ∀ σ : Equiv.Perm (Fin 4 → Bool),
    (¬ ∃ c : Fin 4 → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable 4 σ

/-- Open frontier `n ≥ 5` for non-translation permutations. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool),
    (¬ ∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1.H2 := by
  intro h1 h2 n hn σ
  by_cases htr : ∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)
  · obtain ⟨c, hc⟩ := htr
    exact isRoutable_translation c σ hc
  · by_cases hn4 : n = 4
    · subst hn4
      exact h1 σ htr
    · exact h2 n (by omega) σ htr

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R2
