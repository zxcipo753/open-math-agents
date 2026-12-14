import OMAStatements.S_wp_are_there_infinitely_many_lehmer_pairs

/-!
# Seed-and-Successor Decomposition (`Set.Infinite`-Free) for `wp-are-there-infinitely-many-lehmer-pairs`

Eliminates `Set.Infinite` by constructing a strictly increasing sequence of positive-ordinate
Lehmer pairs via recursion (`Set.infinite_of_injective_forall_mem`), decomposing
`OMA.S_wp_are_there_infinitely_many_lehmer_pairs.main` cleanly into:
- `H1`: existence of at least one positive-ordinate Lehmer pair `(γ, γ')` (`0 < γ`);
- `H2`: successor step — above any positive-ordinate Lehmer pair `(γ₀, γ₁)`, there exists another
  Lehmer pair `(γ, γ')` with `γ₀ + 1 ≤ γ`.
-/

namespace OMA.R_wp_are_there_infinitely_many_lehmer_pairs_R1

open OMA.S_wp_are_there_infinitely_many_lehmer_pairs

/-- Seed: existence of at least one positive-ordinate Lehmer pair. -/
def H1 : Prop :=
  ∃ γ γ' : ℝ, 0 < γ ∧ IsLehmerPair γ γ'

/-- Successor: above any positive-ordinate Lehmer pair `(γ₀, γ₁)`, another Lehmer pair exists
with first coordinate at least `γ₀ + 1`. -/
def H2 : Prop :=
  ∀ γ₀ : ℝ, 0 < γ₀ → (∃ γ₁ : ℝ, IsLehmerPair γ₀ γ₁) →
    ∃ γ γ' : ℝ, γ₀ + 1 ≤ γ ∧ IsLehmerPair γ γ'

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_lehmer_pairs.main := by
  intro hseed hstep
  classical
  let T := {p : ℝ × ℝ // 0 < p.1 ∧ IsLehmerPair p.1 p.2}
  have h0 : T := ⟨(hseed.choose, hseed.choose_spec.choose), hseed.choose_spec.choose_spec⟩
  let next : T → T := fun x =>
    let hex := hstep x.1.1 x.2.1 ⟨x.1.2, x.2.2⟩
    ⟨(hex.choose, hex.choose_spec.choose),
      ⟨by linarith [x.2.1, hex.choose_spec.choose_spec.1], hex.choose_spec.choose_spec.2⟩⟩
  have hnext_lt : ∀ x : T, x.1.1 < (next x).1.1 := fun x => by
    have hle := (hstep x.1.1 x.2.1 ⟨x.1.2, x.2.2⟩).choose_spec.choose_spec.1
    change x.1.1 < (hstep x.1.1 x.2.1 ⟨x.1.2, x.2.2⟩).choose
    linarith
  let seq : ℕ → T := fun k => next^[k] h0
  have hstrict : StrictMono (fun k => (seq k).1.1) :=
    strictMono_nat_of_lt_succ fun k => by
      simpa [seq, Function.iterate_succ_apply'] using hnext_lt (seq k)
  refine Set.infinite_of_injective_forall_mem (f := fun k => (seq k).1) ?_ (fun k => (seq k).2.2)
  intro i j hij
  exact hstrict.injective (congrArg Prod.fst hij)

end OMA.R_wp_are_there_infinitely_many_lehmer_pairs_R1
