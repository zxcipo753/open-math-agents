import OMAStatements.S_arxiv_2312_13224

/-!
# Rational packing data suffice

Strict inequalities permit simultaneous enlargement of all source areas
and shrinkage of the target area. Round inside that margin and restrict
the resulting embeddings. The obstruction for a pair needs only a
packing of two balls, extracted from the original family.
-/

namespace OMA.R_arxiv_2312_13224_R1

open OMA.S_arxiv_2312_13224 Filter Topology

/-- Volume obstruction for a finite packing. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ r : Fin k → ℝ, ∀ R : ℝ,
    (∀ i, 0 < r i) → 0 < R → BallPackingExists n k r R → (∑ i, r i ^ n) < R ^ n

/-- The two-ball obstruction in isolation. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r : Fin 2 → ℝ, ∀ R : ℝ, (∀ i, 0 < r i) → 0 < R →
    BallPackingExists n 2 r R → r 0 + r 1 < R

/-- The construction is needed only for rational areas. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ r : Fin k → ℚ, ∀ R : ℚ,
    (∀ i, 0 < r i) → 0 < R → (∑ i, r i ^ n) < R ^ n →
    (∀ i j, i < j → r i + r j < R) →
    BallPackingExists n k (fun i => (r i : ℝ)) R

lemma margin {n k : ℕ} (r : Fin k → ℝ) (R : ℝ) (pos : 0 < R)
    (vol : (∑ i, r i ^ n) < R ^ n) (pair : ∀ i j, i < j → r i + r j < R) :
    ∃ t : ℝ, 0 < t ∧ 0 < R - t ∧ (∑ i, (r i + t) ^ n) < (R - t) ^ n ∧
      ∀ i j, i < j → (r i + t) + (r j + t) < R - t := by
  have zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have smaller : Tendsto (fun t => R - t) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub zero
  have larger (i : Fin k) : Tendsto (fun t => r i + t) (𝓝[>] (0 : ℝ)) (𝓝 (r i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r i)).add zero
  have both : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i < j → (r i + t) + (r j + t) < R - t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (((larger i).add (larger j)).eventually_lt smaller (pair i j hij)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have sum := tendsto_finsetSum Finset.univ (fun i _ => (larger i).pow n)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (ht.and ((tendsto_const_nhds.eventually_lt smaller pos).and
    ((sum.eventually_lt (smaller.pow n) vol).and both))).exists

lemma restrictPacking {n k : ℕ} {r s : Fin k → ℝ} {R S : ℝ}
    (hs : ∀ i, r i ≤ s i) (hR : S ≤ R) (h : BallPackingExists n k s S) :
    BallPackingExists n k r R := by
  obtain ⟨f, emb, inside, separate⟩ := h
  have sub (i) : closedBallArea n (r i) ⊆ closedBallArea n (s i) :=
    fun _ hx => le_trans hx (hs i)
  have out : closedBallArea n S ⊆ closedBallArea n R := fun _ hx => le_trans hx hR
  refine ⟨f, fun i => ?_, fun i => (Set.image_mono (sub i)).trans
    ((inside i).trans (interior_mono out)), fun i j hij =>
    (separate i j hij).mono (Set.image_mono (sub i)) (Set.image_mono (sub j))⟩
  obtain ⟨U, ho, hu, he⟩ := emb i
  exact ⟨U, ho, (sub i).trans hu, he⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2312_13224.main := by
  intro volume two construct n hn k hk r R hr hR
  constructor
  · intro pack
    refine ⟨volume n hn k hk r R hr hR pack, fun i j hij => ?_⟩
    obtain ⟨f, emb, inside, sep⟩ := pack
    let e : Fin 2 → Fin k := ![i, j]
    have inj : Function.Injective e := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [e, hij.ne, hij.ne']
    exact two n hn (r ∘ e) R (fun a => hr (e a)) hR
      ⟨f ∘ e, fun a => emb (e a), fun a => inside (e a),
        fun a b hab => sep (e a) (e b) (inj.ne hab)⟩
  · rintro ⟨vol, pair⟩
    obtain ⟨t, ht, hp, hv, hd⟩ := margin r R hR vol pair
    choose s low high using fun i => exists_rat_btwn (lt_add_of_pos_right (r i) ht)
    obtain ⟨S, hS, upper⟩ := exists_rat_btwn (sub_lt_self R ht)
    have sp (i) := (hr i).trans (low i)
    refine restrictPacking (s := fun i => (s i : ℝ)) (fun i => (low i).le) upper.le
      (construct n hn k hk s S (fun i => by exact_mod_cast sp i)
        (by exact_mod_cast hp.trans hS) ?_ ?_)
    · have bound : (∑ i, (s i : ℝ) ^ n) < (S : ℝ) ^ n :=
        lt_of_le_of_lt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sp i).le (high i).le n)
          (hv.trans_le (pow_le_pow_left₀ hp.le hS.le n))
      exact_mod_cast bound
    · intro i j hij
      exact_mod_cast (add_lt_add (high i) (high j)).trans ((hd i j hij).trans hS)

end OMA.R_arxiv_2312_13224_R1
