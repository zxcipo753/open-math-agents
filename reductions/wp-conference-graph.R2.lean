import OMAStatements.S_wp_conference_graph

namespace OMA.R_wp_conference_graph_R2

open SimpleGraph
open scoped BigOperators Classical

/-- Squarefree composite non-prime-power case: every squarefree composite `v ≡ 1 (mod 4)` that is
a sum of two squares (such as `65, 85, 221, ...`) admits a conference graph. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → Squarefree v →
      ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

/-- Non-squarefree composite non-prime-power case: every non-squarefree composite `v ≡ 1 (mod 4)`
that is a sum of two squares (such as `45, 117, ...`) admits a conference graph. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → ¬ Squarefree v →
      ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

section

/-- In a finite field `K` of cardinality `v ≡ 1 (mod 4)`, `-1` is a square. -/
private lemma isSquare_neg_one_of_card_mod_four {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 4 = 1) : IsSquare (-1 : K) := by
  have hv : 5 ≤ Fintype.card K := by
    have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  rcases IsCyclic.exists_generator (α := Kˣ) with ⟨g, hg⟩
  have hcard_u : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let m : ℕ := (Fintype.card K - 1) / 4
  have hm4 : 4 * m = Fintype.card K - 1 := by omega
  let u : Kˣ := g ^ m
  have hu2_ne1 : u ^ 2 ≠ 1 := by
    dsimp only [u]
    rw [← pow_mul]
    have hpos : 0 < m * 2 := by omega
    have hlt : m * 2 < orderOf g := by omega
    exact pow_ne_one_of_lt_orderOf (Nat.ne_of_gt hpos) hlt
  have hu4 : (u ^ 2) ^ 2 = 1 := by
    dsimp only [u]
    rw [← pow_mul, ← pow_mul, show m * (2 * 2) = orderOf g by omega, pow_orderOf_eq_one]
  have hsq1 : ((u ^ 2 : Kˣ) : K) ^ 2 = 1 := by
    have h1 : ((u ^ 2 : Kˣ) : K) ^ 2 = (((u ^ 2) ^ 2 : Kˣ) : K) := by push_cast; rfl
    rw [h1, hu4]; rfl
  have hcases := sq_eq_one_iff.mp hsq1
  rcases hcases with h1 | hneg1
  · exfalso
    exact hu2_ne1 (Units.ext h1)
  · refine ⟨(u : K), ?_⟩
    rw [← sq]
    exact_mod_cast hneg1.symm

/-- In a finite field `K` of odd order, the product of two nonzero non-squares is a square,
and the product of a nonzero square and a non-square is a non-square. -/
private lemma isSquare_mul_iff_of_ne_zero {K : Type} [Field K] [Fintype K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  classical
  rcases IsCyclic.exists_generator (α := Kˣ) with ⟨g, hg⟩
  have hsq_unit : ∀ u : Kˣ, IsSquare (u : K) ↔ ∃ k : ℕ, u = g ^ (2 * k) := by
    intro u
    constructor
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact u.ne_zero hr
      let ru : Kˣ := Units.mk0 r hr0
      have hru : u = ru ^ 2 := Units.ext (by simpa [ru, sq] using hr)
      have hmem : ru ∈ Subgroup.zpowers g := hg ru
      rcases mem_powers_iff_mem_zpowers.mpr hmem with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hru, ← hk, ← pow_mul, mul_comm]
    · rintro ⟨k, rfl⟩
      refine ⟨(g ^ k : Kˣ), ?_⟩
      rw [mul_comm, pow_mul, sq]
      push_cast
      rfl
  let ua : Kˣ := Units.mk0 a ha
  let ub : Kˣ := Units.mk0 b hb
  have huab : (ua * ub : Kˣ) = Units.mk0 (a * b) (mul_ne_zero ha hb) := by ext; rfl
  rcases mem_powers_iff_mem_zpowers.mpr (hg ua) with ⟨ka, hka⟩
  rcases mem_powers_iff_mem_zpowers.mpr (hg ub) with ⟨kb, hkb⟩
  have heven_iff : ∀ (n : ℕ), (∃ k : ℕ, g ^ n = g ^ (2 * k)) ↔ Even n ∨ Odd (orderOf g) := by
    intro n
    constructor
    · rintro ⟨k, hk⟩
      by_cases hodd : Odd (orderOf g)
      · exact Or.inr hodd
      · left
        have hev_ord : Even (orderOf g) := Nat.not_odd_iff_even.mp hodd
        have hdiv : orderOf g ∣ (if n ≤ 2 * k then 2 * k - n else n - 2 * k) := by
          by_cases hle : n ≤ 2 * k
          · rw [if_pos hle, orderOf_dvd_iff_pow_eq_one]
            apply mul_left_cancel (a := g ^ n)
            rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hk]
          · rw [if_neg hle, orderOf_dvd_iff_pow_eq_one]
            apply mul_left_cancel (a := g ^ (2 * k))
            rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, hk]
        rcases hev_ord with ⟨t, ht⟩
        rcases hdiv with ⟨q, hq⟩
        rw [ht] at hq
        have htq : (t + t) * q = 2 * (t * q) := by ring
        by_cases hle : n ≤ 2 * k
        · rw [if_pos hle] at hq
          exact ⟨k - t * q, by omega⟩
        · rw [if_neg hle] at hq
          exact ⟨k + t * q, by omega⟩
    · rintro (⟨k, rfl⟩ | ⟨t, ht⟩)
      · exact ⟨k, by ring_nf⟩
      · by_cases hn : Even n
        · rcases hn with ⟨k, rfl⟩; exact ⟨k, by ring_nf⟩
        · rcases Nat.not_even_iff_odd.mp hn with ⟨r, rfl⟩
          refine ⟨r + t + 1, ?_⟩
          have hadd : 2 * (r + t + 1) = (2 * r + 1) + (2 * t + 1) := by ring
          rw [hadd, pow_add g (2 * r + 1), ← ht, pow_orderOf_eq_one, mul_one]
  have h1 : IsSquare a ↔ Even ka ∨ Odd (orderOf g) := by
    change IsSquare (ua : K) ↔ _
    rw [hsq_unit ua, ← hka, heven_iff]
  have h2 : IsSquare b ↔ Even kb ∨ Odd (orderOf g) := by
    change IsSquare (ub : K) ↔ _
    rw [hsq_unit ub, ← hkb, heven_iff]
  have h3 : IsSquare (a * b) ↔ Even (ka + kb) ∨ Odd (orderOf g) := by
    have : a * b = ((ua * ub : Kˣ) : K) := rfl
    rw [this, hsq_unit (ua * ub), ← hka, ← hkb, ← pow_add, heven_iff]
  rw [h1, h2, h3]
  by_cases ho : Odd (orderOf g)
  · simp [ho]
  · simp only [ho, or_false, Nat.even_add]

/-- Paley graph theorem: every finite field `K` of cardinality `v ≡ 1 (mod 4)` admits a
strongly regular graph with conference parameters `(v, (v - 1)/2, (v - 5)/4, (v - 1)/4)`. -/
private lemma paley_isSRGWith {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 4 = 1) :
    ∃ G : SimpleGraph K,
      G.IsSRGWith (Fintype.card K) ((Fintype.card K - 1) / 2)
        ((Fintype.card K - 5) / 4) ((Fintype.card K - 1) / 4) := by
  let v := Fintype.card K
  have hv5 : 5 ≤ v := by
    have : 2 ≤ v := Fintype.one_lt_card
    omega
  have hneg1_sq : IsSquare (-1 : K) := isSquare_neg_one_of_card_mod_four hmod
  have htwo_ne : (2 : K) ≠ 0 := by
    intro h2
    rcases FiniteField.card K (ringChar K) with ⟨n, hp_ch, hcard⟩
    have hdvd : ringChar K ∣ 2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa using h2)
    have hch : ringChar K = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp_ch.ne_one
    rw [hch] at hcard
    have hv_even : 2 ∣ v := by
      rw [show v = Fintype.card K from rfl, hcard]
      exact dvd_pow_self 2 (PNat.ne_zero n)
    omega
  have hsq_neg : ∀ x : K, IsSquare (-x) ↔ IsSquare x := by
    intro x
    constructor
    · intro h
      have : x = (-1 : K) * (-x) := by ring
      rw [this]
      exact hneg1_sq.mul h
    · intro h
      have : -x = (-1 : K) * x := by ring
      rw [this]
      exact hneg1_sq.mul h
  have hsq_sub_comm : ∀ x y : K, IsSquare (x - y) ↔ IsSquare (y - x) := by
    intro x y
    rw [← neg_sub y x, hsq_neg]
  have hsq_inv : ∀ {x : K}, x ≠ 0 → (IsSquare x⁻¹ ↔ IsSquare x) := by
    intro x hx
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r⁻¹, ?_⟩
      have hr2 : r * r = x⁻¹ := hr.symm
      calc
        x = (x⁻¹)⁻¹ := (inv_inv x).symm
        _ = (r * r)⁻¹ := by rw [hr2]
        _ = r⁻¹ * r⁻¹ := by rw [mul_inv]
    · rintro ⟨r, rfl⟩
      exact ⟨r⁻¹, by rw [mul_inv]⟩
  -- Count nonzero squares `Q` and nonzero non-squares `N`.
  let Q : Finset K := Finset.univ.filter (fun x => x ≠ 0 ∧ IsSquare x)
  let N : Finset K := Finset.univ.filter (fun x => x ≠ 0 ∧ ¬ IsSquare x)
  have hQ_card : Q.card = (v - 1) / 2 := by
    -- Map `Kˣ → Q` by `u ↦ (u : K)^2` is 2-to-1.
    let f : Kˣ → K := fun u => (u : K) ^ 2
    have hmaps : ∀ u ∈ (Finset.univ : Finset Kˣ), f u ∈ Q := by
      intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 u.ne_zero, ⟨u, sq _⟩⟩
    have hfiber : ∀ y ∈ Q, (Finset.univ.filter (fun u : Kˣ => f u = y)).card = 2 := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, ⟨r, rfl⟩⟩
      have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hy0; exact hy0 rfl
      let ru : Kˣ := Units.mk0 r hr0
      have hne_neg : ru ≠ -ru := by
        intro h
        have h1 : (r : K) = -r := congrArg Units.val h
        have h2 : (2 : K) * r = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h2 with h20 | hr0'
        · exact htwo_ne h20
        · exact hr0 hr0'
      have hset : Finset.univ.filter (fun u : Kˣ => f u = r * r) = {ru, -ru} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f, ← sq]
        constructor
        · intro h
          have := sq_eq_sq_iff_eq_or_eq_neg.mp h
          rcases this with h1 | h1
          · left; exact Units.ext h1
          · right; exact Units.ext h1
        · rintro (rfl | rfl)
          · simp [ru]
          · simp [ru]
      rw [hset, Finset.card_pair hne_neg]
    have htot := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_units] at htot
    have hsum : ∑ y ∈ Q, (Finset.univ.filter (fun u : Kˣ => f u = y)).card = Q.card * 2 := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    rw [hsum] at htot
    omega
  have hN_card : N.card = (v - 1) / 2 := by
    have hdisj : Disjoint Q N := by
      rw [Finset.disjoint_left]
      intro x hxQ hxN
      exact (Finset.mem_filter.mp hxN).2.2 (Finset.mem_filter.mp hxQ).2.2
    have hunion : Q ∪ N = Finset.univ.erase (0 : K) := by
      ext x
      simp only [Q, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, em]
    have hsum : Q.card + N.card = v - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ]
    omega
  -- Define the Paley graph `G` on `K`.
  let G : SimpleGraph K := {
    Adj := fun x y => x ≠ y ∧ IsSquare (x - y)
    symm := ⟨fun x y ⟨hne, hsq⟩ => ⟨hne.symm, (hsq_sub_comm x y).mp hsq⟩⟩
    loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩
  }
  have hdeg : ∀ x : K, (G.neighborFinset x).card = (v - 1) / 2 := by
    intro x
    have hbij : G.neighborFinset x = Q.image (fun d => x - d) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Q, Finset.mem_filter,
        Finset.mem_univ, true_and, G]
      constructor
      · rintro ⟨hne, hsq⟩
        exact ⟨x - y, ⟨sub_ne_zero.mpr hne, hsq⟩, sub_sub_cancel x y⟩
      · rintro ⟨d, ⟨hd0, hsq⟩, rfl⟩
        exact ⟨fun h => hd0 (by linear_combination h), by simpa [sub_sub_cancel] using hsq⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by linear_combination -h), hQ_card]
  -- Partition `K \ {0, 1}` into the 4 squareness classes `SS, SN, NS, NN`.
  let S_SS : Finset K := Finset.univ.filter (fun z => z ≠ 0 ∧ z ≠ 1 ∧ IsSquare z ∧ IsSquare (z - 1))
  let S_SN : Finset K := Finset.univ.filter (fun z => z ≠ 0 ∧ z ≠ 1 ∧ IsSquare z ∧ ¬ IsSquare (z - 1))
  let S_NS : Finset K := Finset.univ.filter (fun z => z ≠ 0 ∧ z ≠ 1 ∧ ¬ IsSquare z ∧ IsSquare (z - 1))
  let S_NN : Finset K := Finset.univ.filter (fun z => z ≠ 0 ∧ z ≠ 1 ∧ ¬ IsSquare z ∧ ¬ IsSquare (z - 1))
  have hSS_SN : S_SS.card + S_SN.card = (v - 1) / 2 - 1 := by
    have hdisj : Disjoint S_SS S_SN := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2.2.2
    have hunion : S_SS ∪ S_SN = Q.erase 1 := by
      ext z
      simp only [S_SS, S_SN, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      tauto
    have h1Q : (1 : K) ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, IsSquare.one⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem h1Q, hQ_card]
  have hNS_NN : S_NS.card + S_NN.card = (v - 1) / 2 := by
    have hdisj : Disjoint S_NS S_NN := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2.2.2
    have hunion : S_NS ∪ S_NN = N := by
      ext z
      simp only [S_NS, S_NN, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hz1 : z = 1
      · subst hz1; simp [IsSquare.one]
      · tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
  have hSN_NS : S_SN.card = S_NS.card := by
    have himg : S_NS = S_SN.image (fun z => 1 - z) := by
      ext w
      simp only [S_NS, S_SN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw0, hw1, hnsq, hsq1⟩
        refine ⟨1 - w, ⟨sub_ne_zero.mpr hw1.symm, fun h => hw0 (by linear_combination -h),
          (hsq_sub_comm 1 w).mpr hsq1, ?_⟩, sub_sub_cancel 1 w⟩
        have : (1 - w) - 1 = -w := by ring
        rw [this, hsq_neg]; exact hnsq
      · rintro ⟨z, ⟨hz0, hz1, hsq, hnsq1⟩, rfl⟩
        refine ⟨sub_ne_zero.mpr hz1.symm, fun h => hz0 (by linear_combination -h),
          fun h => hnsq1 ((hsq_sub_comm z 1).mpr h), ?_⟩
        have : (1 - z) - 1 = -z := by ring
        rw [this, hsq_neg]; exact hsq
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by linear_combination -h)]
  -- Common neighbors of adjacent pairs = `S_SS.card`, non-adjacent distinct pairs = `S_NN.card`.
  have hcn_adj : ∀ x y : K, G.Adj x y → (G.commonNeighbors x y).ncard = S_SS.card := by
    intro x y ⟨hne, hsq_xy⟩
    have hxy0 : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsq_yx : IsSquare (y - x) := (hsq_sub_comm x y).mp hsq_xy
    have hsq_inv_yx : IsSquare (y - x)⁻¹ := (hsq_inv hxy0).mpr hsq_yx
    let cn : Finset K := G.neighborFinset x ∩ G.neighborFinset y
    have hncard : (G.commonNeighbors x y).ncard = cn.card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext z
      simp [cn, SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
    rw [hncard]
    have himg : cn = S_SS.image (fun t => x + (y - x) * t) := by
      ext z
      simp only [cn, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
        S_SS, Finset.mem_filter, Finset.mem_univ, true_and, G]
      constructor
      · rintro ⟨⟨hxz, hsq_xz⟩, ⟨hyz, hsq_yz⟩⟩
        let t : K := (z - x) * (y - x)⁻¹
        refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · exact mul_ne_zero (sub_ne_zero.mpr hxz.symm) (inv_ne_zero hxy0)
        · intro ht1
          have : z - x = y - x := by
            have := congrArg (· * (y - x)) ht1
            simpa [t, mul_assoc, inv_mul_cancel₀ hxy0] using this
          exact hyz (by linear_combination -this)
        · exact ((hsq_sub_comm x z).mp hsq_xz).mul hsq_inv_yx
        · have ht1 : t - 1 = (z - y) * (y - x)⁻¹ := by
            dsimp [t]; field_simp [hxy0]; ring
          rw [ht1]
          exact ((hsq_sub_comm y z).mp hsq_yz).mul hsq_inv_yx
        · dsimp [t]; field_simp [hxy0]; ring
      · rintro ⟨t, ⟨ht0, ht1, hsq_t, hsq_t1⟩, rfl⟩
        refine ⟨⟨fun h => ht0 (by
            have : (y - x) * t = 0 := by linear_combination -h
            exact (mul_eq_zero.mp this).resolve_left hxy0), ?_⟩,
          ⟨fun h => ht1 (by
            have : (y - x) * (t - 1) = 0 := by linear_combination -h
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hxy0)), ?_⟩⟩
        · have : x - (x + (y - x) * t) = -(y - x) * t := by ring
          rw [this, neg_mul, hsq_neg]
          exact hsq_yx.mul hsq_t
        · have : y - (x + (y - x) * t) = -((y - x) * (t - 1)) := by ring
          rw [this, hsq_neg]
          exact hsq_yx.mul hsq_t1
    rw [himg, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hxy0 (by linear_combination h))]
  have hcn_nonadj : ∀ x y : K, x ≠ y → ¬ G.Adj x y → (G.commonNeighbors x y).ncard = S_NN.card := by
    intro x y hne hnot
    have hxy0 : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hnsq_yx : ¬ IsSquare (y - x) := fun h => hnot ⟨hne, (hsq_sub_comm x y).mpr h⟩
    have hnsq_inv_yx : ¬ IsSquare (y - x)⁻¹ := fun h => hnsq_yx ((hsq_inv hxy0).mp h)
    let cn : Finset K := G.neighborFinset x ∩ G.neighborFinset y
    have hncard : (G.commonNeighbors x y).ncard = cn.card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext z
      simp [cn, SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
    rw [hncard]
    have himg : cn = S_NN.image (fun t => x + (y - x) * t) := by
      ext z
      simp only [cn, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
        S_NN, Finset.mem_filter, Finset.mem_univ, true_and, G]
      constructor
      · rintro ⟨⟨hxz, hsq_xz⟩, ⟨hyz, hsq_yz⟩⟩
        let t : K := (z - x) * (y - x)⁻¹
        have ht0 : t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxz.symm) (inv_ne_zero hxy0)
        have ht1 : t ≠ 1 := by
          intro heq
          have : z - x = y - x := by
            have := congrArg (· * (y - x)) heq
            simpa [t, mul_assoc, inv_mul_cancel₀ hxy0] using this
          exact hyz (by linear_combination -this)
        refine ⟨t, ⟨ht0, ht1, ?_, ?_⟩, ?_⟩
        · have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
          have hsq_zx : IsSquare (z - x) := (hsq_sub_comm x z).mp hsq_xz
          rw [isSquare_mul_iff_of_ne_zero hzx (inv_ne_zero hxy0)]
          simp [hsq_zx, hnsq_inv_yx]
        · have hzy : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
          have hsq_zy : IsSquare (z - y) := (hsq_sub_comm y z).mp hsq_yz
          have hteq : t - 1 = (z - y) * (y - x)⁻¹ := by
            dsimp [t]; field_simp [hxy0]; ring
          rw [hteq, isSquare_mul_iff_of_ne_zero hzy (inv_ne_zero hxy0)]
          simp [hsq_zy, hnsq_inv_yx]
        · dsimp [t]; field_simp [hxy0]; ring
      · rintro ⟨t, ⟨ht0, ht1, hnsq_t, hnsq_t1⟩, rfl⟩
        refine ⟨⟨fun h => ht0 (by
            have : (y - x) * t = 0 := by linear_combination -h
            exact (mul_eq_zero.mp this).resolve_left hxy0), ?_⟩,
          ⟨fun h => ht1 (by
            have : (y - x) * (t - 1) = 0 := by linear_combination -h
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hxy0)), ?_⟩⟩
        · have : x - (x + (y - x) * t) = -((y - x) * t) := by ring
          rw [this, hsq_neg, isSquare_mul_iff_of_ne_zero hxy0 ht0]
          simp [hnsq_yx, hnsq_t]
        · have : y - (x + (y - x) * t) = -((y - x) * (t - 1)) := by ring
          rw [this, hsq_neg, isSquare_mul_iff_of_ne_zero hxy0 (sub_ne_zero.mpr ht1)]
          simp [hnsq_yx, hnsq_t1]
    rw [himg, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hxy0 (by linear_combination h))]
  -- Double counting 2-paths from `0`: `S_SS.card + S_NN.card = (v - 1) / 2 - 1`.
  have hSS_NN : S_SS.card + S_NN.card = (v - 1) / 2 - 1 := by
    let P2 : Finset (K × K) :=
      (Finset.univ.product Finset.univ).filter (fun p => p.2 ≠ 0 ∧ G.Adj 0 p.1 ∧ G.Adj p.1 p.2)
    have hcount_y : P2.card = Q.card * S_SS.card + N.card * S_NN.card := by
      have h1 : P2.card = ∑ y ∈ Finset.univ.erase (0 : K),
          (G.neighborFinset 0 ∩ G.neighborFinset y).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := P2) (t := Finset.univ.erase (0 : K))
          (f := Prod.snd) (fun p hp => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩)
        rw [hfib]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        have hset : P2.filter (fun p => p.2 = y) =
            (G.neighborFinset 0 ∩ G.neighborFinset y).image (fun z => (z, y)) := by
          ext ⟨z, w⟩
          simp only [P2, Finset.mem_filter,
            Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, _, h0z, hzw⟩, rfl⟩
            exact ⟨z, ⟨h0z, G.symm.symm _ _ hzw⟩, rfl, rfl⟩
          · rintro ⟨z', ⟨h0z', hyz'⟩, rfl, rfl⟩
            exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hy0, h0z', G.symm.symm _ _ hyz'⟩, rfl⟩
        rw [hset, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      have hdisj : Disjoint Q N := by
        rw [Finset.disjoint_left]; intro x hxQ hxN
        exact (Finset.mem_filter.mp hxN).2.2 (Finset.mem_filter.mp hxQ).2.2
      have hunion : Q ∪ N = Finset.univ.erase (0 : K) := by
        ext x
        simp only [Q, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hx : x = 0 <;> simp [hx, em]
      rw [h1, ← hunion, Finset.sum_union hdisj]
      have hQsum : ∑ y ∈ Q, (G.neighborFinset 0 ∩ G.neighborFinset y).card = Q.card * S_SS.card := by
        have hterm : ∀ y ∈ Q, (G.neighborFinset 0 ∩ G.neighborFinset y).card = S_SS.card := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hsqy⟩
          have hadj : G.Adj 0 y := ⟨hy0.symm, by simpa [hsq_neg] using hsqy⟩
          have hc := hcn_adj 0 y hadj
          have hnc : (G.commonNeighbors 0 y).ncard = (G.neighborFinset 0 ∩ G.neighborFinset y).card := by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext z
            simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hNsum : ∑ y ∈ N, (G.neighborFinset 0 ∩ G.neighborFinset y).card = N.card * S_NN.card := by
        have hterm : ∀ y ∈ N, (G.neighborFinset 0 ∩ G.neighborFinset y).card = S_NN.card := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hnsqy⟩
          have hnot : ¬ G.Adj 0 y := fun ⟨_, hsq⟩ => hnsqy (by simpa [hsq_neg] using hsq)
          have hc := hcn_nonadj 0 y hy0.symm hnot
          have hnc : (G.commonNeighbors 0 y).ncard = (G.neighborFinset 0 ∩ G.neighborFinset y).card := by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext z
            simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      rw [hQsum, hNsum]
    have hcount_z : P2.card = ((v - 1) / 2) * ((v - 1) / 2 - 1) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := P2) (t := G.neighborFinset 0)
        (f := Prod.fst) (fun p hp => (SimpleGraph.mem_neighborFinset G 0 p.1).mpr (Finset.mem_filter.mp hp).2.2.1)
      rw [hfib]
      have hterm : ∀ z ∈ G.neighborFinset 0,
          (P2.filter (fun p => p.1 = z)).card = (v - 1) / 2 - 1 := by
        intro z hz
        have h0z : G.Adj 0 z := (SimpleGraph.mem_neighborFinset G 0 z).mp hz
        have h0mem : (0 : K) ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z 0).mpr (G.symm.symm _ _ h0z)
        have hset : P2.filter (fun p => p.1 = z) =
            ((G.neighborFinset z).erase 0).image (fun y => (z, y)) := by
          ext ⟨a, y⟩
          simp only [P2, Finset.mem_filter,
            Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hy0, _, hzy⟩, rfl⟩
            exact ⟨y, ⟨hy0, hzy⟩, rfl, rfl⟩
          · rintro ⟨y', ⟨hy0, hzy'⟩, rfl, rfl⟩
            exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hy0, h0z, hzy'⟩, rfl⟩
        rw [hset, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem h0mem, hdeg z]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hdeg 0]
    rw [hQ_card, hN_card, ← mul_add] at hcount_y
    have hpos : 0 < (v - 1) / 2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos (hcount_y.symm.trans hcount_z)
  have hSS_val : S_SS.card = (v - 5) / 4 := by omega
  have hNN_val : S_NN.card = (v - 1) / 4 := by omega
  have hfin : ∀ (G' : SimpleGraph K), G' = G →
      G'.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4) := by
    intro G' hG'
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro x
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, hG']
      have h1 : (G.neighborSet x).ncard = (G.neighborFinset x).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1
      rw [h1, hdeg x]
    · intro x y hadj
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      subst hG'
      rw [hcn_adj x y hadj, hSS_val]
    · intro x y hne hnot
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      subst hG'
      rw [hcn_nonadj x y hne hnot, hNN_val]
  exact ⟨G, hfin G rfl⟩

/-- Transfer `IsSRGWith` along a vertex equivalence `e : W ≃ V`. -/
private lemma exists_srg_on_fin {v k l m : ℕ} {K : Type} [Fintype K]
    (hcard : Fintype.card K = v) (G : SimpleGraph K) (hG : G.IsSRGWith v k l m) :
    ∃ G' : SimpleGraph (Fin v), G'.IsSRGWith v k l m := by
  let e : Fin v ≃ K := (Fintype.equivFinOfCardEq hcard).symm
  let G' : SimpleGraph (Fin v) := G.comap e
  refine ⟨G', ?_⟩
  exact {
    card := Fintype.card_fin v
    regular := fun x => by
      have heq : G'.degree x = G.degree (e x) := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        apply Fintype.card_congr
        exact {
          toFun := fun ⟨y, hy⟩ => ⟨e y, hy⟩
          invFun := fun ⟨z, hz⟩ => ⟨e.symm z, by simpa [G'] using hz⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (e.symm_apply_apply y)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z)
        }
      exact heq.trans (hG.regular (e x))
    of_adj := fun x y hadj => by
      have heq : Fintype.card ↑(G'.commonNeighbors x y) =
          Fintype.card ↑(G.commonNeighbors (e x) (e y)) := by
        apply Fintype.card_congr
        exact {
          toFun := fun ⟨z, hz⟩ => ⟨e z, hz⟩
          invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
            rcases hw with ⟨h1, h2⟩
            exact ⟨by simpa [G'] using h1, by simpa [G'] using h2⟩⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (e.symm_apply_apply z)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
        }
      exact heq.trans (hG.of_adj (e x) (e y) hadj)
    of_not_adj := fun x y hne hnot => by
      have heq : Fintype.card ↑(G'.commonNeighbors x y) =
          Fintype.card ↑(G.commonNeighbors (e x) (e y)) := by
        apply Fintype.card_congr
        exact {
          toFun := fun ⟨z, hz⟩ => ⟨e z, hz⟩
          invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
            rcases hw with ⟨h1, h2⟩
            exact ⟨by simpa [G'] using h1, by simpa [G'] using h2⟩⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (e.symm_apply_apply z)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
        }
      exact heq.trans (hG.of_not_adj (fun h => hne (e.injective h)) hnot)
  }

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_conference_graph.main := by
  intro h1 h2 v hv1 hmod hsum
  by_cases hpp : IsPrimePow v
  · rcases (isPrimePow_nat_iff v).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField p k) = v := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k (Nat.ne_of_gt hk), hpk]
    rcases paley_isSRGWith (K := GaloisField p k) (by rw [hcard]; exact hmod) with ⟨G, hG⟩
    rw [hcard] at hG
    exact exists_srg_on_fin hcard G hG
  · by_cases hsf : Squarefree v
    · exact h1 v hv1 hmod hsum hpp hsf
    · exact h2 v hv1 hmod hsum hpp hsf

end OMA.R_wp_conference_graph_R2
