import OMAReductions.R_Erdos9_erdos_9_R1_H2_R1_H1_R1

/-!
# Lower sieve weights for translated prime tuples

At scale t keep only residual primes above (2t+1)^2. Each actual set of
hits then misses a residue class modulo every prime up to the cutoff.
There are at most (2t+1)^2 distinct shifts, so larger primes impose no
additional restrictions.

The first input is a lower sieve on the resulting finite family. Its
objective involves prime tuples translated to start at their least prime.
The second input is the change of variables for these tuple counts.
The proof sums the local inequalities and removes small primes at a cost
of at most (2t+1)^2 ((2t+1)^2+1) indices.
-/

namespace OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1_H2_R1

open Finset Filter
open scoped Classical

/-- Lower sieve weights. Only locally possible patterns need constraints.
The weights may be supported on selected orders of correlation. -/
def H1 : Prop :=
  let shifts (t : ℕ) : Finset ℕ :=
    ((range (2*t+1)) ×ˢ (range (2*t+1))).image fun ij => 2^ij.1 + 2^ij.2

  let cutoff (t : ℕ) : ℕ := (2*t+1)^2

  let passes (z : ℕ) (U : Finset ℕ) : Prop :=
    ∀ q : ℕ, q.Prime → q ≤ z → ∃ a : ℕ, a < q ∧ ∀ d ∈ U, d % q ≠ a

  let family (t : ℕ) : Finset (Finset ℕ) :=
    (shifts t).powerset.filter (passes (cutoff t))

  let tuples (N z : ℕ) (U : Finset ℕ) : ℕ :=
    if U = ∅ then N else
      let D := U.sup id
      ((range (2*N)).filter fun p => z < p ∧ p.Prime ∧
        p + D < 2*N ∧ (p + D) % 2 = 1 ∧ ∀ d ∈ U, (p + (D - d)).Prime).card

  ∃ c : ℕ, 1 ≤ c ∧ ∀ T : ℕ, ∃ t ≥ T, ∃ w : Finset ℕ → ℚ,
    w ∅ = 1 ∧
    (∀ U ∈ family t, U.Nonempty → ∑ V ∈ U.powerset, w V ≤ 0) ∧
    (4 : ℚ)^t ≤ c * ∑ U ∈ family t, w U * (tuples (4^t) (cutoff t) U : ℚ)

/-- Reindex a nonempty intersection by its smallest residual prime. -/
def H2 : Prop :=
  let tuples (N z : ℕ) (U : Finset ℕ) : ℕ :=
    if U = ∅ then N else
      let D := U.sup id
      ((range (2*N)).filter fun p => z < p ∧ p.Prime ∧
        p + D < 2*N ∧ (p + D) % 2 = 1 ∧ ∀ d ∈ U, (p + (D - d)).Prime).card

  ∀ (N z : ℕ) (U : Finset ℕ), U.Nonempty →
    tuples N z U = ((range N).filter fun m =>
      ∀ d ∈ U, z < 2*m+1-d ∧ (2*m+1-d).Prime).card

private lemma sieve_bound (family : ℕ → Finset (Finset ℕ))
    (hits : ℕ → ℕ → Finset ℕ) (tuples : ℕ → ℕ → Finset ℕ → ℕ) (cutoff : ℕ → ℕ)
    (hits_mem : ∀ t m, hits t m ∈ family t)
    (down_closed : ∀ {t U}, U ∈ family t → U.powerset ⊆ family t)
    (count_hits : ∀ t U, U ∈ family t → tuples (4^t) (cutoff t) U =
      ((range (4^t)).filter fun m => U ⊆ hits t m).card)
    (t : ℕ) (w : Finset ℕ → ℚ) (hw : w ∅ = 1)
    (hlocal : ∀ U ∈ family t, U.Nonempty → ∑ V ∈ U.powerset, w V ≤ 0) :
    (∑ U ∈ family t, w U * (tuples (4^t) (cutoff t) U : ℚ)) ≤
      (((range (4^t)).filter fun m => hits t m = ∅).card : ℚ) := by
  have hexpand (U : Finset ℕ) (hu : U ∈ family t) :
      w U * (tuples (4^t) (cutoff t) U : ℚ) =
        ∑ m ∈ range (4^t), if U ⊆ hits t m then w U else 0 := by
    rw [count_hits t U hu, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hexpand, sum_comm, ← sum_boole]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_filter]
  have hmem := hits_mem t m
  have hfilter : (family t).filter (fun U => U ⊆ hits t m) = (hits t m).powerset := by
    ext U
    exact ⟨fun h => mem_powerset.mpr (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨down_closed hmem h, mem_powerset.mp h⟩⟩
  rw [hfilter]
  rcases (hits t m).eq_empty_or_nonempty with he | he
  · simp [he, hw]
  · rw [if_neg he.ne_empty]
    exact hlocal _ hmem he

theorem main : H1 → H2 → OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨c, hc, hw⟩ hn
  let shifts (t : ℕ) : Finset ℕ :=
    ((range (2*t+1)) ×ˢ (range (2*t+1))).image fun ij => 2^ij.1 + 2^ij.2

  let cutoff (t : ℕ) : ℕ := (2*t+1)^2

  let passes (z : ℕ) (U : Finset ℕ) : Prop :=
    ∀ q : ℕ, q.Prime → q ≤ z → ∃ a : ℕ, a < q ∧ ∀ d ∈ U, d % q ≠ a

  let family (t : ℕ) : Finset (Finset ℕ) :=
    (shifts t).powerset.filter (passes (cutoff t))

  let tuples (N z : ℕ) (U : Finset ℕ) : ℕ :=
    if U = ∅ then N else
      let D := U.sup id
      ((range (2*N)).filter fun p => z < p ∧ p.Prime ∧
        p + D < 2*N ∧ (p + D) % 2 = 1 ∧ ∀ d ∈ U, (p + (D - d)).Prime).card

  let hits (t m : ℕ) : Finset ℕ :=
    (shifts t).filter fun d => cutoff t < 2*m+1-d ∧ (2*m+1-d).Prime

  let small (t : ℕ) : Finset ℕ :=
    ((shifts t) ×ˢ (range (cutoff t + 1))).image fun dr => (dr.1 + dr.2) / 2

  have hits_mem (t m : ℕ) : hits t m ∈ family t := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
    intro q hq hz
    refine ⟨(2*m+1) % q, Nat.mod_lt _ hq.pos, ?_⟩
    intro d hd he
    obtain ⟨_, hlarge, hp⟩ := mem_filter.mp hd
    have hdvd : q ∣ 2*m+1-d := (Nat.modEq_iff_dvd' (by omega : d ≤ 2*m+1)).mp he
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exact hq.ne_one h
    · omega

  have down_closed {t : ℕ} {U : Finset ℕ} (h : U ∈ family t) :
      U.powerset ⊆ family t := by
    obtain ⟨hU, ha⟩ := mem_filter.mp h
    intro V hV
    have hv := mem_powerset.mp hV
    refine mem_filter.mpr ⟨powerset_mono.mpr (mem_powerset.mp hU) hV, ?_⟩
    intro q hq hz
    obtain ⟨a, har, hmiss⟩ := ha q hq hz
    exact ⟨a, har, fun d hd => hmiss d (hv hd)⟩

  have count_hits (t : ℕ) (U : Finset ℕ) (hu : U ∈ family t) :
      tuples (4^t) (cutoff t) U =
        ((range (4^t)).filter fun m => U ⊆ hits t m).card := by
    rcases U.eq_empty_or_nonempty with rfl | h
    · simp [tuples]
    refine (hn (4^t) (cutoff t) U h).trans ?_
    have hs := mem_powerset.mp (mem_filter.mp hu).1
    congr 1
    apply filter_congr
    intro m _
    exact ⟨fun he d hd => mem_filter.mpr ⟨hs hd, he d hd⟩,
      fun he d hd => (mem_filter.mp (he hd)).2⟩

  have small_card (t : ℕ) (ht : 1 ≤ t) :
      (small t).card ≤ 90 * t^4 := by
    have hs : (shifts t).card ≤ cutoff t := by
      unfold shifts
      apply card_image_le.trans
      rw [card_product, card_range]
      simp only [cutoff, sq, le_refl]
    have hb : cutoff t ≤ 9 * t^2 := by
      calc
        _ ≤ (3*t)^2 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    have ht2 : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
    unfold small
    apply card_image_le.trans
    rw [card_product, card_range]
    calc
      _ ≤ (9*t^2) * (10*t^2) := Nat.mul_le_mul (hs.trans hb) (by omega)
      _ = _ := by ring

  have negligible (c : ℕ) :
      ∀ᶠ t : ℕ in atTop, 2*c*(small t).card ≤ 4^t := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 4
      (show (1 : ℝ) < 4 by norm_num)).const_mul (2 * (c : ℝ) * 90)
    filter_upwards [eventually_ge_atTop 1,
      h.eventually (gt_mem_nhds (show 2 * (c : ℝ) * 90 * 0 < 1 by simp))] with t ht hlt
    change 2 * (c : ℝ) * 90 * ((t : ℝ)^4 / 4^t) < 1 at hlt
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hlt
    have hnat : 2*c*90*t^4 < 4^t := by exact_mod_cast hlt
    exact (Nat.mul_le_mul_left (2*c) (small_card t ht)).trans (by
      rw [← mul_assoc]; exact hnat.le)

  have remove_small {t m : ℕ} (he : hits t m = ∅) (hsmall : m ∉ small t)
      (k l : Fin (2*t+1)) (hlt : 2^k.val + 2^l.val + 1 < 2*m+1) :
      ¬ (2*m+1-2^k.val-2^l.val).Prime := by
    let d := 2^k.val + 2^l.val
    have hd : d ∈ shifts t := mem_image.mpr ⟨(k.val, l.val),
      mem_product.mpr ⟨mem_range.mpr k.isLt, mem_range.mpr l.isLt⟩, rfl⟩
    rw [Nat.sub_sub]
    intro hp
    by_cases h : cutoff t < 2*m+1-d
    · have hhit : d ∈ hits t m := mem_filter.mpr ⟨hd, h, hp⟩
      exact notMem_empty _ (he ▸ hhit)
    · apply hsmall
      refine mem_image.mpr ⟨(d, 2*m+1-d), mem_product.mpr ⟨hd, mem_range.mpr (by
        change 2*m+1-d < cutoff t + 1
        omega)⟩, ?_⟩
      change (d + (2*m+1-d))/2 = m
      unfold d
      omega


  refine ⟨2*c, by omega, fun T => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (negligible c)
  obtain ⟨t, ht, w, hw0, hloc, hmass⟩ := hw (max T N)
  have hloss := hN t ((le_max_right T N).trans ht)
  let S := (range (4^t)).filter fun m => hits t m = ∅
  have hcount : 4^t ≤ c*S.card := by
    have hq : (4 : ℚ)^t ≤ c * (S.card : ℚ) :=
      hmass.trans (mul_le_mul_of_nonneg_left (sieve_bound family hits tuples cutoff
        hits_mem down_closed count_hits t w hw0 hloc) (by positivity))
    exact_mod_cast hq
  have hdouble : 2*4^t ≤ 2*c*(S \ small t).card + 2*c*(small t).card := by
    calc
      _ ≤ 2 * (c * S.card) := Nat.mul_le_mul_left 2 hcount
      _ = 2*c*S.card := by ring
      _ ≤ 2*c*((S \ small t).card + (small t).card) :=
        Nat.mul_le_mul_left _ card_le_card_sdiff_add_card
      _ = _ := by rw [mul_add]
  have hkeep : 4^t ≤ 2*c*(S \ small t).card := by omega
  refine ⟨t, (le_max_left T N).trans ht, hkeep.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro m hm
  obtain ⟨hmS, hmE⟩ := mem_sdiff.mp hm
  obtain ⟨hmr, he⟩ := mem_filter.mp hmS
  exact mem_filter.mpr ⟨hmr, fun k l _ => remove_small he hmE k l⟩

end OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1_H2_R1
