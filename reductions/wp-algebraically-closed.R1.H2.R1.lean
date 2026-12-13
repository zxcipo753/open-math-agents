import OMAReductions.R_wp_algebraically_closed_R1

/-!
Replace the order by its graph of incomparability, including the diagonal.
Every fixed translation belongs to the graph off a finite set. Indeed,
a cofinite strict comparison would give a descending arithmetic ray in
a finite lower cone. In particular, every fixed finite translation pattern
occurs around almost every vertex.

In each nonzero direction the absolute size of the outgoing boundary tends
to infinity. We then distinguish simultaneous decay of relative boundaries
along an escaping sequence from expansion by a fixed finite set of shifts.
Neither residual statement involves an order.
-/

namespace OMA.R_wp_algebraically_closed_R1_H2_R1

open FirstOrder FirstOrder.Language Filter
open OMA.S_wp_algebraically_closed (IsMinimalField)
open OMA.R_wp_algebraically_closed_R1 (bin_pullback def_proj def_flip)

section Arithmetic

variable {K : Type} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
private lemma tail_avoids {f : ℕ → K} (hi : Function.Injective f)
    {S : Set K} (hs : S.Finite) : ∃ N : ℕ, ∀ n ≥ N, f n ∉ S := by
  obtain ⟨b, hb⟩ := (hs.preimage hi.injOn).bddAbove
  exact ⟨b+1, fun n hn h => (Nat.not_le_of_lt hn) (hb (show n ∈ f ⁻¹' S from h))⟩

private lemma no_descent {r : K → K → Prop} (hi : ∀ x, ¬ r x x)
    (ht : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hc : ∀ x, ∀ᶠ y in cofinite, r x y) (a : K) :
    ¬ ∀ᶠ x in cofinite, r x (x + a) := by
  intro h
  by_cases ha : a = 0
  · obtain ⟨x,hx⟩ := h.exists
    exact hi x (by simpa [ha] using hx)
  let f : ℕ → K := fun n => -((n : K) * a)
  have hf : Function.Injective f := by
    intro i j he
    exact Nat.cast_injective (R := K) (mul_right_cancel₀ ha (neg_injective he))
  obtain ⟨N,hN⟩ := tail_avoids hf (eventually_cofinite.mp h)
  have step (n : ℕ) (hn : N ≤ n) : r (f (n+1)) (f n) := by
    have he : f (n+1) + a = f n := by simp [f, add_mul]
    rw [← he]
    exact not_not.mp (hN _ (by omega))
  have chain (k : ℕ) : r (f (N+k+1)) (f N) := by
    induction k with
    | zero => exact step N le_rfl
    | succ k ih => exact ht (step _ (by omega)) ih
  obtain ⟨b,hb⟩ := tail_avoids hf (eventually_cofinite.mp (hc (f N)))
  exact hi _ (ht (chain b) (not_not.mp (hb _ (by omega))))

private lemma generic_shift [Ring.CompatibleRing K] [Infinite K]
    (hm : IsMinimalField K) {r : K → K → Prop}
    (hd : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2})
    (hi : ∀ x, ¬ r x x) (ht : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hc : ∀ x, ∀ᶠ y in cofinite, r x y) (a : K) :
    ∀ᶠ x in cofinite, ¬ r x (x + a) := by
  have add : (Set.univ : Set K).DefinableFun ring (fun v : Fin 2 → K => v 0 + v 1) := by
    convert ((Term.var 0 + Term.var 1 : ring.Term (Fin 2)).definableFun_realize (M := K)).of_empty using 1
    funext v
    simp only [Ring.realize_add, Term.realize_var]
  have tr : (Set.univ : Set K).DefinableFun ring (fun v : Fin 1 → K => v 0 + a) := by
    apply add.comp (g := fun v : Fin 1 → K => ![v 0, a])
    intro i
    fin_cases i
    · exact def_proj 0
    · exact definableFun_const ring (Fin 1) (Set.mem_univ a)
  have d : (Set.univ : Set K).Definable₁ ring {x | r x (x + a)} :=
    bin_pullback hd (def_proj (0 : Fin 1)) tr
  exact ((hm _ d).resolve_right (no_descent hi ht hc a)).eventually_cofinite_notMem

private lemma exit_ray {s : Set K} (hs : s.Finite) {t : K} (ht : t ≠ 0)
    {a : K} (ha : a ∈ s) : ∃ n : ℕ, a + n * t ∈ {y | y ∈ s ∧ y + t ∉ s} := by
  let f : ℕ → K := fun n => a + n * t
  have hf : Function.Injective f := by
    intro i j h
    exact Nat.cast_injective (R := K) (mul_right_cancel₀ ht (add_left_cancel h))
  obtain ⟨n,hn⟩ := (hs.preimage hf.injOn).exists_maximal
    (show (f ⁻¹' s).Nonempty from ⟨0, by simpa [f] using ha⟩)
  refine ⟨n, hn.1, fun h => ?_⟩
  have hnext : n+1 ∈ f ⁻¹' s := by
    change a + ((n+1 : ℕ) : K) * t ∈ s
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using h
  exact Nat.not_succ_le_self n (hn.2 hnext (Nat.le_succ n))

/-- Distinct residues modulo k+1 start disjoint forward rays with step t. -/
private lemma many_exits (A : K → Set K) (hf : ∀ x, (A x).Finite)
    (hp : ∀ a, ∀ᶠ x in cofinite, x + a ∈ A x) (t : K) (ht : t ≠ 0) (k : ℕ) :
    ∀ᶠ x in cofinite, k ≤ ({y | y ∈ A x ∧ y + t ∉ A x}).ncard := by
  classical
  let d := k + 1
  let offset (i : Fin k) := (i.val : K) * t / (d : K)
  have hd : (d : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hpat : ∀ᶠ x in cofinite, ∀ i : Fin k, x + offset i ∈ A x :=
    eventually_all.mpr fun i => hp _
  filter_upwards [hpat] with x hx
  choose n hn using fun i => exit_ray (hf x) ht (hx i)
  let b (i : Fin k) := x + offset i + (n i : K) * t
  have scaled (i : Fin k) :
      (b i - x) * d = ((i.val + n i * d : ℕ) : K) * t := by
    dsimp [b, offset]
    push_cast
    field_simp
    ring
  have inj : Function.Injective b := by
    intro i j h
    have he := (scaled i).symm.trans ((congrArg (fun y => (y - x) * d) h).trans (scaled j))
    have eq : i.val + n i * d = j.val + n j * d :=
      Nat.cast_injective (R := K) (mul_right_cancel₀ ht he)
    have hi : i.val < d := Nat.lt_succ_of_lt i.isLt
    have hj : j.val < d := Nat.lt_succ_of_lt j.isLt
    apply Fin.ext
    simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg (· % d) eq
  have sub : Set.range b ⊆ {y | y ∈ A x ∧ y + t ∉ A x} := by
    rintro _ ⟨i, rfl⟩
    exact hn i
  have hfin : ({y | y ∈ A x ∧ y + t ∉ A x}).Finite := (hf x).subset fun _ hy => hy.1
  simpa only [Set.ncard_range_of_injective inj, Nat.card_fin] using Set.ncard_le_ncard sub hfin

end Arithmetic

/-- Enumerate both the vertices to avoid and the translations to test. -/
private lemma diagonal {K : Type} [Field K] [Countable K] (A : K → Set K)
    (h : ∀ (F : Finset K) (b : ℕ), ¬ ∀ᶠ x in cofinite, ∃ t ∈ F,
      (A x).ncard < b * ({y | y ∈ A x ∧ y + t ∉ A x}).ncard) :
    ∃ u : ℕ → K, Tendsto u atTop cofinite ∧
      ∀ (t : K) (b : ℕ), ∀ᶠ n in atTop,
        b * ({y | y ∈ A (u n) ∧ y + t ∉ A (u n)}).ncard ≤ (A (u n)).ncard := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat K
  let F (n : ℕ) := (Finset.range (n+1)).image e
  have covered (y : K) : ∀ᶠ n in atTop, y ∈ F n := by
    obtain ⟨i, rfl⟩ := he y
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have step (n : ℕ) : ∃ x : K, x ∉ F n ∧
      ∀ t ∈ F n, n * ({y | y ∈ A x ∧ y + t ∉ A x}).ncard ≤ (A x).ncard := by
    by_contra! fail
    apply h (F n) n
    filter_upwards [(F n).finite_toSet.eventually_cofinite_notMem] with x hx
    exact fail x hx
  choose u hu bound using step
  refine ⟨u, ?_, fun t b => ?_⟩
  · intro s hs
    have hfin : sᶜ.Finite := hs
    have cover : ∀ᶠ n in atTop, ∀ y ∈ sᶜ, y ∈ F n :=
      (eventually_all_finite hfin).mpr fun y _ => covered y
    change ∀ᶠ n in atTop, u n ∈ s
    filter_upwards [cover] with n hn
    exact by_contra fun hy => hu n (hn (u n) hy)
  · filter_upwards [covered t, eventually_ge_atTop b] with n ht hn
    exact (Nat.mul_le_mul_right _ hn).trans (bound n t ht)

/-- Exclude simultaneous relative boundary decay on an escaping sequence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K] [Countable K],
    IsMinimalField K → ∀ A : K → Set K,
    (Set.univ : Set K).Definable₂ ring {p | p.2 ∈ A p.1} →
    (∀ x, (A x).Finite) → (∀ x, x ∈ A x) → (∀ x y, y ∈ A x → x ∈ A y) →
    (∀ a, ∀ᶠ x in cofinite, x + a ∈ A x) →
    (∀ t : K, t ≠ 0 → ∀ k : ℕ, ∀ᶠ x in cofinite, k ≤ ({y | y ∈ A x ∧ y + t ∉ A x}).ncard) →
    ∀ u : ℕ → K, Tendsto u atTop cofinite →
      (∀ (t : K) (b : ℕ), ∀ᶠ n in atTop,
        b * ({y | y ∈ A (u n) ∧ y + t ∉ A (u n)}).ncard ≤ (A (u n)).ncard) → False

/-- Exclude uniform relative expansion by a fixed finite set of translations. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K] [Countable K],
    IsMinimalField K → ∀ A : K → Set K,
    (Set.univ : Set K).Definable₂ ring {p | p.2 ∈ A p.1} →
    (∀ x, (A x).Finite) → (∀ x, x ∈ A x) → (∀ x y, y ∈ A x → x ∈ A y) →
    (∀ a, ∀ᶠ x in cofinite, x + a ∈ A x) →
    (∀ t : K, t ≠ 0 → ∀ k : ℕ, ∀ᶠ x in cofinite, k ≤ ({y | y ∈ A x ∧ y + t ∉ A x}).ncard) →
    ∀ (F : Finset K) (b : ℕ), (∀ᶠ x in cofinite, ∃ t ∈ F,
      (A x).ncard < b * ({y | y ∈ A x ∧ y + t ∉ A x}).ncard) → False

theorem main : H1 → H2 → OMA.R_wp_algebraically_closed_R1.H2 := by
  intro decay expand K _ _ _ _ hcount hm r hd hi ht hc
  let A (x : K) : Set K := {y | ¬ r x y ∧ ¬ r y x}
  have hf (x : K) : (A x).Finite :=
    (eventually_cofinite.mp (hc x)).subset fun _ h => h.1
  have hp (a : K) : ∀ᶠ x in cofinite, x + a ∈ A x := by
    have hback := generic_shift hm hd hi ht hc (-a)
    have hinj : Function.Injective (fun x : K => x + a) :=
      fun _ _ he => add_right_cancel he
    have hrev : ∀ᶠ x in cofinite, ¬ r (x+a) (x+a + -a) :=
      eventually_cofinite.mpr ((eventually_cofinite.mp hback).preimage hinj.injOn)
    filter_upwards [generic_shift hm hd hi ht hc a, hrev] with x hx hy
    exact ⟨hx, by simpa using hy⟩
  have hdA : (Set.univ : Set K).Definable₂ ring {p | p.2 ∈ A p.1} :=
    hd.compl.inter (def_flip hd).compl
  have hr (x : K) : x ∈ A x := ⟨hi x, hi x⟩
  have hs (x y : K) (h : y ∈ A x) : x ∈ A y := ⟨h.2, h.1⟩
  have hb := many_exits A hf hp
  obtain ⟨u, hu, hdec⟩ := diagonal A (expand K hm A hdA hf hr hs hp hb)
  exact decay K hm A hdA hf hr hs hp hb u hu hdec

end OMA.R_wp_algebraically_closed_R1_H2_R1
