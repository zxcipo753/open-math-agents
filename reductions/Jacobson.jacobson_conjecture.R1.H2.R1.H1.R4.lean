import OMAReductions.R_Jacobson_jacobson_conjecture_R1_H2_R1

/-!
# Principal left ideals at a prime quotient

Write J for the radical. A maximal two-sided ideal P avoiding all powers
of J is prime. Every larger two-sided ideal contains a power of J.

In the first case some principal left ideal contains a radical power
modulo P. Its generator acts injectively on the quotient by left
multiplication, yet even arbitrarily deep elements of P escape the
principal left ideal after multiplication by any power of the generator.

In the other case, a maximal left annihilator gives an element whose
positive powers have the same left annihilator modulo P. The escape
already occurs in the prime quotient.
-/

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R4

variable {S : Type} [Ring S]

/-- The largest two-sided ideal inside a left ideal. -/
private def core (L : Ideal S) : Ideal S where
  carrier := {a | ∀ b : S, a*b ∈ L}
  zero_mem' := fun b => by simp
  add_mem' := fun {a b} ha hb c => by
    rw [add_mul]
    exact L.add_mem (ha c) (hb c)
  smul_mem' := fun r a ha b => by
    change r*a*b ∈ L
    rw [mul_assoc]
    exact L.mul_mem_left _ (ha b)

private instance coreTwo (L : Ideal S) : (core L).IsTwoSided where
  mul_mem_of_left := fun {a} b ha c => by
    rw [mul_assoc]
    exact ha (b*c)

private theorem core_le (L : Ideal S) : core L ≤ L := by
  intro x hx
  simpa using hx 1

private theorem le_core (P L : Ideal S) [P.IsTwoSided] (h : P ≤ L) :
    P ≤ core L := fun _ hx b => h (P.mul_mem_right b hx)

private def ann (P : Ideal S) (b : S) : Ideal S :=
  Submodule.comap (LinearMap.mulRight S b) P

private def rightAnn (P I : Ideal S) [P.IsTwoSided] [I.IsTwoSided] : Ideal S where
  carrier := {b | ∀ a ∈ I, a*b ∈ P}
  zero_mem' := fun a _ => by simp
  add_mem' := fun {b c} hb hc a ha => by
    rw [mul_add]
    exact P.add_mem (hb a ha) (hc a ha)
  smul_mem' := fun r b hb a ha => by
    change a*(r*b) ∈ P
    rw [← mul_assoc]
    exact hb _ (I.mul_mem_right r ha)

private instance rightAnnTwo (P I : Ideal S) [P.IsTwoSided] [I.IsTwoSided] :
    (rightAnn P I).IsTwoSided where
  mul_mem_of_left := fun {b} c hb a ha => by
    rw [← mul_assoc]
    exact P.mul_mem_right c (hb a ha)

private def Cofinal (P : Ideal S) : Prop :=
  ∀ (I : Ideal S) [I.IsTwoSided], P < I → ∃ n : ℕ, Ring.jacobson S ^ n ≤ I

private def Sandwich (P : Ideal S) : Prop :=
  ∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a*r*b ∉ P

private theorem prime_of_maximal (P : Ideal S) [P.IsTwoSided]
    (avoid : ∀ n : ℕ, ¬ Ring.jacobson S ^ n ≤ P) (large : Cofinal P) :
    Sandwich P := by
  intro a b ha hb
  by_contra! h
  let I := core (ann P b)
  have hI : P < I :=
    lt_of_le_not_ge (le_core _ _ (fun _ hx => P.mul_mem_right b hx))
      (fun hle => ha (hle (show a ∈ I from h)))
  have hB : P < rightAnn P I := by
    refine lt_of_le_not_ge (fun x hx y _ => P.mul_mem_left y hx) ?_
    exact fun hle => hb (hle (show b ∈ rightAnn P I from fun _ hv => core_le (ann P b) hv))
  obtain ⟨m,hm⟩ := large I hI
  obtain ⟨n,hn⟩ := large _ hB
  apply avoid (m+n)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_le.mpr fun a ha b hb => hn hb a (hm ha)

private theorem choose_prime [IsNoetherianRing S] (M : Ideal S) [M.IsTwoSided]
    (sq : M^2 = 0) (bad : ¬ IsNilpotent (Ring.jacobson S)) :
    ∃ (P : Ideal S) (_ : P.IsTwoSided), M ≤ P ∧
      (∀ n : ℕ, ¬ Ring.jacobson S ^ n ≤ P) ∧ Cofinal P ∧ Sandwich P := by
  let A : Set (Ideal S) := {I | I.IsTwoSided ∧ M ≤ I ∧ ∀ n : ℕ, ¬ Ring.jacobson S ^ n ≤ I}
  have hM : M ∈ A := by
    refine ⟨inferInstance,le_rfl,fun n hn => bad ⟨n+n,?_⟩⟩
    rw [Ideal.IsTwoSided.pow_add]
    have h : M*M = ⊥ := by
      rw [show (2 : ℕ) = 1+1 by decide, Submodule.pow_succ, Submodule.pow_one] at sq
      exact sq
    exact le_antisymm ((Ideal.mul_mono hn hn).trans h.le) bot_le
  obtain ⟨P,⟨two,inc,avoid⟩,maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) A ⟨M,hM⟩
  have large : Cofinal P := by
    intro I hI lt
    by_contra! h
    exact maximal I ⟨hI,inc.trans lt.le,h⟩ lt
  exact ⟨P,two,inc,avoid,large,prime_of_maximal P avoid large⟩

/-- A nonzero element with a maximal left annihilator gives a
nonvanishing sequence of powers with a fixed left annihilator. -/
private theorem stable_powers [IsNoetherianRing S] (P : Ideal S) [P.IsTwoSided]
    (out : ¬ Ring.jacobson S ≤ P) (prime : Sandwich P) :
    ∃ x ∈ Ring.jacobson S, x ∉ P ∧
      ∀ (a : S) (n : ℕ), a*x^(n+1) ∈ P ↔ a*x ∈ P := by
  let A : Set (Ideal S) := {I | ∃ b ∈ Ring.jacobson S, b ∉ P ∧ I = ann P b}
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp
    (show ¬ (Ring.jacobson S : Set S) ⊆ (P : Set S) from out)
  obtain ⟨I,⟨u,hu,nu,rfl⟩,maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S)
      A ⟨_,b,hb,nb,rfl⟩
  obtain ⟨r,hr⟩ := prime u u nu nu
  let x := u*r
  have hx : x ∈ Ring.jacobson S := Ideal.mul_mem_right _ _ hu
  have nx : x ∉ P := fun h => hr (P.mul_mem_right u h)
  have inc : ann P u ≤ ann P (x*u) := by
    intro a ha
    change a*(u*r*u) ∈ P
    rw [← mul_assoc, ← mul_assoc]
    exact P.mul_mem_right u (P.mul_mem_right r ha)
  have back : ann P (x*u) ≤ ann P u :=
    fun a ha => by
      by_contra hn
      exact maximal _ ⟨_,Ideal.mul_mem_right u _ hx,hr,rfl⟩ (lt_of_le_not_ge inc (fun h => hn (h ha)))
  have step (a : S) : a*x ∈ P ↔ a*u ∈ P := by
    constructor
    · intro h
      refine back (show a ∈ ann P (x*u) from ?_)
      change a*(x*u) ∈ P
      rw [← mul_assoc]
      exact P.mul_mem_right u h
    · intro h
      change a*(u*r) ∈ P
      rw [← mul_assoc]
      exact P.mul_mem_right r h
  refine ⟨x,hx,nx,fun a n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1), ← mul_assoc, step]
    apply Iff.trans _ ih
    rw [pow_succ, ← mul_assoc]
    constructor
    · intro h
      apply (step _).mpr
      refine back (show a*x^n ∈ ann P (x*u) from ?_)
      change a*x^n*(x*u) ∈ P
      rwa [← mul_assoc]
    · exact fun h => P.mul_mem_right _ h

/-- A principal left ideal generated by a radical element cannot absorb
all right multiples of a power of that element unless it is nilpotent. -/
private theorem escape [IsNoetherianRing S] (M : Ideal S) (ne : M ≠ ⊥)
    (least : ∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (kill : M * Ring.jacobson S = 0) {x : S} (hx : x ∈ Ring.jacobson S)
    (live : ∀ n : ℕ, x^n ≠ 0) (t : ℕ) :
    ∃ y : S, x^t*y ∉ Ideal.span {x} := by
  by_contra! h
  have slide (n : ℕ) (y : S) : x^(n*t)*y ∈ Ideal.span {x^n} := by
    induction n generalizing y with
    | zero => exact Ideal.mem_span_singleton'.mpr ⟨y, by simp⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (h y)
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (ih b)
      refine Ideal.mem_span_singleton'.mpr ⟨a,?_⟩
      rw [Nat.succ_mul, pow_add x (n*t) t, mul_assoc, ← hb, ← mul_assoc, ← ha,
        mul_assoc, pow_succ]
  let f := LinearMap.mulRight S x
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (Module.End.eventually_disjoint_ker_pow_range_pow f)
  let d := N+1
  let g := LinearMap.mulRight S (x^d)
  have dis : Disjoint (LinearMap.ker g) (LinearMap.range g) := by
    simpa [f,g] using hN d (by dsimp [d]; omega)
  have cn : core (Ideal.span {x^d}) ≠ ⊥ := by
    intro hc
    have hm : x^(d*t) ∈ core (Ideal.span {x^d}) := slide d
    rw [hc] at hm
    exact live _ (Ideal.mem_bot.mp hm)
  have le := (least _ cn).trans (core_le _)
  apply ne
  refine le_antisymm ?_ bot_le
  intro z hz
  have zx : z*x = 0 := by
    have hzx := Ideal.mul_mem_mul hz hx
    rw [kill] at hzx
    exact hzx
  have ker : z ∈ LinearMap.ker g := by
    change z*x^(N+1) = 0
    rw [pow_succ', ← mul_assoc, zx, zero_mul]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (le hz)
  exact Submodule.disjoint_def.mp dis z ker ⟨a,ha⟩

private theorem prime_characteristic (P : Ideal S) [P.IsTwoSided] (prime : Sandwich P)
    (p e : ℕ) (hc : ringChar S = p^e) : (p : S) ∈ P := by
  by_contra hp
  have live (n : ℕ) : (p : S)^(n+1) ∉ P := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      obtain ⟨r,hr⟩ := prime _ _ ih hp
      intro h
      apply hr
      rw [mul_assoc, ← (Nat.cast_commute p r).eq, ← mul_assoc, ← pow_succ]
      exact P.mul_mem_right _ h
  apply live e
  rw [pow_succ, ← Nat.cast_pow, ← hc, ringChar.Nat.cast_ringChar, zero_mul]
  exact P.zero_mem

/-- If the image of Sx contains a radical power, left multiplication
by the image of x has zero kernel in the prime quotient. -/
private theorem cancel (P : Ideal S) [P.IsTwoSided] (prime : Sandwich P)
    {x : S} {m : ℕ} (avoid : ¬ Ring.jacobson S ^ m ≤ P)
    (cover : Ring.jacobson S ^ m ≤ P ⊔ Ideal.span {x}) :
    ∀ a : S, x*a ∈ P → a ∈ P := by
  intro a ha
  by_contra na
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp
    (show ¬ (↑(Ring.jacobson S ^ m) : Set S) ⊆ (P : Set S) from avoid)
  obtain ⟨r,hr⟩ := prime b a nb na
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (cover (Ideal.mul_mem_right r _ hb))
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  apply hr
  rw [← he, add_mul, mul_assoc]
  exact P.add_mem (P.mul_mem_right a hu) (P.mul_mem_left c ha)

/-- The radical filtration of the quotient is cofinal with the sequence
of principal left ideals generated by powers of x. -/
private theorem cover_powers (P : Ideal S) [P.IsTwoSided] {x : S} {m : ℕ}
    (cover : Ring.jacobson S ^ m ≤ P ⊔ Ideal.span {x}) (n : ℕ) :
    Ring.jacobson S ^ (n*m) ≤ P ⊔ Ideal.span {x^n} := by
  induction n with
  | zero =>
    intro a _
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,by simp⟩)
  | succ n ih =>
    rw [Nat.succ_mul, Ideal.IsTwoSided.pow_add]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (cover hb)
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hv
    obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp (ih (Ideal.mul_mem_right c _ ha))
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_add, ← mul_assoc, ← he, add_mul, ← add_assoc]
    exact Submodule.mem_sup.mpr ⟨_,P.add_mem (P.mul_mem_left _ hu) (P.mul_mem_right _ hw),
      _,Ideal.mem_span_singleton'.mpr ⟨d,by rw [mul_assoc,pow_succ]⟩,rfl⟩

/-- Exclude the principal case with arbitrarily deep failures of absorption inside P. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M^2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    ∀ p e : ℕ, p.Prime → 0 < e → ringChar S = p^e → (∀ a ∈ M, (p:S)*a = 0) →
    ∀ (P : Ideal S) [P.IsTwoSided], M ≤ P → (p:S) ∈ P →
    (∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a*r*b ∉ P) →
    (∀ (I : Ideal S) [I.IsTwoSided], P < I → ∃ n : ℕ, Ring.jacobson S ^ n ≤ I) →
    ∀ x ∈ Ring.jacobson S, x ∉ P → (∀ a : S, x*a ∈ P → a ∈ P) →
    (∃ m : ℕ, ∀ n : ℕ, Ring.jacobson S ^ (n*m) ≤ P ⊔ Ideal.span {x^n}) →
    (∀ n : ℕ, ∃ y ∈ P ⊓ Ring.jacobson S ^ n, x^n*y ∉ Ideal.span {x}) → False

/-- Exclude the nonprincipal case with a fixed left annihilator for all positive powers. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M^2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    ∀ p e : ℕ, p.Prime → 0 < e → ringChar S = p^e → (∀ a ∈ M, (p:S)*a = 0) →
    ∀ (P : Ideal S) [P.IsTwoSided], M ≤ P → (p:S) ∈ P →
    (∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a*r*b ∉ P) →
    (∀ (I : Ideal S) [I.IsTwoSided], P < I → ∃ n : ℕ, Ring.jacobson S ^ n ≤ I) →
    (∀ x ∈ Ring.jacobson S, ∀ m : ℕ, ¬ Ring.jacobson S ^ m ≤ P ⊔ Ideal.span {x}) →
    ∀ x ∈ Ring.jacobson S, x ∉ P →
    (∀ (a : S) (n : ℕ), a*x^(n+1) ∈ P ↔ a*x ∈ P) →
    (∀ n : ℕ, ∃ y ∈ Ring.jacobson S ^ n, x^n*y ∉ P ⊔ Ideal.span {x}) → False

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1.H1 := by
  intro principal other S _ _ _ M _ ne least sq left right quot ns p e hp he hc tors
  by_contra bad
  obtain ⟨P,two,inc,avoid,large,prime⟩ := choose_prime M sq bad
  have hpP := prime_characteristic P prime p e hc
  by_cases h : ∃ x ∈ Ring.jacobson S, ∃ m : ℕ, Ring.jacobson S ^ m ≤ P ⊔ Ideal.span {x}
  · obtain ⟨x,hx,m,cover⟩ := h
    have nx : x ∉ P := fun hxp => avoid m
      (cover.trans (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr hxp)))
    have reg := cancel P prime (avoid m) cover
    have live (n : ℕ) : x^n ≠ 0 := by
      have out : x^n ∉ P := by
        induction n with
        | zero =>
          rw [pow_zero]
          exact fun h1 => nx (by simpa using P.mul_mem_left x h1)
        | succ n ih =>
          rw [pow_succ']
          exact fun hn => ih (reg _ hn)
      exact fun hn => out (hn.symm ▸ P.zero_mem)
    apply principal S M ne least sq left right quot ns p e hp he hc tors P inc hpP
      prime large x hx nx reg ⟨m,cover_powers P cover⟩
    intro n
    obtain ⟨y,hy⟩ := escape M ne least right hx live ((n+n)+m)
    obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp
      (cover (Ideal.mul_mem_right y _ (Ideal.pow_mem_pow hx m)))
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hv
    refine ⟨x^n*u,⟨P.mul_mem_left _ hu,Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)⟩,?_⟩
    intro ha
    apply hy
    rw [pow_add, mul_assoc, ← eq, mul_add, pow_add, mul_assoc]
    exact (Ideal.span {x}).add_mem ha (Ideal.mem_span_singleton'.mpr
      ⟨x^n*(x^n*b),by simp only [mul_assoc]⟩)
  · push Not at h
    have out : ¬ Ring.jacobson S ≤ P := by simpa only [Submodule.pow_one] using avoid 1
    obtain ⟨x,hx,nx,stable⟩ := stable_powers P out prime
    apply other S M ne least sq left right quot ns p e hp he hc tors P inc hpP
      prime large h x hx nx stable
    intro n
    by_contra! trap
    let L := P ⊔ Ideal.span {x}
    have hlt : P < core L := by
      refine lt_of_le_not_ge (le_core P L le_sup_left) ?_
      have mem : x^((n+n)+1) ∈ core L := by
        intro r
        rw [pow_succ, pow_add, mul_assoc, mul_assoc]
        exact trap (x^n*(x*r)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n))
      intro sub
      apply nx
      have s := stable 1 (n+n)
      simp only [one_mul] at s
      exact s.mp (sub mem)
    obtain ⟨m,hm⟩ := large _ hlt
    exact h x hx m (hm.trans (core_le L))

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R4
