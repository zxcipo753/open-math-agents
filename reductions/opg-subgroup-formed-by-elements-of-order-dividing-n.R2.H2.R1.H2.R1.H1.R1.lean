import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1

/-!
For n = ab with a and its totient both coprime to b, let P have order a.
For each x in P choose representatives for the conjugates of its cyclic
subgroup. Multiply x by every b-root in the normalizer before conjugating.
These roots centralize x, so taking the b-th power recovers the conjugate
of x up to a reversible power. A collision between different representatives
can therefore occur only through fusion of distinct cyclic subgroups of P.

The normalizer root bound supplies at least b outputs for each x.
The identity contributes strictly more by induction on Hall divisors.
For the full least-prime part of n the two coprimality conditions are
automatic, so the corresponding subgroup must be noncyclic.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1_H1_R1

open Subgroup OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1

variable {G : Type} [Group G] [Finite G]

/-- Representatives for the distinct conjugates of a subgroup. -/
private noncomputable def rep (H : Subgroup G) (g : G) : G :=
  (QuotientGroup.mk (s := normalizer (H : Set G)) g).out

private abbrev N (x : G) := normalizer (zpowers x : Set G)

private abbrev Packet (x : G) (b : ℕ) :=
  (G ⧸ N x) × {v : N x // v ^ b = 1}

omit [Finite G] in
private lemma same_rep {x y g h : G} (hs : zpowers x = zpowers y)
    (he : MulAut.conj g x = MulAut.conj h y)
    (hg : rep (zpowers x) g = g) (hh : rep (zpowers y) h = h) : g = h := by
  have hv : MulAut.conj (h⁻¹ * g) x = y := by
    rw [map_mul, map_inv, MulAut.mul_apply, he]
    simp [mul_assoc]
  have hm : h⁻¹ * g ∈ N x := by
    rw [N, mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change zpowers (MulAut.conj (h⁻¹ * g) x) = zpowers x
    rw [hv, hs]
  have eq : rep (zpowers x) h = rep (zpowers x) g :=
    congrArg Quotient.out (QuotientGroup.eq.mpr hm)
  rw [← hs] at hh
  exact hg.symm.trans (eq.symm.trans hh)

omit [Finite G] in
private lemma rep_out (x : G) (q : G ⧸ N x) : rep (zpowers x) q.out = q.out :=
  congrArg Quotient.out (QuotientGroup.out_eq' q)

/-- A normalizing b-root acts trivially if b is coprime to the size of
the automorphism group of the cyclic subgroup. -/
private lemma central {b : ℕ} {x : G} (hc : (orderOf x).totient.Coprime b)
    (v : N x) (hv : v ^ b = 1) : Commute x (v : G) := by
  let f := (zpowers x).normalizerMonoidHom
  have h₁ : orderOf (f v) ∣ (orderOf x).totient := by
    simpa only [IsCyclic.card_mulAut, Nat.card_zpowers] using orderOf_dvd_natCard (f v)
  have h₂ : orderOf (f v) ∣ b :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hv, map_one])
  have hm : v ∈ (zpowers x).normalizerMonoidHom.ker :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂))
  rw [normalizerMonoidHom_ker, mem_subgroupOf] at hm
  exact mem_centralizer_iff.mp hm x (mem_zpowers x)

private noncomputable def value (x : G) {b : ℕ} (u : Packet x b) : G :=
  MulAut.conj u.1.out (x * (u.2.val : G))

private lemma recover {x : G} {b : ℕ} (hc : (orderOf x).totient.Coprime b)
    (u : Packet x b) :
    value x u ^ b = (MulAut.conj u.1.out x) ^ b := by
  have hv : (u.2.val : G) ^ b = 1 := congrArg Subtype.val u.2.property
  rw [value, ← map_pow, (central hc _ u.2.property).mul_pow, hv, mul_one, map_pow]

private lemma packet_bound {b : ℕ} (hb : 0 < b) (hd : b ∣ Nat.card G)
    (x : G) : b ≤ Nat.card (Packet x b) := by
  let M := N x
  have hlo := root_lower (Nat.gcd_pos_of_pos_left (Nat.card M) hb)
    (Nat.gcd_dvd_right b (Nat.card M))
  have hsub : {v : M | v ^ b.gcd (Nat.card M) = 1} ⊆ {v : M | v ^ b = 1} := by
    intro v hv
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr hv).trans (Nat.gcd_dvd_left _ _))
  have hidx : 0 < M.index := by rw [index_eq_card]; exact Nat.card_pos
  have hdiv : b ∣ M.index * b.gcd (Nat.card M) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (M.index_mul_card.symm ▸ hd)
  rw [Packet, Nat.card_prod, ← index_eq_card]
  exact (Nat.le_of_dvd (Nat.mul_pos hidx (Nat.gcd_pos_of_pos_left _ hb)) hdiv).trans
    (Nat.mul_le_mul_left _ (hlo.trans (Set.ncard_le_ncard hsub)))

/-- Each element of P contributes at least b roots. The b-th power recovers
the conjugate of the element up to a reversible power. If no two distinct
cyclic subgroups of P are fused, this determines the chosen coset as well. -/
theorem strict_of_no_fusion (P : Subgroup G) {a b : ℕ} (ha : Nat.card P = a)
    (hb : 0 < b) (hd : b ∣ Nat.card G) (hc : a.Coprime b)
    (ht : a.totient.Coprime b)
    (nf : ∀ x y : P, ∀ g : G, MulAut.conj g (x : G) = (y : G) →
      zpowers (x : G) = zpowers (y : G))
    (more : b < {x : G | x ^ b = 1}.ncard) :
    a*b < {x : G | x ^ (a*b) = 1}.ncard := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have dv (x : P) : orderOf (x : G) ∣ a := ha ▸ P.orderOf_dvd_natCard x.property
  have tc (x : P) := Nat.Coprime.of_dvd_left (Nat.totient_dvd_of_dvd (dv x)) ht
  let f : (Σ x : P, Packet (x : G) b) → {x : G // x ^ (a*b) = 1} :=
    fun ⟨x,u⟩ => ⟨value x u, by
      rw [Nat.mul_comm, pow_mul, recover (tc x), ← pow_mul, Nat.mul_comm, pow_mul,
        ← map_pow, orderOf_dvd_iff_pow_eq_one.mp (dv x), map_one, one_pow]⟩
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have ev : value (x : G) u = value (y : G) v := congrArg Subtype.val e
    have powers : value (x : G) u ^ b = value (y : G) v ^ b := congrArg (· ^ b) ev
    rw [recover (tc x), recover (tc y)] at powers
    let pair := (MulAut.conj u.1.out (x : G), MulAut.conj v.1.out (y : G))
    have kill : pair ^ a = 1 := by
      ext <;> simp [pair, -map_pow, orderOf_dvd_iff_pow_eq_one.mp (dv x),
        orderOf_dvd_iff_pow_eq_one.mp (dv y)]
    obtain ⟨l,hl⟩ := exists_pow_eq_self_of_coprime
      (hc.symm.of_dvd_right (orderOf_dvd_of_pow_eq_one kill))
    have eq : MulAut.conj u.1.out (x : G) = MulAut.conj v.1.out (y : G) :=
      (congrArg Prod.fst hl).symm.trans
        ((congrArg (fun w => w ^ l) powers).trans (congrArg Prod.snd hl))
    have hs := nf x y (v.1.out⁻¹ * u.1.out) (by
      rw [map_mul, map_inv, MulAut.mul_apply, eq]
      simp [mul_assoc])
    have er := same_rep hs eq (rep_out _ u.1) (rep_out _ v.1)
    rw [er] at eq
    have ex : x = y := Subtype.ext ((MulAut.conj v.1.out).injective eq)
    subst y
    have eq₁ : u.1 = v.1 := by
      rw [← QuotientGroup.out_eq' u.1, ← QuotientGroup.out_eq' v.1, er]
    unfold value at ev
    rw [er] at ev
    have eq₂ : u.2 = v.2 := Subtype.ext (Subtype.ext
      (mul_left_cancel ((MulAut.conj v.1.out).injective ev)))
    exact congrArg (Sigma.mk x) (Prod.ext eq₁ eq₂)
  have big : b < Nat.card (Packet (1 : G) b) := by
    rw [Packet, Nat.card_prod, ← index_eq_card, N, zpowers_one_eq_bot,
        normalizer_eq_top, index_top, one_mul]
    exact more.trans_eq (OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1.roots_transport
      (Subgroup.topEquiv (G := G)) b).symm
  have hsum : (∑ _ : P, b) < ∑ x : P, Nat.card (Packet (x : G) b) :=
    Finset.sum_lt_sum (fun x _ => packet_bound hb hd x) ⟨1, Finset.mem_univ _, big⟩
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ha, smul_eq_mul] at hsum
  have bound := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sigma] at bound
  exact hsum.trans_le bound

omit [Finite G] in
private lemma cyclic_unique {C : Type} [Group C] [Finite C] [IsCyclic C]
    (x : C) : (zpowers x : Set C) = {z : C | z ^ orderOf x = 1} := by
  classical
  let : Fintype C := Fintype.ofFinite C
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro z hz
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((zpowers x).orderOf_dvd_natCard hz |>.trans (dvd_of_eq (Nat.card_zpowers x)))
  · change Nat.card {z : C // z ^ orderOf x = 1} ≤ Nat.card (zpowers x)
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (orderOf_pos x)

theorem not_cyclic_of_fusion {P : Subgroup G}
    (hf : (∃ x y : P, ∃ g : G, MulAut.conj g (x : G) = (y : G) ∧
      zpowers (x : G) ≠ zpowers (y : G))) : ¬ IsCyclic P := by
  intro h
  obtain ⟨x,y,g,e,ne⟩ := hf
  have ho := (MulAut.conj g).orderOf_eq (x : G)
  rw [e, orderOf_coe, orderOf_coe] at ho
  have he : zpowers x = zpowers y := by
    apply SetLike.coe_injective
    rw [cyclic_unique x, cyclic_unique y, ho]
  have eq := congrArg (Subgroup.map P.subtype) he
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at eq
  exact ne eq

/-- If b is a coprime complementary factor of a Hall divisor,
then b itself is a Hall divisor. -/
private lemma hall_factor {n a b m : ℕ} (he : a*b = n) (hb : 0 < b)
    (hc : a.Coprime b) (hd : n ∣ m) (hall : n.Coprime (m/n)) :
    b.Coprime (m/b) := by
  have eq : m/b = a*(m/n) := by
    apply Nat.div_eq_of_eq_mul_left hb
    rw [mul_right_comm, he, Nat.mul_div_cancel' hd]
  rw [eq]
  exact hc.symm.mul_right (Nat.Coprime.of_dvd_left
    (show b ∣ n from ⟨a, by rw [mul_comm, he]⟩) hall)

/-- At a least prime p the complementary factor avoids both p and
every prime dividing p-1. -/
private lemma least_factor {n : ℕ} (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    ∃ p e b : ℕ, p = n.minFac ∧ e = n.factorization p ∧ p.Prime ∧ 0 < e ∧ 1 < b ∧
      p^e*b = n ∧ (p^e).Coprime b ∧ (p^e).totient.Coprime b := by
  let p := n.minFac
  let e := n.factorization p
  let b := n / p^e
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have eq : p^e * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hb : 1 < b := by
    by_contra! le
    have h0 : 0 < b := Nat.pos_of_mul_pos_left (show 0 < p^e*b by omega)
    have h1 : b = 1 := by omega
    rw [h1,mul_one] at eq
    exact hpp ((isPrimePow_nat_iff n).mpr ⟨p,e,hp,he,eq⟩)
  have hpb : p.Coprime b := Nat.coprime_ordCompl hp (by omega : n ≠ 0)
  refine ⟨p,e,b,rfl,rfl,hp,he,hb,eq,hpb.pow_left e,?_⟩
  rw [Nat.totient_prime_pow hp he]
  apply (hpb.pow_left _).mul_left
  apply Nat.coprime_of_dvd
  intro q hq hd hqb
  have hqn : q ∣ n := hqb.trans ⟨p^e, by rw [mul_comm,eq]⟩
  have low : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
  have htwo := hp.two_le
  have high : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  omega

/-- Abelian least-prime subgroup with distinct conjugate cyclic subgroups. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∀ n : ℕ, (1 < n ∧ n < Nat.card S ∧ n ∣ Nat.card S ∧ n.Coprime (Nat.card S / n) ∧
    ¬ IsPrimePow n ∧ (∀ M : Subgroup S, M ≠ ⊤ → ¬ n ∣ Nat.card M) ∧
    (∀ p q : ℕ, p.Prime → p ∣ n → q.Prime → q ∣ Nat.card S → p*q < n) ∧
    (∃ M : Subgroup S, M ≠ ⊤ ∧ Nat.card S ∣ M.index.factorial ∧
      ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ n ∧ ∃ x : S, orderOf x = k) →
        M.index * (∑ k ∈ J, k.totient) < n) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → a*b = n → a.Coprime b → a.totient.Coprime b →
      ∀ P : Subgroup S, Nat.card P = a →
        (∃ x y : P, ∃ g : S, MulAut.conj g (x : S) = (y : S) ∧
          zpowers (x : S) ≠ zpowers (y : S)))) →
    ∀ e : ℕ, 2 ≤ e → e = n.factorization n.minFac →
    ∀ P : Subgroup S, Nat.card P = n.minFac^e →
    (∃ x y : P, ∃ g : S, MulAut.conj g (x : S) = (y : S) ∧
      zpowers (x : S) ≠ zpowers (y : S)) → ¬ IsCyclic P →
    IsMulCommutative P → n < {x : S | x^n = 1}.ncard

/-- Nonabelian least-prime subgroup. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∀ n : ℕ, (1 < n ∧ n < Nat.card S ∧ n ∣ Nat.card S ∧ n.Coprime (Nat.card S / n) ∧
    ¬ IsPrimePow n ∧ (∀ M : Subgroup S, M ≠ ⊤ → ¬ n ∣ Nat.card M) ∧
    (∀ p q : ℕ, p.Prime → p ∣ n → q.Prime → q ∣ Nat.card S → p*q < n) ∧
    (∃ M : Subgroup S, M ≠ ⊤ ∧ Nat.card S ∣ M.index.factorial ∧
      ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ n ∧ ∃ x : S, orderOf x = k) →
        M.index * (∑ k ∈ J, k.totient) < n) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → a*b = n → a.Coprime b → a.totient.Coprime b →
      ∀ P : Subgroup S, Nat.card P = a →
        (∃ x y : P, ∃ g : S, MulAut.conj g (x : S) = (y : S) ∧
          zpowers (x : S) ≠ zpowers (y : S)))) →
    ∀ e : ℕ, 2 ≤ e → e = n.factorization n.minFac →
    ∀ P : Subgroup S, Nat.card P = n.minFac^e →
    (∃ x y : P, ∃ g : S, MulAut.conj g (x : S) = (y : S) ∧
      zpowers (x : S) ≠ zpowers (y : S)) → ¬ IsCyclic P →
    ¬ IsMulCommutative P → n < {x : S | x^n = 1}.ncard

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1.H1 := by
  intro ab nonab S _ _ _ hnc n hn hlt hd pp mis pr idx hall
  clear pp mis pr idx
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! small
    have miss := missed_simple hn hd small
    have hpp := not_pp hlt hd miss
    obtain ⟨M,hM,hf,hw⟩ := small_index (by omega) hlt small
    have fuse : ∀ a b : ℕ, 1 < a → 1 < b → a*b = n → a.Coprime b →
        a.totient.Coprime b → ∀ P : Subgroup S, Nat.card P = a →
        (∃ x y : P, ∃ g : S, MulAut.conj g (x : S) = (y : S) ∧
          zpowers (x : S) ≠ zpowers (y : S)) := by
      intro a b ha hb he hc ht P hp
      have bd : b ∣ Nat.card S := (show b ∣ n from ⟨a, by rw [mul_comm, he]⟩).trans hd
      have blt : b < n := by
        have := Nat.mul_lt_mul_of_pos_right ha (show 0 < b by omega)
        rwa [one_mul, he] at this
      have more := ih b blt hb (blt.trans hlt) bd (hall_factor he (by omega) hc hd hall)
      by_contra no
      have strict := strict_of_no_fusion P hp (by omega) bd hc ht
        (fun x y g h => Classical.byContradiction fun hne => no ⟨x,y,g,h,hne⟩) more
      rw [he] at strict
      exact strict.not_ge small
    have primes := prime_restriction hn hd hpp hf hw
    obtain ⟨p,e,b,rfl,he,hp,ep,hb,eq,hc,ht⟩ := least_factor hn hpp
    let : Fact n.minFac.Prime := ⟨hp⟩
    have dv : n.minFac^e ∣ Nat.card S := (Dvd.intro b eq).trans hd
    obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime n.minFac dv
    have hfuse := fuse _ _ (one_lt_pow₀ hp.one_lt ep.ne') hb eq hc ht P hP
    have nc := not_cyclic_of_fusion hfuse
    have two : 2 ≤ e := by
      by_contra! h
      rw [show e = 1 by omega, pow_one] at hP
      exact nc (isCyclic_of_prime_card hP)
    by_cases comm : IsMulCommutative P
    · exact (ab S hnc n ⟨hn,hlt,hd,hall,hpp,miss,primes,⟨M,hM,hf,hw⟩,fuse⟩
        e two he P hP hfuse nc comm).not_ge small
    · exact (nonab S hnc n ⟨hn,hlt,hd,hall,hpp,miss,primes,⟨M,hM,hf,hw⟩,fuse⟩
        e two he P hP hfuse nc comm).not_ge small

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1_H1_R1

