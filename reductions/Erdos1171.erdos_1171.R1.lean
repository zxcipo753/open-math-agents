import FormalConjectures.ErdosProblems.«1171»

/-!
# Separating the ordinal partition step from the finite triangle step

Collapse the nonzero colors into a single edge relation. A finite clique
of sufficient size then supports a finite coloring with zero excluded on
all proper pairs. Using embeddings avoids a choice of ordering on the clique.
-/

open Ordinal Cardinal

namespace OMA.R_Erdos1171_erdos_1171_R1

universe u v

/-- Binary partition input with a variable finite clique size. -/
def H1 : Prop :=
  ∀ (n : ℕ) (E : Sym2 ((ω_ 1 : Ordinal.{u}) ^ 2).ToType → Prop),
    (∃ A : Set ((ω_ 1 : Ordinal.{u}) ^ 2).ToType, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ E s(x, y)) ∧
      typeLT A = ω_ 1 * ω) ∨
    ∃ f : Fin n ↪ ((ω_ 1 : Ordinal.{u}) ^ 2).ToType, ∀ i j, i ≠ j → E s(f i, f j)

/-- Finite triangle input. No conditions are imposed on diagonal pairs. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ c : Sym2 (Fin n) → Fin (k + 1),
    (∀ i j, i ≠ j → c s(i, j) ≠ 0) →
    ∃ (a : Fin k) (g : Fin 3 ↪ Fin n), ∀ i j, i ≠ j → c s(g i, g j) = a.succ

lemma transfer : H1.{u} → H2 →
    ∀ k, OrdinalMultiColorRamsey ((ω_ 1 : Ordinal.{v}) ^ 2) (ω_ 1 * ω) 3 k := by
  intro partition triangles k col
  obtain ⟨n, hn⟩ := triangles k
  let U := ((ω_ 1 : Ordinal.{u}) ^ 2).ToType
  let V := ((ω_ 1 : Ordinal.{v}) ^ 2).ToType
  obtain ⟨r⟩ := (@lift_type_eq.{_, _, 0} U V LT.lt LT.lt _ _).mp (by simp [U, V, sq])
  rcases partition n (fun p => col (p.map r) ≠ 0) with ⟨A, ha, ht⟩ | ⟨f, hf⟩
  · refine .inl ⟨r '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact not_not.mp (ha x hx y hy (fun e => hne (congrArg r e)))
    · rw [← Ordinal.lift_inj.{u}, ← lift_type_eq (r := LT.lt) |>.2 ⟨⟨r.1.image A, r.2⟩⟩]
      simp [ht]
  obtain ⟨a, g, hg⟩ := hn (col ∘ Sym2.map (r ∘ f)) hf
  let e := (g.trans f).trans r.toEquiv.toEmbedding
  refine .inr ⟨a, Set.range e, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hg i j (fun he => hne (congrArg e he))
  · let eqv := Equiv.ofInjective e e.injective
    let := Fintype.ofEquiv (Fin 3) eqv
    rw [Cardinal.mk_fintype, ← Fintype.card_congr eqv]
    simp

theorem main : H1 → H2 → type_of% @Erdos1171.erdos_1171 := transfer

end OMA.R_Erdos1171_erdos_1171_R1
