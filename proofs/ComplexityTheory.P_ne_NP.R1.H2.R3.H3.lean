import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Proof of `ComplexityTheory.P_ne_NP.R1.H2.R3.H3`

Given a polynomial-time machine `M` computing `D : List Bool → Bool`, constructs a `FinTM2`
machine computing `fun p : List Bool × List Bool => D (p.1 ++ p.2) == p.2.headD false` in
polynomial time.

Under `BitstringEncoding`, `bitEncode (p.1, p.2) = delimit (bitEncode p.1) ++ bitEncode p.2`,
`bitEncode (p.1 ++ p.2) = bitEncode p.1 ++ bitEncode p.2`, and `p.2.headD false` equals the second
bit of `bitEncode p.2` (or `false` when `p.2 = []`). The constructed machine:
1. Undelimits `bitEncode p.1` onto an auxiliary stack `revA`.
2. Reads the first two bits of `bitEncode p.2` to record `p.2.headD false` in the finite state
   register while moving `bitEncode p.2` onto `revB`.
3. Reverses `revB` then `revA` onto `M`'s input stack, placing `bitEncode (p.1 ++ p.2)` in order.
4. Runs `M` directly on its lifted stack family and redirects `M`'s halt to a postamble state
   that pops `M`'s single output bit, pushes its equality with the saved register onto the output
   stack, resets the finite state to `initialState`, and halts cleanly in `haltList`.
-/

namespace YaoNextBitH3

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma rIn_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : ∃ n ≤ m, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m + 1, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n, hn, hrun⟩ := hrest
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = c
  rw [hstep, hrun]

private lemma rIn_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m₁ m₂ : ℕ}
    (h : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = b) (hle : m₁ ≤ m₂) :
    ∃ n ≤ m₂, (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hle, e⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none f n

private lemma delimit_cons (b : Bool) (l : List Bool) :
    delimit (b :: l) = true :: b :: delimit l := rfl

private lemma delimit_length (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit_cons, ih]; omega

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change ((l₁ ++ l₂).map bitEncode |>.map delimit).flatten =
    (l₁.map bitEncode |>.map delimit).flatten ++ (l₂.map bitEncode |>.map delimit).flatten
  simp [List.map_append, List.flatten_append]

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := by
  change delimit [b] ++ bitEncode t = true :: b :: false :: bitEncode t
  rfl

private lemma bitEncode_prod_eq (p : List Bool × List Bool) :
    bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 := rfl

private abbrev LiftΓ {K : Type} (Γ : K → Type) : Fin 4 ⊕ K → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) Γ

private def liftStk {K : Type} {Γ : K → Type}
    (S₀ : Fin 4 → List Bool) (S : ∀ k : K, List (Γ k)) : ∀ k : Fin 4 ⊕ K, List (LiftΓ Γ k)
  | Sum.inl i => S₀ i
  | Sum.inr k => S k

private def liftStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (retLbl : Fin 6 ⊕ Λ) :
    TM2.Stmt Γ Λ σ → TM2.Stmt (LiftΓ Γ) (Fin 6 ⊕ Λ) (σ × Bool × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt retLbl q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt retLbl q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt retLbl q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt retLbl q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt retLbl q₁) (liftStmt retLbl q₂)
  | .goto f => .goto (fun v => Sum.inr (f v.1))
  | .halt => .goto (fun _ => retLbl)

private lemma stepAux_liftStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (retLbl : Fin 6 ⊕ Λ) (q : TM2.Stmt Γ Λ σ) (v : σ) (aux : Bool × Option Bool)
    (S₀ : Fin 4 → List Bool) (S : ∀ k : K, List (Γ k)) :
    let r := TM2.stepAux q v S
    TM2.stepAux (liftStmt retLbl q) (v, aux) (liftStk S₀ S) =
      ⟨Option.casesOn r.l (some retLbl) (fun l => some (Sum.inr l)),
       (r.var, aux),
       liftStk S₀ r.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, liftStk]
    have hupd : Function.update (liftStk S₀ S) (Sum.inr k) (f v :: S k) =
        liftStk S₀ (Function.update S k (f v :: S k)) := by
      funext x
      cases x with
      | inl i => simp [liftStk]
      | inr k' =>
        by_cases hk : k' = k
        · subst hk; simp [liftStk]
        · simp [liftStk, Function.update_of_ne hk]
    rw [hupd]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, liftStk]
    have hupd : Function.update (liftStk S₀ S) (Sum.inr k) (S k).tail =
        liftStk S₀ (Function.update S k (S k).tail) := by
      funext x
      cases x with
      | inl i => simp [liftStk]
      | inr k' =>
        by_cases hk : k' = k
        · subst hk; simp [liftStk]
        · simp [liftStk, Function.update_of_ne hk]
    rw [hupd]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    dsimp only [liftStmt, TM2.stepAux]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private theorem h3_proof : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.H3 := by
  intro D ⟨M⟩
  let tm := M.tm
  let : DecidableEq tm.K := tm.kDecidableEq
  let : Fintype tm.K := tm.kFin
  let : Fintype tm.Λ := tm.ΛFin
  let : Fintype tm.σ := tm.σFin
  let e₀ : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let e₁ : tm.Γ tm.k₁ ≃ Bool := M.outputAlphabet
  let retLbl : Fin 6 ⊕ tm.Λ := Sum.inl 5
  let prog : Fin 6 ⊕ tm.Λ → TM2.Stmt (LiftΓ tm.Γ) (Fin 6 ⊕ tm.Λ) (tm.σ × Bool × Option Bool) :=
    fun q =>
    match q with
    | Sum.inr l => liftStmt retLbl (tm.m l)
    | Sum.inl 0 =>
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2 == some true)
          (.pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o)) <|
            .push (Sum.inl 2) (fun v => v.2.2.getD false) <|
              .goto (fun _ => Sum.inl 0))
          (.goto (fun _ => Sum.inl 1))
    | Sum.inl 1 =>
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inl 3) (fun v => v.2.2.getD false) <|
            .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o)) <|
              .branch (fun v => v.2.2.isSome)
                (.load (fun v => (v.1, v.2.2.getD false, v.2.2)) <|
                  .push (Sum.inl 3) (fun v => v.2.2.getD false) <|
                    .goto (fun _ => Sum.inl 2))
                (.goto (fun _ => Sum.inl 3)))
          (.goto (fun _ => Sum.inl 3))
    | Sum.inl 2 =>
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inl 3) (fun v => v.2.2.getD false) <| .goto (fun _ => Sum.inl 2))
          (.goto (fun _ => Sum.inl 3))
    | Sum.inl 3 =>
      .pop (Sum.inl 3) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inr tm.k₀) (fun v => e₀.symm (v.2.2.getD false)) <| .goto (fun _ => Sum.inl 3))
          (.goto (fun _ => Sum.inl 4))
    | Sum.inl 4 =>
      .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inr tm.k₀) (fun v => e₀.symm (v.2.2.getD false)) <| .goto (fun _ => Sum.inl 4))
          (.goto (fun _ => Sum.inr tm.main))
    | Sum.inl 5 =>
      .pop (Sum.inr tm.k₁) (fun v o => (v.1, v.2.1, o.map e₁)) <|
        .push (Sum.inl 1) (fun v => v.2.2.getD false == v.2.1) <|
          .load (fun _ => (tm.initialState, false, none)) .halt
  let N : FinTM2 :=
    { K := Fin 4 ⊕ tm.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := Sum.inl 0
      k₁ := Sum.inl 1
      Γ := LiftΓ tm.Γ
      Λ := Fin 6 ⊕ tm.Λ
      main := Sum.inl 0
      ΛFin := inferInstance
      σ := tm.σ × Bool × Option Bool
      initialState := (tm.initialState, false, none)
      σFin := inferInstance
      Γk₀Fin := inferInstance
      m := prog }
  let mkStk (s0 s1 s2 s3 : List Bool) (S : ∀ k : tm.K, List (tm.Γ k)) : ∀ k : N.K, List (N.Γ k) :=
    liftStk (fun i : Fin 4 => match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3) S
  let emptyM : ∀ k : tm.K, List (tm.Γ k) := fun _ => []
  have hmkStk_empty : ∀ S : ∀ k : tm.K, List (tm.Γ k),
      mkStk [] [] [] [] S = liftStk (fun _ => []) S := by
    intro S; funext k
    rcases k with (i | k')
    · fin_cases i <;> rfl
    · rfl
  have hupd_empty : Function.update emptyM tm.k₀ [] = emptyM := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [emptyM]
    · simp [Function.update_of_ne hk]
  have hphase0 : ∀ (a b acc : List Bool) (v : tm.σ) (h : Bool) (o : Option Bool),
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some ⟨some (Sum.inl 0), (v, h, o), mkStk (delimit a ++ b) [] acc [] emptyM⟩) =
        some ⟨some (Sum.inl 1), (v, h, some false), mkStk b [] (a.reverse ++ acc) [] emptyM⟩ := by
    intro a
    induction a with
    | nil =>
      intro b acc v h o
      refine ⟨1, le_rfl, ?_⟩
      change N.step ⟨some (Sum.inl 0), (v, h, o), mkStk (false :: b) [] acc [] emptyM⟩ = _
      simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
      congr 1; congr 1; funext k
      rcases k with (i | k')
      · fin_cases i <;> rfl
      · rfl
    | cons c t ih =>
      intro b acc v h o
      have h1 : N.step
          ⟨some (Sum.inl 0), (v, h, o), mkStk (delimit (c :: t) ++ b) [] acc [] emptyM⟩ =
          some ⟨some (Sum.inl 0), (v, h, some c), mkStk (delimit t ++ b) [] (c :: acc) [] emptyM⟩ := by
        simp [delimit_cons, FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> rfl
        · rfl
      have hr := rIn_step h1 (ih b (c :: acc) v h (some c))
      rw [List.length_cons, List.reverse_cons, List.append_assoc]
      exact hr
  have hphase2 : ∀ (rem s2 s3 : List Bool) (v : tm.σ) (h : Bool) (o : Option Bool),
      ∃ n ≤ rem.length + 1, (flip bind N.step)^[n]
        (some ⟨some (Sum.inl 2), (v, h, o), mkStk rem [] s2 s3 emptyM⟩) =
        some ⟨some (Sum.inl 3), (v, h, none), mkStk [] [] s2 (rem.reverse ++ s3) emptyM⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro s2 s3 v h o
      refine ⟨1, le_rfl, ?_⟩
      change N.step ⟨some (Sum.inl 2), (v, h, o), mkStk [] [] s2 s3 emptyM⟩ = _
      simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
      congr 1; congr 1; funext k
      rcases k with (i | k')
      · fin_cases i <;> rfl
      · rfl
    | cons c t ih =>
      intro s2 s3 v h o
      have h1 : N.step ⟨some (Sum.inl 2), (v, h, o), mkStk (c :: t) [] s2 s3 emptyM⟩ =
          some ⟨some (Sum.inl 2), (v, h, some c), mkStk t [] s2 (c :: s3) emptyM⟩ := by
        simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> rfl
        · rfl
      have hr := rIn_step h1 (ih s2 (c :: s3) v h (some c))
      rw [List.length_cons, List.reverse_cons, List.append_assoc]
      exact hr
  have hphase12 : ∀ (p2 : List Bool) (s2 : List Bool) (v : tm.σ) (o : Option Bool),
      ∃ n ≤ (bitEncode p2).length + 2, (flip bind N.step)^[n]
        (some ⟨some (Sum.inl 1), (v, false, o), mkStk (bitEncode p2) [] s2 [] emptyM⟩) =
        some ⟨some (Sum.inl 3), (v, p2.headD false, none),
          mkStk [] [] s2 (bitEncode p2).reverse emptyM⟩ := by
    intro p2 s2 v o
    cases p2 with
    | nil =>
      refine ⟨1, by simp [bitEncode_list_nil], ?_⟩
      change N.step ⟨some (Sum.inl 1), (v, false, o), mkStk (bitEncode []) [] s2 [] emptyM⟩ = _
      simp [bitEncode_list_nil, FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
      congr 1; congr 1; funext k
      rcases k with (i | k')
      · fin_cases i <;> rfl
      · rfl
    | cons b t =>
      have h1 : N.step
          ⟨some (Sum.inl 1), (v, false, o), mkStk (bitEncode (b :: t)) [] s2 [] emptyM⟩ =
          some ⟨some (Sum.inl 2), (v, b, some b),
            mkStk (false :: bitEncode t) [] s2 [b, true] emptyM⟩ := by
        simp [bitEncode_list_cons, FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> rfl
        · rfl
      have h2 := hphase2 (false :: bitEncode t) s2 [b, true] v b (some b)
      have hrev : (false :: bitEncode t).reverse ++ [b, true] = (bitEncode (b :: t)).reverse := by
        simp [bitEncode_list_cons, List.reverse_cons, List.append_assoc]
      rw [hrev] at h2
      have hlen : (false :: bitEncode t).length + 1 + 1 ≤ (bitEncode (b :: t)).length + 2 := by
        simp [bitEncode_list_cons]
      exact rIn_mono (rIn_step h1 h2) hlen
  have hphase3 : ∀ (rem s2 : List Bool) (acc : List (tm.Γ tm.k₀)) (v : tm.σ) (h : Bool) (o : Option Bool),
      ∃ n ≤ rem.length + 1, (flip bind N.step)^[n]
        (some ⟨some (Sum.inl 3), (v, h, o),
          mkStk [] [] s2 rem (Function.update emptyM tm.k₀ acc)⟩) =
        some ⟨some (Sum.inl 4), (v, h, none),
          mkStk [] [] s2 [] (Function.update emptyM tm.k₀ (rem.reverse.map e₀.symm ++ acc))⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro s2 acc v h o
      refine ⟨1, le_rfl, ?_⟩
      change N.step ⟨some (Sum.inl 3), (v, h, o),
        mkStk [] [] s2 [] (Function.update emptyM tm.k₀ acc)⟩ = _
      simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
      congr 1; congr 1; funext k
      rcases k with (i | k')
      · fin_cases i <;> rfl
      · rfl
    | cons c t ih =>
      intro s2 acc v h o
      have h1 : N.step
          ⟨some (Sum.inl 3), (v, h, o),
            mkStk [] [] s2 (c :: t) (Function.update emptyM tm.k₀ acc)⟩ =
          some ⟨some (Sum.inl 3), (v, h, some c),
            mkStk [] [] s2 t (Function.update emptyM tm.k₀ (e₀.symm c :: acc))⟩ := by
        simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> rfl
        · by_cases hk : k' = tm.k₀
          · subst hk; simp [liftStk]
          · simp [liftStk, Function.update_of_ne hk]
      have hr := rIn_step h1 (ih s2 (e₀.symm c :: acc) v h (some c))
      rw [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
      exact hr
  have hphase4 : ∀ (rem : List Bool) (acc : List (tm.Γ tm.k₀)) (v : tm.σ) (h : Bool) (o : Option Bool),
      ∃ n ≤ rem.length + 1, (flip bind N.step)^[n]
        (some ⟨some (Sum.inl 4), (v, h, o),
          mkStk [] [] rem [] (Function.update emptyM tm.k₀ acc)⟩) =
        some ⟨some (Sum.inr tm.main), (v, h, none),
          mkStk [] [] [] [] (Function.update emptyM tm.k₀ (rem.reverse.map e₀.symm ++ acc))⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc v h o
      refine ⟨1, le_rfl, ?_⟩
      change N.step ⟨some (Sum.inl 4), (v, h, o),
        mkStk [] [] [] [] (Function.update emptyM tm.k₀ acc)⟩ = _
      simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
      congr 1; congr 1; funext k
      rcases k with (i | k')
      · fin_cases i <;> rfl
      · rfl
    | cons c t ih =>
      intro acc v h o
      have h1 : N.step
          ⟨some (Sum.inl 4), (v, h, o),
            mkStk [] [] (c :: t) [] (Function.update emptyM tm.k₀ acc)⟩ =
          some ⟨some (Sum.inl 4), (v, h, some c),
            mkStk [] [] t [] (Function.update emptyM tm.k₀ (e₀.symm c :: acc))⟩ := by
        simp [FinTM2.step, TM2.step, N, prog, TM2.stepAux, mkStk, liftStk]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> rfl
        · by_cases hk : k' = tm.k₀
          · subst hk; simp [liftStk]
          · simp [liftStk, Function.update_of_ne hk]
      have hr := rIn_step h1 (ih (e₀.symm c :: acc) v h (some c))
      rw [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
      exact hr
  have hsim : ∀ (n : ℕ) (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
      (c_end : tm.Cfg) (aux : Bool × Option Bool),
      (flip bind tm.step)^[n] (some ⟨some l, v, S⟩) = some c_end →
      c_end.l = none →
      ∃ k ≤ n, (flip bind N.step)^[k]
        (some ⟨some (Sum.inr l), (v, aux), liftStk (fun _ => []) S⟩) =
        some ⟨some retLbl, (c_end.var, aux), liftStk (fun _ => []) c_end.stk⟩ := by
    intro n
    induction n with
    | zero =>
      intro l v S c_end aux hrun hhalt
      simp only [Function.iterate_zero, id_eq] at hrun
      have hceq : (⟨some l, v, S⟩ : tm.Cfg) = c_end := Option.some.inj hrun
      rw [← hceq] at hhalt
      simp at hhalt
    | succ n ih =>
      intro l v S c_end aux hrun hhalt
      rw [Function.iterate_succ_apply] at hrun
      change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l) v S)) = some c_end at hrun
      set r : tm.Cfg := TM2.stepAux (tm.m l) v S
      have hstepN : N.step
          ⟨some (Sum.inr l), (v, aux), liftStk (fun _ => []) S⟩ =
          some ⟨Option.casesOn r.l (some retLbl) (fun l' => some (Sum.inr l')),
            (r.var, aux), liftStk (fun _ => []) r.stk⟩ :=
        congrArg some (stepAux_liftStmt retLbl (tm.m l) v aux (fun _ => []) S)
      cases hrl : r.l with
      | none =>
        have hr_eq : r = c_end := by
          cases n with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at hrun
            exact Option.some.inj hrun
          | succ m =>
            rw [Function.iterate_succ_apply] at hrun
            have hnone : tm.step r = none := by
              change TM2.step tm.m r = none
              rcases r with ⟨rl, rv, rs⟩
              simp only at hrl
              subst hrl
              rfl
            change (flip bind tm.step)^[m] (tm.step r) = some c_end at hrun
            rw [hnone, iterate_bind_none] at hrun
            exact absurd hrun (by simp)
        subst hr_eq
        refine ⟨1, by omega, ?_⟩
        rw [Function.iterate_one]
        exact hstepN.trans (by rw [hrl])
      | some l' =>
        have hr_mk : (⟨some l', r.var, r.stk⟩ : tm.Cfg) = r := by
          rcases r with ⟨rl, rv, rs⟩
          simp only at hrl
          subst hrl
          rfl
        have hrec := ih l' r.var r.stk c_end aux (by rwa [hr_mk]) hhalt
        rw [hrl] at hstepN
        exact rIn_step hstepN hrec
  refine ⟨{
    tm := N
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := M.time + 2 * Polynomial.X + Polynomial.C 10
    outputsFun := fun p => by
      set a := bitEncode p.1
      set b := bitEncode p.2
      set inp := bitEncode p
      have hinp : inp = delimit a ++ b := bitEncode_prod_eq p
      have hlen_inp : inp.length = 2 * a.length + 1 + b.length := by
        rw [hinp, List.length_append, delimit_length]
      have hab_le : (bitEncode (p.1 ++ p.2)).length ≤ inp.length := by
        have ha_len : (bitEncode p.1).length = a.length := rfl
        have hb_len : (bitEncode p.2).length = b.length := rfl
        rw [bitEncode_list_append, List.length_append, ha_len, hb_len, hlen_inp]
        omega
      have hinit_eq : Turing.initList N (List.map (Equiv.refl Bool).invFun inp) =
          ⟨some (Sum.inl 0), (tm.initialState, false, none),
            mkStk (delimit a ++ b) [] [] [] emptyM⟩ := by
        have hmap : List.map (Equiv.refl Bool).invFun inp = inp := List.map_id inp
        rw [hmap]
        simp only [Turing.initList, N]
        congr 1
        funext k
        rcases k with (i | k')
        · fin_cases i <;> simp [mkStk, liftStk, hinp]
        · simp [mkStk, liftStk, emptyM]
      have h0 := hphase0 a b [] tm.initialState false none
      rw [List.append_nil] at h0
      have h12 := hphase12 p.2 a.reverse tm.initialState (some false)
      have h3 := hphase3 b.reverse a.reverse [] tm.initialState (p.2.headD false) none
      rw [List.reverse_reverse, List.append_nil, List.length_reverse, hupd_empty] at h3
      have h4 := hphase4 a.reverse (b.map e₀.symm) tm.initialState (p.2.headD false) none
      rw [List.reverse_reverse, List.length_reverse, ← List.map_append, ← bitEncode_list_append] at h4
      have hpre := rIn_trans (rIn_trans (rIn_trans h0 h12) h3) h4
      have hM := M.outputsFun (p.1 ++ p.2)
      let c_end : tm.Cfg := Turing.haltList tm (List.map e₁.symm (bitEncode (D (p.1 ++ p.2))))
      have hM_init : Function.update emptyM tm.k₀ (List.map e₀.symm (bitEncode (p.1 ++ p.2))) =
          (Turing.initList tm (List.map e₀.symm (bitEncode (p.1 ++ p.2)))).stk := by
        funext k
        by_cases hk : k = tm.k₀
        · subst hk; simp [Turing.initList]
        · simp [Turing.initList, hk, emptyM]
      have hsim_res := hsim hM.steps tm.main tm.initialState
        (Turing.initList tm (List.map e₀.symm (bitEncode (p.1 ++ p.2)))).stk
        c_end (p.2.headD false, none) hM.evals_in_steps rfl
      rw [← hM_init, ← hmkStk_empty] at hsim_res
      have hmid := rIn_trans hpre hsim_res
      have hpost : N.step
          ⟨some retLbl, (c_end.var, p.2.headD false, none),
            liftStk (fun _ => []) c_end.stk⟩ =
          some (Turing.haltList N [D (p.1 ++ p.2) == p.2.headD false]) := by
        have hc_k1 : c_end.stk tm.k₁ = [e₁.symm (D (p.1 ++ p.2))] := by
          dsimp only [c_end, Turing.haltList]
          rw [dif_pos rfl]
          rfl
        have hc_other : ∀ k' : tm.K, k' ≠ tm.k₁ → c_end.stk k' = [] := by
          intro k' hk'; simp [c_end, Turing.haltList, hk']
        simp [FinTM2.step, TM2.step, N, prog, retLbl, TM2.stepAux, liftStk, hc_k1,
          Turing.haltList]
        congr 1; congr 1; funext k
        rcases k with (i | k')
        · fin_cases i <;> simp [liftStk]
        · by_cases hk : k' = tm.k₁
          · subst hk; simp
          · simp [hk, liftStk, hc_other k' hk]
      have hall := rIn_trans hmid ⟨1, le_rfl, hpost⟩
      have htime : a.length + 1 + (b.length + 2) + (b.length + 1) + (a.length + 1) + hM.steps + 1 ≤
          Polynomial.eval inp.length (M.time + 2 * Polynomial.X + Polynomial.C 10) := by
        have hM_le : hM.steps ≤ M.time.eval inp.length :=
          hM.steps_le_m.trans (eval_mono M.time hab_le)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_C]
        omega
      have hex := rIn_mono hall htime
      change StateTransition.EvalsToInTime N.step
        (Turing.initList N (List.map (Equiv.refl Bool).invFun inp))
        (some (Turing.haltList N (List.map (Equiv.refl Bool).invFun
          [D (p.1 ++ p.2) == p.2.headD false])))
        (Polynomial.eval inp.length (M.time + 2 * Polynomial.X + Polynomial.C 10))
      rw [hinit_eq]
      change StateTransition.EvalsToInTime N.step _
        (some (Turing.haltList N [D (p.1 ++ p.2) == p.2.headD false])) _
      exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩
  }⟩

end YaoNextBitH3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.H3 :=
  YaoNextBitH3.h3_proof
