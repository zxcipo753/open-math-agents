import OMAReductions.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1

/-!
A separation bound on sparse squarefree linear forms suffices for the
near-tie test. The grouping of radicals is used only in the proof.
The comparator never needs to factor a radicand.
-/

open ComplexityTheory
namespace OMA.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1_H1_R1

/-- Separation at polynomial precision for distinct squarefree radicals. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ (L : ℕ) (s : Finset ℕ) (c : ℕ → ℤ), s.card ≤ L →
    (∀ k ∈ s, Squarefree k ∧ k % 8 = 1 ∧ k ≤ 2 ^ L ∧ |c k| ≤ (L : ℤ) * 2 ^ L) →
    (∃ k ∈ s, c k ≠ 0) →
    1 ≤ |(2 : ℝ) ^ (L ^ (d + 1)) * ∑ k ∈ s, (c k : ℝ) * Real.sqrt k|

/-- Size bounds for the binary encoding of the pair of lists. -/
def H2 : Prop :=
  ∀ a b : List ℕ, (∀ n ∈ a ++ b, n % 8 = 1) →
    let L := (BitstringEncoding.bitEncode (a,b)).length + 1
    (a ++ b).length ≤ L ∧ ∀ n ∈ a ++ b, n ≤ 2 ^ L

/-- A machine that always returns the affirmative bit. -/
def H3 : Prop := IsPolyTime (fun _ : List ℕ × List ℕ => true)

private theorem collect (s : Finset ℕ) (r w : ℕ → ℕ) (B : ℕ) (l : List ℕ)
    (h : ∀ n ∈ l, r n ∈ s ∧ w n ≤ B ∧ w n ^ 2 * r n = n) :
    ∃ c : ℕ → ℕ, (∀ k, c k ≤ l.length * B) ∧
      (l.map (fun n : ℕ => Real.sqrt (n : ℝ))).sum =
        ∑ k ∈ s, (c k : ℝ) * Real.sqrt k := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons n l ih =>
    obtain ⟨hr,hw,he⟩ := h n List.mem_cons_self
    obtain ⟨c,hc,hs⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨fun k => (if r n = k then w n else 0) + c k, ?_, ?_⟩
    · intro k
      rw [List.length_cons, Nat.succ_mul]
      specialize hc k
      dsimp only
      split <;> omega
    · have root : Real.sqrt n = (w n : ℝ) * Real.sqrt (r n) := by
        have e : (n : ℝ) = (w n : ℝ) ^ 2 * (r n : ℝ) := by exact_mod_cast he.symm
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      simp only [List.map_cons, List.sum_cons, root, hs, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      congr 1
      simp [ite_mul, hr]

private theorem residue (x y : ℕ) (h : (x ^ 2 * y) % 8 = 1) : y % 8 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  generalize hx : x % 8 = a at h
  have ha : a < 8 := hx ▸ Nat.mod_lt x (by decide)
  interval_cases a <;> norm_num at h <;> omega

theorem main : H1 → H2 → H3 → OMA.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1.H1 := by
  rintro ⟨d, gap⟩ budget machine
  refine ⟨d, fun _ => true, machine, ?_⟩
  intro a b hmod near
  let L := (BitstringEncoding.bitEncode (a,b)).length + 1
  obtain ⟨hlen,hsize⟩ := budget a b hmod
  change (a ++ b).length ≤ L at hlen
  choose r w fact using Nat.sq_mul_squarefree
  let s := ((a ++ b).map r).toFinset
  have card : s.card ≤ L := List.toFinset_card_le _ |>.trans (by simpa using hlen)
  have data (n : ℕ) (hn : n ∈ a ++ b) : r n ∈ s ∧ w n ≤ 2 ^ L ∧ w n ^ 2 * r n = n := by
    have pos : 0 < n := by have := hmod n hn; omega
    have dv : w n ∣ n := by
      exact (dvd_mul_of_dvd_left (dvd_pow_self (w n) (by decide : 2 ≠ 0)) (r n)).trans (dvd_of_eq (fact n).1)
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,hn,rfl⟩),
      (Nat.le_of_dvd pos dv).trans (hsize n hn), (fact n).1⟩
  obtain ⟨u,hu,ea⟩ := collect s r w (2 ^ L) a fun n hn => data n (List.mem_append_left _ hn)
  obtain ⟨v,hv,eb⟩ := collect s r w (2 ^ L) b fun n hn => data n (List.mem_append_right _ hn)
  let c := fun k => (u k : ℤ) - v k
  have bounds (k : ℕ) (hk : k ∈ s) :
      Squarefree k ∧ k % 8 = 1 ∧ k ≤ 2 ^ L ∧ |c k| ≤ (L : ℤ) * 2 ^ L := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have pos : 0 < n := by have := hmod n hn; omega
    refine ⟨(fact n).2, residue (w n) _ (by rw [(fact n).1]; exact hmod n hn),
      (Nat.le_of_dvd pos ⟨w n ^ 2, by rw [mul_comm]; exact (fact n).1.symm⟩).trans
        (hsize n hn), ?_⟩
    rw [List.length_append] at hlen
    have ua : (u (r n) : ℤ) ≤ (L : ℤ) * 2 ^ L := by
      exact_mod_cast (hu (r n)).trans (Nat.mul_le_mul_right _ (by omega : a.length ≤ L))
    have vb : (v (r n) : ℤ) ≤ (L : ℤ) * 2 ^ L := by
      exact_mod_cast (hv (r n)).trans (Nat.mul_le_mul_right _ (by omega : b.length ≤ L))
    unfold c
    exact abs_le.mpr (by constructor <;> omega)
  have eq : (∑ k ∈ s, (c k : ℝ) * Real.sqrt k) =
      (a.map (fun n : ℕ => Real.sqrt (n : ℝ))).sum - (b.map (fun n : ℕ => Real.sqrt (n : ℝ))).sum := by
    simp [c, sub_mul, Finset.sum_sub_distrib, ea, eb]
  have zero : ∀ k ∈ s, c k = 0 := by
    intro k hk
    by_contra hn
    have bad := gap L s c card bounds ⟨k,hk,hn⟩
    rw [eq] at bad
    exact near.not_ge bad
  rw [Finset.sum_eq_zero (fun k hk => by rw [zero k hk]; simp)] at eq
  exact (decide_eq_true (le_of_eq (sub_eq_zero.mp eq.symm))).symm

end OMA.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1_H1_R1
