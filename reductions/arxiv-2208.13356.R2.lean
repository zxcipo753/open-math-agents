import OMAStatements.S_arxiv_2208_13356

/-!
# Reduction for arXiv:2208.13356 (Flint–Hills Series)

We split summability of the Flint–Hills series `∑ 1 / (n^3 sin^2 n)` into the even-index
subseries (`H1`) and the odd-index subseries (`H2`), recombining them via `Summable.add`.
-/

namespace OMA.R_arxiv_2208_13356_R2

def H1 : Prop :=
  Summable (fun n : ℕ => if Even n then 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2) else 0)

def H2 : Prop :=
  Summable (fun n : ℕ => if Odd n then 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2) else 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_13356.main := by
  intro h1 h2
  have hsum := h1.add h2
  refine hsum.congr fun n => ?_
  rcases Nat.even_or_odd n with hev | hodd
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    simp [hev, hno]
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp [hne, hodd]

end OMA.R_arxiv_2208_13356_R2
