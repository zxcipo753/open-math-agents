import OMAStatements.S_arxiv_2511_03861

namespace OMA.R_arxiv_2511_03861_R2

open OMA.S_arxiv_2511_03861
open Filter

def H1 : Prop :=
  Tendsto (ternaryFrequency 0) atTop (nhds (1 / 3 : ℝ))

def H2 : Prop :=
  Tendsto (ternaryFrequency 1) atTop (nhds (1 / 3 : ℝ))

def H3 : Prop :=
  Tendsto (ternaryFrequency 2) atTop (nhds (1 / 3 : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_03861.main := by
  intro h0 h1 h2 d
  fin_cases d
  · exact h0
  · exact h1
  · exact h2

end OMA.R_arxiv_2511_03861_R2
