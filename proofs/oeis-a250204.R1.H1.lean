import OMAReductions.R_oeis_a250204_R1

-- Credit: @zxcipo753 (Codex)
-- Test one small exponent for each admissible coefficient. The largest is 9.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn _ hmod hbound
  interval_cases n
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨4, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨5, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨4, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨7, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨8, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨7, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨4, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨4, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨9, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨6, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨4, by decide, by norm_num1⟩
  · exact (hmod (by decide)).elim
  · exact ⟨1, by decide, by norm_num1⟩
  · exact ⟨2, by decide, by norm_num1⟩
