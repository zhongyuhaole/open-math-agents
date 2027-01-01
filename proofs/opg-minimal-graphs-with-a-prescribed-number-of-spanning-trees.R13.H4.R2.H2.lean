import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2

-- Proof of R13.H4.R2.H2 (elementary L²-variance to box-miss-fraction bridge).

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2.H2 := by
  intro B hit U μ hsub hsupp hl2
  classical
  by_cases hB : B.card = 0
  · simp [hB]
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (500 * U) := by positivity
  have hsdiff_card : ((B \ hit).card : ℝ) = (B.card : ℝ) - (hit.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hle : ((B \ hit).card : ℝ) * (1 / (B.card : ℝ) ^ 2) ≤
      ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 := by
    calc ((B \ hit).card : ℝ) * (1 / (B.card : ℝ) ^ 2)
        = ∑ _q ∈ B \ hit, (1 / (B.card : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div_pow]
      _ = ∑ q ∈ B \ hit, (μ q - 1 / (B.card : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun q hq => by
            have ⟨hqB, hqn⟩ := Finset.mem_sdiff.mp hq
            rw [hsupp q hqB hqn, zero_sub, neg_sq]
      _ ≤ ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
  have hcomb : ((B.card : ℝ) - (hit.card : ℝ)) * (1 / (B.card : ℝ) ^ 2) ≤
      1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by
    rw [← hsdiff_card]; exact le_trans hle hl2
  have hmul : ((B.card : ℝ) - (hit.card : ℝ)) * (2 : ℝ) ^ (500 * U) ≤ (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (B.card : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U) := by positivity
    have := mul_le_mul_of_nonneg_right hcomb hpos.le
    have hL : ((B.card : ℝ) - (hit.card : ℝ)) * (1 / (B.card : ℝ) ^ 2) * ((B.card : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) =
        ((B.card : ℝ) - (hit.card : ℝ)) * (2 : ℝ) ^ (500 * U) := by field_simp
    have hR : 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) * ((B.card : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) =
        (B.card : ℝ) := by field_simp
    linarith
  have hnat : (((B.card - hit.card) * 2 ^ (500 * U) : ℕ) : ℝ) ≤ (B.card : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (Finset.card_le_card hsub), Nat.cast_pow, Nat.cast_ofNat]
    exact hmul
  exact_mod_cast hnat
