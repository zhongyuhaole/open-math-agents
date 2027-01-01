import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H2
-- Exact 2D finite Parseval identity on (Fin M)² for real-valued functions supported on S ⊆ [0, M)².

namespace OMA.R14H4R1H2Proof

open Finset Complex

private lemma sum_exp_orthog (M : ℕ) (hM : 0 < M) (a b : ℕ) (ha : a < M) (hb : b < M) :
    ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℂ) * ((a : ℂ) - (b : ℂ))) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hab : a = b
  · subst hab
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hab]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (M : ℂ)))
    have hterm : ∀ k : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℂ) * ((a : ℂ) - (b : ℂ))) / (M : ℂ))) = ζ ^ k.1 := by
      intro k
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hsum_eq : ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℂ) * ((a : ℂ) - (b : ℂ))) / (M : ℂ))) =
        ∑ k ∈ Finset.range M, ζ ^ k := by
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) M]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num)
          exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hdiv : ((a : ℂ) - (b : ℂ)) / (M : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hn]; ring
      have hmul : (a : ℂ) - (b : ℂ) = (n : ℂ) * (M : ℂ) := by
        rw [← hdiv, div_mul_cancel₀ _ hMc]
      have hint : (a : ℤ) - (b : ℤ) = n * (M : ℤ) := by
        have hc : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
          push_cast; exact hmul
        exact Int.cast_injective hc
      have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hn_ne : n ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hint; exact hab_ne hint
      have habs : ((M : ℤ)) ≤ |n * (M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (M : ℤ) by omega)]
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
        nlinarith
      rw [← hint] at habs
      have hlt : |(a : ℤ) - (b : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    have hpow : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (M : ℂ))) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [hsum_eq, geom_sum_eq hne, hpow, sub_self, zero_div]

end OMA.R14H4R1H2Proof

open Finset Complex in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1.H2 := by
  intro M hM S f hS
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let e : Fin M → Fin M → ℕ × ℕ → ℂ := fun k₁ k₂ q =>
    Complex.exp (2 * Real.pi * Complex.I * (((k₁.1 * q.1 + k₂.1 * q.2 : ℕ) : ℂ) / (M : ℂ)))
  have hconj_e : ∀ k₁ k₂ q, starRingEnd ℂ (e k₁ k₂ q) =
      Complex.exp (-(2 * Real.pi * Complex.I * (((k₁.1 * q.1 + k₂.1 * q.2 : ℕ) : ℂ) / (M : ℂ)))) := by
    intro k₁ k₂ q
    dsimp only [e]
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_div₀, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hprod_e : ∀ k₁ k₂ q q',
      e k₁ k₂ q * starRingEnd ℂ (e k₁ k₂ q') =
        Complex.exp (2 * Real.pi * Complex.I * (((k₁.1 : ℂ) * ((q.1 : ℂ) - (q'.1 : ℂ))) / (M : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (((k₂.1 : ℂ) * ((q.2 : ℂ) - (q'.2 : ℂ))) / (M : ℂ))) := by
    intro k₁ k₂ q q'
    rw [hconj_e]
    dsimp only [e]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum_c :
      (∑ k₁ : Fin M, ∑ k₂ : Fin M, (‖∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q‖ ^ 2 : ℂ)) =
        ((M : ℂ) ^ 2) * ∑ q ∈ S, ((f q : ℂ) ^ 2) := by
    have hnorm : ∀ k₁ k₂ : Fin M,
        (‖∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q‖ ^ 2 : ℂ) =
          ∑ q ∈ S, ∑ q' ∈ S, ((f q : ℂ) * (f q' : ℂ)) * (e k₁ k₂ q * starRingEnd ℂ (e k₁ k₂ q')) := by
      intro k₁ k₂
      have hsq : (‖∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q‖ ^ 2 : ℂ) =
          (∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q) * starRingEnd ℂ (∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hsq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
    calc ∑ k₁ : Fin M, ∑ k₂ : Fin M, (‖∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q‖ ^ 2 : ℂ)
        = ∑ k₁ : Fin M, ∑ k₂ : Fin M, ∑ q ∈ S, ∑ q' ∈ S,
            ((f q : ℂ) * (f q' : ℂ)) * (e k₁ k₂ q * starRingEnd ℂ (e k₁ k₂ q')) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => hnorm k₁ k₂
      _ = ∑ k₁ : Fin M, ∑ q ∈ S, ∑ q' ∈ S, ∑ k₂ : Fin M,
            ((f q : ℂ) * (f q' : ℂ)) * (e k₁ k₂ q * starRingEnd ℂ (e k₁ k₂ q')) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q ∈ S, ∑ q' ∈ S, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
            ((f q : ℂ) * (f q' : ℂ)) * (e k₁ k₂ q * starRingEnd ℂ (e k₁ k₂ q')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q ∈ S, ∑ q' ∈ S, ((f q : ℂ) * (f q' : ℂ)) *
            ((∑ k₁ : Fin M, Complex.exp (2 * Real.pi * Complex.I * (((k₁.1 : ℂ) * ((q.1 : ℂ) - (q'.1 : ℂ))) / (M : ℂ)))) *
             (∑ k₂ : Fin M, Complex.exp (2 * Real.pi * Complex.I * (((k₂.1 : ℂ) * ((q.2 : ℂ) - (q'.2 : ℂ))) / (M : ℂ))))) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [hprod_e]
      _ = ∑ q ∈ S, ∑ q' ∈ S, if q = q' then ((M : ℂ) ^ 2) * ((f q : ℂ) ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => ?_
          rw [OMA.R14H4R1H2Proof.sum_exp_orthog M hM q.1 q'.1 (hS q hq).1 (hS q' hq').1,
              OMA.R14H4R1H2Proof.sum_exp_orthog M hM q.2 q'.2 (hS q hq).2 (hS q' hq').2]
          by_cases hqq : q = q'
          · subst hqq; simp; ring
          · have hne : q.1 ≠ q'.1 ∨ q.2 ≠ q'.2 := by
              by_contra h; push_neg at h; exact hqq (Prod.ext h.1 h.2)
            rw [if_neg hqq]
            rcases hne with h1 | h2
            · simp [h1]
            · simp [h2]
      _ = ∑ q ∈ S, ((M : ℂ) ^ 2) * ((f q : ℂ) ^ 2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_ite_eq S q (fun _ => ((M : ℂ) ^ 2) * ((f q : ℂ) ^ 2)), if_pos hq]
      _ = ((M : ℂ) ^ 2) * ∑ q ∈ S, ((f q : ℂ) ^ 2) := (Finset.mul_sum _ _ _).symm
  have hsum_r : (∑ k₁ : Fin M, ∑ k₂ : Fin M, ‖∑ q ∈ S, (f q : ℂ) * e k₁ k₂ q‖ ^ 2) =
      ((M : ℝ) ^ 2) * ∑ q ∈ S, (f q) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hsum_c
  rw [hsum_r]
  field_simp
