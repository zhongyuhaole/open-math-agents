import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13

-- Proof of R13.H3 (sheared-band 2D-to-1D bilinear covering with H = max 1 ⌊c₁ X / lg⌋₊,
-- Q = ⌊X^η⌋₊, and miss fraction ≤ 1 / 2^(500 U)).
-- Reuses R10.H3's elementary Bonferroni/CRT engine `exists_coprime_bilinear_solution` verbatim
-- by embedding axis-aligned sub-rectangles inside the sheared bands B_shear(X₁) and B_shear(X₂).

-- Proof of R10.H3 (2D-to-1D bilinear covering from high-density gcd(τ, F, M_Q) = 1 boxes B
-- to all sufficiently large n ≥ N₀).
-- Strategy (100% elementary, zero external sieves):
--   1. Erdős central-binomial primorial bound: ∏_{p ≤ m} p ≤ 4^m.
--   2. Dyadic bound: ∑_{p ≤ Y} 1/p ≤ 4 * (log₂(log₂ Y + 1) + 1) + 1, hence
--      ∏_{p ∈ S} (1 - 1/p) ≥ 1 / (2^16 * (log₂ Y + 2)^12) for any S ⊆ primes ≤ Y.
--   3. Odd-degree Bonferroni inequality + CRT on S_small = {p ∣ n : p ≤ Y} with
--      Y = (b + 1)^3, K_ap = 2^(80 * U), M = 2^(100 * U) * K_mult ≪ 2^(500 * U₂).
--   4. Every good p₁ ∈ good₁ ∩ hit X₁ maps strictly injectively to a coprime solution
--      q = (c, d') ∈ B₂ ⊆ B(X₂) (since Nat.Coprime c d' ⇒ q ∈ B(X₂)), and pigeonhole
--      against |B(X₂) \ hit X₂| ≤ X₂ * H₂ / 2^(500 * U₂) finishes the proof.

section R10H3Helpers

open Finset

/-! ### Part 1: Elementary harmonic, logarithm, and primorial bounds -/

private lemma sum_inv_Ico_pow_two (m : ℕ) :
    ∑ k ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) ≤ 1 := by
  calc ∑ k ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ)
      ≤ ∑ _k ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
        Finset.sum_le_sum fun k hk =>
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
    _ = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        congr 2; rw [pow_succ]; omega
    _ = 1 := by field_simp

private lemma sum_inv_Ico_one_pow (m : ℕ) :
    ∑ k ∈ Ico (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Ico (1 : ℕ) (2 ^ (m + 1)) =
        Ico (1 : ℕ) (2 ^ m) ∪ Ico (2 ^ m : ℕ) (2 ^ (m + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.one_le_pow m 2 (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))).symm
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    push_cast; linarith [sum_inv_Ico_pow_two m]

private lemma sum_inv_Icc_le_log2 (Y : ℕ) :
    ∑ k ∈ Icc (1 : ℕ) Y, (1 : ℝ) / (k : ℝ) ≤ ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by
  have hsub : Icc (1 : ℕ) Y ⊆ Ico (1 : ℕ) (2 ^ (Nat.log 2 Y + 1)) := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) Y
    exact Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    (sum_inv_Ico_one_pow (Nat.log 2 Y + 1))

private lemma choose_two_mul_add_one_le (k : ℕ) : Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at this
    exact this.symm
  have hsum : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
      ∑ i ∈ range (2 * k + 2), Nat.choose (2 * k + 1) i := by
    have hdisj : Disjoint ({k} : Finset ℕ) ({k + 1} : Finset ℕ) := by simp
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (2 * k + 2) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by omega)
    calc Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1)
        = ∑ i ∈ ({k, k + 1} : Finset ℕ), Nat.choose (2 * k + 1) i := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ i ∈ range (2 * k + 2), Nat.choose (2 * k + 1) i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hpow : ∑ i ∈ range (2 * k + 2), Nat.choose (2 * k + 1) i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have h4 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]; norm_num
  omega

private lemma prod_dvd_of_nat_coprime {S : Finset ℕ} {n : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q)
    (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cop : Nat.Coprime a (∏ p ∈ T, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        hcop a (Finset.mem_insert_self a T) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a T))
      (ih (fun p hp q hq => hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma prod_primes_Ioc_le_choose (k : ℕ) :
    ∏ p ∈ (Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ∣ Nat.choose (2 * k + 1) k := by
  refine prod_dvd_of_nat_coprime ?_ ?_
  · intro p hp q hq hne
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hne
  · intro p hp
    have ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hpI
    have hd_num : p ∣ (2 * k + 1).factorial := hpr.dvd_factorial.mpr hle
    have hnd_k : ¬ p ∣ k.factorial := by
      intro hd; have := hpr.dvd_factorial.mp hd; omega
    have hnd_k1 : ¬ p ∣ (k + 1).factorial := by
      intro hd; have := hpr.dvd_factorial.mp hd; omega
    have hfac : Nat.choose (2 * k + 1) k * k.factorial * (k + 1).factorial =
        (2 * k + 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
      rwa [show 2 * k + 1 - k = k + 1 by omega] at this
    rw [← hfac] at hd_num
    exact ((hpr.dvd_mul.mp hd_num).resolve_right hnd_k1 |> hpr.dvd_mul.mp).resolve_right hnd_k

private lemma primorial_le_four_pow_R9 : ∀ m : ℕ,
    ∏ p ∈ (Icc 1 m).filter Nat.Prime, p ≤ 4 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 2
    · interval_cases m <;> decide
    · by_cases heven : m % 2 = 0
      · have hno : ¬ m.Prime := by
          intro hpr
          have := hpr.eq_two_or_odd
          omega
        have heq : (Icc 1 m).filter Nat.Prime = (Icc 1 (m - 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hpr⟩
            exact ⟨⟨h1, by by_contra h; exact hno (show p = m by omega ▸ hpr)⟩, hpr⟩
          · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨h1, by omega⟩, hpr⟩
        rw [heq]
        exact le_trans (ih (m - 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      · set k := m / 2
        have hm_eq : m = 2 * k + 1 := by omega
        rw [hm_eq]
        have hsplit : (Icc 1 (2 * k + 1)).filter Nat.Prime =
            (Icc 1 (k + 1)).filter Nat.Prime ∪ (Ioc (k + 1) (2 * k + 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hpr⟩
            by_cases hp : p ≤ k + 1
            · exact Or.inl ⟨⟨h1, hp⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
          · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
            · exact ⟨⟨h1, by omega⟩, hpr⟩
            · exact ⟨⟨by omega, h2⟩, hpr⟩
        have hdisj : Disjoint ((Icc 1 (k + 1)).filter Nat.Prime)
            ((Ioc (k + 1) (2 * k + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ p ∈ (Icc 1 (k + 1)).filter Nat.Prime, p ≤ 4 ^ (k + 1) :=
          ih (k + 1) (by omega)
        have h2 : ∏ p ∈ (Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ≤ 4 ^ k :=
          le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) (prod_primes_Ioc_le_choose k))
            (choose_two_mul_add_one_le k)
        calc _ ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul h1 h2
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; ring

private lemma sum_inv_primes_dyadic (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
  set S := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hprod_le : ∏ p ∈ S, p ≤ 4 ^ (2 ^ (j + 1)) := by
    have hsub : S ⊆ (Icc 1 (2 ^ (j + 1))).filter Nat.Prime := fun p hp => by
      have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_Ico.mp hI).2.le⟩, hpr⟩
    exact le_trans (Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_le) (primorial_le_four_pow_R9 _)
  have hpow_le : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ j) ^ S.card = ∏ _p ∈ S, 2 ^ j := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have hcard_le : j * S.card ≤ 2 ^ (j + 2) := by
    have h1 : 2 ^ (j * S.card) ≤ 2 ^ (2 ^ (j + 2)) := by
      calc 2 ^ (j * S.card) = (2 ^ j) ^ S.card := by rw [pow_mul]
        _ ≤ 4 ^ (2 ^ (j + 1)) := le_trans hpow_le hprod_le
        _ = (2 ^ 2) ^ (2 ^ (j + 1)) := by norm_num
        _ = 2 ^ (2 * 2 ^ (j + 1)) := by rw [← pow_mul]
        _ = 2 ^ (2 ^ (j + 2)) := by congr 1; ring
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  have hcr : (S.card : ℝ) ≤ 4 * (2 ^ j : ℝ) / (j : ℝ) := by
    have hjr : (0 : ℝ) < (j : ℝ) := by positivity
    rw [le_div_iff₀ hjr]
    have hc : (j : ℝ) * (S.card : ℝ) ≤ ((2 ^ (j + 2) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at hc
    have : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; ring
    linarith
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ S, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
        Finset.sum_le_sum fun p hp =>
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
    _ = (S.card : ℝ) / (2 ^ j : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (4 * (2 ^ j : ℝ) / (j : ℝ)) / (2 ^ j : ℝ) := div_le_div_of_nonneg_right hcr (by positivity)
    _ = 4 / (j : ℝ) := by field_simp

private lemma sum_inv_primes_le_loglog (Y : ℕ) :
    ∑ p ∈ (Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 * ((Nat.log 2 (Nat.log 2 Y + 1) + 1 : ℕ) : ℝ) := by
  set L := Nat.log 2 Y + 1
  have hsub : (Icc 1 Y).filter Nat.Prime ⊆
      (Icc 1 L).biUnion fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime := by
    intro p hp
    have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    have hpY : p ≤ Y := (Finset.mem_Icc.mp hI).2
    have hlog_ge : 1 ≤ Nat.log 2 p := by
      have h2 := Nat.log_mono_right (b := 2) hpr.two_le
      rwa [show Nat.log 2 2 = 1 by decide] at h2
    have hlog_le : Nat.log 2 p ≤ L := by
      have h1 := Nat.log_mono_right (b := 2) hpY; dsimp only [L]; exact Nat.le_succ_of_le h1
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨hlog_ge, hlog_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by exact hpr.ne_zero),
        Nat.lt_pow_succ_log_self (by omega) p⟩, hpr⟩⟩
  have hbiu : ∀ (T : Finset ℕ) (F : ℕ → Finset ℕ),
      ∑ p ∈ T.biUnion F, (1 : ℝ) / (p : ℝ) ≤ ∑ j ∈ T, ∑ p ∈ F j, (1 : ℝ) / (p : ℝ) := by
    intro T F; induction T using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 : ∑ p ∈ F a ∪ S.biUnion F, (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ F a, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S.biUnion F, (1 : ℝ) / (p : ℝ) := by
        have hsd : F a ∪ S.biUnion F = F a ∪ (S.biUnion F \ F a) := (Finset.union_sdiff_self_eq_union).symm
        rw [hsd, Finset.sum_union Finset.disjoint_sdiff]
        have hle : ∑ p ∈ S.biUnion F \ F a, (1 : ℝ) / (p : ℝ) ≤
            ∑ p ∈ S.biUnion F, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
        linarith
      linarith
  calc ∑ p ∈ (Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        hbiu _ _
    _ ≤ ∑ j ∈ Icc 1 L, 4 / (j : ℝ) :=
        Finset.sum_le_sum fun j hj => sum_inv_primes_dyadic j (Finset.mem_Icc.mp hj).1
    _ = 4 * ∑ j ∈ Icc 1 L, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 4 * ((Nat.log 2 L + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log2 L) (by norm_num)

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ h1mx]; nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : (1 - x)⁻¹ ≤ Real.exp (2 * x) := le_trans h1 h2
  have h4 : (Real.exp (2 * x))⁻¹ ≤ 1 - x := by
    have := (inv_le_inv₀ (Real.exp_pos (2 * x)) (inv_pos.mpr h1mx)).mpr h3
    simpa only [inv_inv] using this
  rwa [← Real.exp_neg, show -(2 * x) = -2 * x by ring] at h4

private lemma prod_one_sub_inv_primes_ge (Y : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Y) :
    (1 : ℝ) / ((2 ^ 16 : ℝ) * ((Nat.log 2 Y + 2 : ℕ) : ℝ) ^ 12) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
  set L := Nat.log 2 Y + 1
  have hS_sub : S ⊆ (Icc 1 Y).filter Nat.Prime := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS p hp).1.one_le, (hS p hp).2⟩, (hS p hp).1⟩
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 4 * ((Nat.log 2 L + 1 : ℕ) : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity)
      (sum_inv_primes_le_loglog Y)
  have hprod_exp : Real.exp (-2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.two_le
    exact exp_neg_two_le_one_sub (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hexp_le : Real.exp (2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      (2 ^ 16 : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 12 := by
    have he_le : Real.exp 1 ≤ 2 ^ (3 / 2 : ℝ) := by
      have h1 : Real.exp 1 ≤ (2.72 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : (2.72 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 3 := by norm_num
      have h3 : (2.72 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      exact le_trans h1 h3
    have h8 : 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 8 * ((Nat.log 2 L + 1 : ℕ) : ℝ) := by linarith
    have he_pow : Real.exp (8 * ((Nat.log 2 L + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (12 * (Nat.log 2 L + 1)) := by
      calc Real.exp (8 * ((Nat.log 2 L + 1 : ℕ) : ℝ))
          = (Real.exp 1) ^ (8 * (Nat.log 2 L + 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (8 * (Nat.log 2 L + 1)) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he_le _
        _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ((8 * (Nat.log 2 L + 1) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (12 * (Nat.log 2 L + 1)) := by
            rw [show (3 / 2 : ℝ) * ((8 * (Nat.log 2 L + 1) : ℕ) : ℝ) =
                ((12 * (Nat.log 2 L + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hL_pow : 2 ^ (Nat.log 2 L + 1) ≤ 2 * (L + 1) := by
      have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
    have hnat : 2 ^ (12 * (Nat.log 2 L + 1)) ≤ 2 ^ 16 * (L + 1) ^ 12 := by
      calc 2 ^ (12 * (Nat.log 2 L + 1))
          = (2 ^ (Nat.log 2 L + 1)) ^ 12 := by rw [← pow_mul, mul_comm]
        _ ≤ (2 * (L + 1)) ^ 12 := Nat.pow_le_pow_left hL_pow 12
        _ = 2 ^ 12 * (L + 1) ^ 12 := by rw [mul_pow]
        _ ≤ 2 ^ 16 * (L + 1) ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
    have hreal : (2 : ℝ) ^ (12 * (Nat.log 2 L + 1)) ≤ (2 ^ 16 : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 12 := by
      exact_mod_cast hnat
    exact le_trans (Real.exp_le_exp.mpr h8) (le_trans he_pow hreal)
  have hinv : (1 : ℝ) / ((2 ^ 16 : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 12) ≤
      Real.exp (-2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
    rw [show -2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = -(2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) by ring,
        Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp_le
  exact le_trans hinv hprod_exp

/-! ### Part 2: Odd-degree Bonferroni inequality with CRT -/

private lemma alt_sum_choose_odd (k m : ℕ) (hm : m % 2 = 1) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) ≤ if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    have h0 : ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      · intro h; simp at h
    linarith
  | succ k' =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hid : ∀ r : ℕ, ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((k' + 1).choose j : ℝ) =
        (-1 : ℝ) ^ r * (k'.choose r : ℝ) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
        push_cast; ring
    rw [hid m]
    have hneg : (-1 : ℝ) ^ m = -1 := by
      obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      rw [pow_add, pow_mul]; norm_num
    rw [hneg]
    have hnn : (0 : ℝ) ≤ (k'.choose m : ℝ) := Nat.cast_nonneg _
    linarith

private lemma prod_one_sub_eq_sum_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 - f p) = ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have h1 : (1 - f a) * ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p =
          (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) +
          ∑ D ∈ S.powerset, (-1 : ℝ) ^ (D.card + 1) * (f a * ∏ p ∈ D, f p) := by
        rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun D _ => by rw [pow_succ]; ring
      rw [h1, Finset.sum_image]
      · congr 1; refine Finset.sum_congr rfl fun D hD => ?_
        have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
        rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD]
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa only [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a D))

private lemma card_powersetCard_sum_prod_le (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) :
    ∀ j : ℕ, ((j.factorial : ℝ) * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, f p) ≤ (∑ p ∈ S, f p) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ∀ D ∈ S.powersetCard (j + 1),
        ((j + 1 : ℕ) : ℝ) * ∏ p ∈ D, f p =
          ∑ a ∈ D, f a * ∏ p ∈ D.erase a, f p := by
      intro D hD
      have hc : D.card = j + 1 := (Finset.mem_powersetCard.mp hD).2
      have hterm : ∀ a ∈ D, f a * ∏ p ∈ D.erase a, f p = ∏ p ∈ D, f p := fun a ha =>
        Finset.mul_prod_erase D f ha
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hc, nsmul_eq_mul]
    have hbij : ∑ D ∈ S.powersetCard (j + 1), ∑ a ∈ D, f a * ∏ p ∈ D.erase a, f p ≤
        ∑ a ∈ S, f a * ∑ E ∈ S.powersetCard j, ∏ p ∈ E, f p := by
      have hrewrite : ∑ D ∈ S.powersetCard (j + 1), ∑ a ∈ D, f a * ∏ p ∈ D.erase a, f p =
          ∑ D ∈ S.powersetCard (j + 1), ∑ a ∈ S,
            if a ∈ D then f a * ∏ p ∈ D.erase a, f p else 0 := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [← Finset.sum_filter]
        congr 1; ext a; simp only [Finset.mem_filter]
        exact ⟨fun ha => ⟨(Finset.mem_powersetCard.mp hD).1 ha, ha⟩, And.right⟩
      rw [hrewrite, Finset.sum_comm]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hinj : Set.InjOn (fun D : Finset ℕ => D.erase a)
          (((S.powersetCard (j + 1)).filter (fun D => a ∈ D)) : Set (Finset ℕ)) := by
        intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∈ D₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hD₁)).2
        have ha2 : a ∈ D₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hD₂)).2
        have := congrArg (insert a) heq
        simpa only [Finset.insert_erase ha1, Finset.insert_erase ha2] using this
      have hsub : ((S.powersetCard (j + 1)).filter (fun D => a ∈ D)).image (fun D => D.erase a) ⊆
          S.powersetCard j := by
        intro E hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨hDpc, haD⟩ := Finset.mem_filter.mp hD
        obtain ⟨hDS, hDc⟩ := Finset.mem_powersetCard.mp hDpc
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hDS |> fun h =>
          le_trans h (Finset.erase_subset a S), by rw [Finset.card_erase_of_mem haD, hDc]; omega⟩
      calc ∑ D ∈ (S.powersetCard (j + 1)).filter (fun D => a ∈ D), f a * ∏ p ∈ D.erase a, f p
          = ∑ E ∈ ((S.powersetCard (j + 1)).filter (fun D => a ∈ D)).image (fun D => D.erase a),
              f a * ∏ p ∈ E, f p := (Finset.sum_image (f := fun E => f a * ∏ p ∈ E, f p) hinj).symm
        _ ≤ ∑ E ∈ S.powersetCard j, f a * ∏ p ∈ E, f p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun E hE _ =>
              mul_nonneg (hf a ha) (Finset.prod_nonneg fun p hp => hf p ((Finset.mem_powersetCard.mp hE).1 hp))
    calc ((j + 1).factorial : ℝ) * ∑ D ∈ S.powersetCard (j + 1), ∏ p ∈ D, f p
        = (j.factorial : ℝ) * ∑ D ∈ S.powersetCard (j + 1), ((j + 1 : ℕ) : ℝ) * ∏ p ∈ D, f p := by
          rw [Nat.factorial_succ, Nat.cast_mul, ← Finset.mul_sum]; ring
      _ = (j.factorial : ℝ) * ∑ D ∈ S.powersetCard (j + 1), ∑ a ∈ D, f a * ∏ p ∈ D.erase a, f p := by
          congr 1; exact Finset.sum_congr rfl hstep
      _ ≤ (j.factorial : ℝ) * ∑ a ∈ S, f a * ∑ E ∈ S.powersetCard j, ∏ p ∈ E, f p :=
          mul_le_mul_of_nonneg_left hbij (Nat.cast_nonneg _)
      _ = (∑ a ∈ S, f a) * ((j.factorial : ℝ) * ∑ E ∈ S.powersetCard j, ∏ p ∈ E, f p) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (∑ a ∈ S, f a) * (∑ p ∈ S, f p) ^ j :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ p ∈ S, f p) ^ (j + 1) := by rw [pow_succ']

private lemma exists_crt_residue (D : Finset ℕ) (r : ℕ → ℕ)
    (hD : ∀ p ∈ D, p.Prime) :
    ∃ r₀ < ∏ p ∈ D, p, ∀ p ∈ D, r₀ % p = r p % p := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert p S hp ih =>
    have hpr : p.Prime := hD p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    obtain ⟨r₁, hr₁_lt, hr₁⟩ := ih hS
    set M := ∏ q ∈ S, q
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hS q hq).pos
    have hcop : Nat.Coprime p M :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpr (hS q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hc := Nat.chineseRemainder hcop (r p) r₁
    refine ⟨hc.1 % (p * M), ?_, ?_⟩
    · rw [Finset.prod_insert hp]
      exact Nat.mod_lt _ (Nat.mul_pos hpr.pos hM_pos)
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · have hd : q ∣ q * M := dvd_mul_right q M
        rw [Nat.mod_mod_of_dvd _ hd]
        exact hc.2.1
      · have hd : q ∣ p * M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) p
        rw [Nat.mod_mod_of_dvd _ hd]
        have h1 : hc.1 ≡ r₁ [MOD q] := hc.2.2.of_dvd (Finset.dvd_prod_of_mem _ hqS)
        exact h1.trans (hr₁ q hqS)

private lemma card_mod_eq_approx (K d r : ℕ) (hd : 1 ≤ d) :
    |(((range K).filter (fun t => t % d = r % d)).card : ℝ) - (K : ℝ) / (d : ℝ)| ≤ 1 := by
  set S := (range K).filter (fun t => t % d = r % d)
  have hle : S.card ≤ K / d + 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun t => t / d) (t := range (K / d + 1)) ?_ ?_) (by simp)
    · intro t ht
      have hlt : t < K := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)))
    · intro t₁ ht₁ t₂ ht₂ heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have h1 := Nat.div_add_mod t₁ d
      have h2 := Nat.div_add_mod t₂ d
      dsimp only at heq; rw [heq, hm1, ← hm2] at h1; omega
  have hge : K / d ≤ S.card := by
    let rm := r % d
    have hrm : rm < d := Nat.mod_lt r (by omega)
    refine le_trans (le_of_eq (Finset.card_range (K / d)).symm)
      (Finset.card_le_card_of_injOn (fun q => rm + q * d) (s := range (K / d)) (t := S) ?_ ?_)
    · intro q hq
      have hqlt : q < K / d := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hmul : (q + 1) * d ≤ K :=
        le_trans (Nat.mul_le_mul_right d hqlt) (Nat.div_mul_le_self K d)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        dsimp only; rw [Nat.add_mul, one_mul] at hmul; omega), ?_⟩)
      dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    · intro q₁ _ q₂ _ heq
      dsimp only at heq
      have : q₁ * d = q₂ * d := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hdiv_le : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_lt : (K : ℝ) / (d : ℝ) < ((K / d : ℕ) : ℝ) + 1 := by
    have hdr : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_lt_iff₀ hdr]
    have hnat : K < (K / d + 1) * d := by
      have := Nat.lt_mul_div_succ K (by omega : 0 < d)
      linarith
    have hr : (K : ℝ) < ((K / d + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith
  have hger : ((K / d : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hge
  have hler : (S.card : ℝ) ≤ ((K / d : ℕ) : ℝ) + 1 := by exact_mod_cast hle
  rw [abs_le]; constructor <;> linarith

private lemma bonferroni_avoid_primes (K m : ℕ) (S : Finset ℕ) (bad : ℕ → ℕ)
    (hm : m % 2 = 1) (hS : ∀ p ∈ S, p.Prime) :
    let H := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    (K : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) -
      (K : ℝ) * (∑ j ∈ Icc (m + 1) S.card, H ^ j / (j.factorial : ℝ)) -
      (∑ j ∈ range (m + 1), (S.card.choose j : ℝ)) ≤
      (((range K).filter fun t => ∀ p ∈ S, t % p ≠ bad p % p).card : ℝ) := by
  intro H
  have hpt : ∀ t ∈ range K,
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j *
        (((S.filter fun p => t % p = bad p % p).card.choose j : ℕ) : ℝ) ≤
      if ∀ p ∈ S, t % p ≠ bad p % p then 1 else 0 := by
    intro t _
    have hiff : (S.filter fun p => t % p = bad p % p).card = 0 ↔ ∀ p ∈ S, t % p ≠ bad p % p := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simpa only [hiff] using alt_sum_choose_odd (S.filter fun p => t % p = bad p % p).card m hm
  have hlhs_eq : ∑ t ∈ range K, ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j *
      (((S.filter fun p => t % p = bad p % p).card.choose j : ℕ) : ℝ) =
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j *
        ∑ D ∈ S.powersetCard j, (((range K).filter fun t => ∀ p ∈ D, t % p = bad p % p).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    have hch : ∀ t : ℕ, (((S.filter fun p => t % p = bad p % p).card.choose j : ℕ) : ℝ) =
        ∑ D ∈ S.powersetCard j, if ∀ p ∈ D, t % p = bad p % p then (1 : ℝ) else 0 := by
      intro t
      rw [Finset.sum_boole]
      congr 1
      have hcard : ((S.powersetCard j).filter fun D => ∀ p ∈ D, t % p = bad p % p) =
          (S.filter fun p => t % p = bad p % p).powersetCard j := by
        ext D; simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hDS, hDc⟩, hD⟩; exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hDS hp, hD p hp⟩, hDc⟩
        · rintro ⟨hDS, hDc⟩
          exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hDS hp)).1, hDc⟩,
            fun p hp => (Finset.mem_filter.mp (hDS hp)).2⟩
      rw [hcard, Finset.card_powersetCard]
    simp_rw [hch]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_boole]
  have hcrt_err : ∀ j ∈ range (m + 1),
      |((-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (((range K).filter fun t => ∀ p ∈ D, t % p = bad p % p).card : ℝ)) -
       ((-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ))| ≤
      (S.card.choose j : ℝ) := by
    intro j _
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
    calc |∑ D ∈ S.powersetCard j, _|
        ≤ ∑ D ∈ S.powersetCard j,
            |(((range K).filter fun t => ∀ p ∈ D, t % p = bad p % p).card : ℝ) -
              (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _D ∈ S.powersetCard j, (1 : ℝ) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hDS : ∀ p ∈ D, p.Prime := fun p hp => hS p ((Finset.mem_powersetCard.mp hD).1 hp)
          set d := ∏ p ∈ D, p
          have hd_pos : 1 ≤ d := Finset.prod_pos fun p hp => (hDS p hp).pos
          obtain ⟨r₀, _, hr₀⟩ := exists_crt_residue D bad hDS
          have hfilt_eq : (range K).filter (fun t => ∀ p ∈ D, t % p = bad p % p) =
              (range K).filter (fun t => t % d = r₀ % d) := by
            ext t; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
            constructor
            · intro h
              have hmod : t ≡ r₀ [MOD d] := by
                have hdvd : d ∣ (if r₀ ≤ t then t - r₀ else r₀ - t) := by
                  refine prod_dvd_of_nat_coprime ?_ ?_
                  · intro p hp q hq hne
                    exact (Nat.coprime_primes (hDS p hp) (hDS q hq)).mpr hne
                  · intro p hp
                    have hpe : t % p = r₀ % p := (h p hp).trans (hr₀ p hp).symm
                    split_ifs with hle
                    · exact (Nat.modEq_iff_dvd' hle).mp hpe.symm
                    · exact (Nat.modEq_iff_dvd' (by omega)).mp hpe
                split_ifs at hdvd with hle
                · exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
                · exact (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
              exact hmod
            · intro h p hp
              have h1 : t ≡ r₀ [MOD p] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hp) h
              exact h1.trans (hr₀ p hp)
          have hprod_eq : (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ) = (K : ℝ) / (d : ℝ) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]
          rw [hfilt_eq, hprod_eq]
          exact card_mod_eq_approx K d r₀ hd_pos
      _ = (S.card.choose j : ℝ) := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  have hmain_lb : (K : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) -
      (K : ℝ) * (∑ j ∈ Icc (m + 1) S.card, H ^ j / (j.factorial : ℝ)) ≤
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ) := by
    have hprod_split : ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) =
        ∑ j ∈ range (S.card + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) := by
      rw [prod_one_sub_eq_sum_powerset]
      have hcard : S.powerset = (range (S.card + 1)).biUnion (fun j => S.powersetCard j) := by
        ext D; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · intro hDS; exact ⟨D.card, Nat.lt_succ_of_le (Finset.card_le_card hDS), hDS, rfl⟩
        · rintro ⟨_, _, hDS, _⟩; exact hDS
      rw [hcard, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_powersetCard.mp hD).2]
      · intro i _ j _ hij; change Disjoint (S.powersetCard i) (S.powersetCard j); rw [Finset.disjoint_left]; intro D h1 h2
        exact hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    have hrhs_eq : ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ) =
        (K : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hrhs_eq]
    have hdiff : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) -
        (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ)) ≤
        ∑ j ∈ Icc (m + 1) S.card, H ^ j / (j.factorial : ℝ) := by
      rw [hprod_split]
      by_cases hle : m + 1 ≤ S.card + 1
      · have hspl : range (S.card + 1) = range (m + 1) ∪ Ico (m + 1) (S.card + 1) := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hspl, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega),
            add_sub_cancel_left]
        have hIeq : Ico (m + 1) (S.card + 1) = Icc (m + 1) S.card := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIeq]
        refine Finset.sum_le_sum fun j _ => ?_
        have hpos : (0 : ℝ) ≤ ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun p _ => by positivity
        have h1 : (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) ≤
            ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) := by
          have : (-1 : ℝ) ^ j ≤ 1 := by
            rcases Nat.even_or_odd j with he | ho
            · rw [he.neg_one_pow]
            · rw [ho.neg_one_pow]; norm_num
          nlinarith
        have h2 := card_powersetCard_sum_prod_le S (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity) j
        have h3 : ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) ≤ H ^ j / (j.factorial : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          simpa only [mul_comm] using h2
        exact le_trans h1 h3
      · have hspl : range (m + 1) = range (S.card + 1) ∪ Ico (S.card + 1) (m + 1) := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hzero : ∑ j ∈ Ico (S.card + 1) (m + 1),
            (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, ∏ p ∈ D, (1 : ℝ) / (p : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hgt : S.card < j := by have := (Finset.mem_Ico.mp hj).1; omega
            rw [Finset.powersetCard_eq_empty.mpr hgt, Finset.sum_empty, mul_zero]
        rw [hspl, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega),
            hzero, add_zero, sub_self]
        exact Finset.sum_nonneg fun j _ => by positivity
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith [mul_le_mul_of_nonneg_left hdiff hKnn]
  have hsum_pt : ∑ t ∈ range K, ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j *
      (((S.filter fun p => t % p = bad p % p).card.choose j : ℕ) : ℝ) ≤
      (((range K).filter fun t => ∀ p ∈ S, t % p ≠ bad p % p).card : ℝ) := by
    calc _ ≤ ∑ t ∈ range K, (if ∀ p ∈ S, t % p ≠ bad p % p then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_boole]
  have herr_sum : (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (K : ℝ) * ∏ p ∈ D, (1 : ℝ) / (p : ℝ)) -
      (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ∑ D ∈ S.powersetCard j, (((range K).filter fun t => ∀ p ∈ D, t % p = bad p % p).card : ℝ)) ≤
      ∑ j ∈ range (m + 1), (S.card.choose j : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := (abs_le.mp (hcrt_err j hj)).1
    linarith
  linarith [hsum_pt, hlhs_eq, hmain_lb, herr_sum]

private lemma bonferroni_tail_le (H : ℝ) (hH : 0 ≤ H) (m N : ℕ)
    (hm : 3 * H ≤ ((m + 1 : ℕ) : ℝ) / 2) :
    ∑ j ∈ Icc (m + 1) N, H ^ j / (j.factorial : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  have hterm : ∀ j : ℕ, m + 1 ≤ j → H ^ j / (j.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj
    have h1 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
      Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h2 : Real.exp (j : ℝ) ≤ (3 : ℝ) ^ j := by
      calc Real.exp (j : ℝ) = (Real.exp 1) ^ j := by rw [← Real.exp_nat_mul]; simp
        _ ≤ (3 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_pos 1).le he3 j
    have hfac : (j : ℝ) ^ j ≤ (3 : ℝ) ^ j * (j.factorial : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ))).mp (le_trans h1 h2)
      linarith
    have hHj : 3 * H ≤ (j : ℝ) / 2 := by
      have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hpow : (3 * H) ^ j ≤ ((j : ℝ) / 2) ^ j := pow_le_pow_left₀ (by positivity) hHj j
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
    calc H ^ j = (3 * H) ^ j / (3 : ℝ) ^ j := by rw [mul_pow]; field_simp
      _ ≤ ((j : ℝ) / 2) ^ j / (3 : ℝ) ^ j := div_le_div_of_nonneg_right hpow (by positivity)
      _ = (1 / 2 : ℝ) ^ j * ((j : ℝ) ^ j / (3 : ℝ) ^ j) := by rw [div_pow, one_div, inv_pow]; ring
      _ ≤ (1 / 2 : ℝ) ^ j * (j.factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]; linarith
  calc ∑ j ∈ Icc (m + 1) N, H ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ Icc (m + 1) N, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j hj => hterm j (Finset.mem_Icc.mp hj).1
    _ ≤ ∑ j ∈ Ico (m + 1) (max (m + 1) (N + 1)), (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
          have := Finset.mem_Icc.mp hj; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩)
          fun _ _ _ => by positivity
    _ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
        set k := max (m + 1) (N + 1) - (m + 1)
        have hshift : ∑ j ∈ Ico (m + 1) (max (m + 1) (N + 1)), (1 / 2 : ℝ) ^ j =
            (1 / 2 : ℝ) ^ (m + 1) * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [pow_add]
        rw [hshift]
        have hgeo : ∑ i ∈ range k, (1 / 2 : ℝ) ^ i ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          have : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
          linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)]

/-! ### Part 3: Modular inverse and coprime box counting (reused elementary lemmas) -/

private lemma card_dvd_Ico_le (A L m : ℕ) (hm : 1 ≤ m) :
    ((Ico A (A + L)).filter (fun x => m ∣ x)).card ≤ L / m + 1 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun x => (x - A) / m) (t := range (L / m + 1)) ?_ ?_) (by simp)
  · intro x hx
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have := Finset.mem_Ico.mp h
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show x - A ≤ L by omega))))
  · intro x hx y hy heq
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    obtain ⟨kx, rfl⟩ := hx'.2
    obtain ⟨ky, rfl⟩ := hy'.2
    have h1 := (Finset.mem_Ico.mp hx'.1).1
    have h2 := (Finset.mem_Ico.mp hy'.1).1
    dsimp only at heq
    have hlt1 : m * kx - A < m * ky - A + m := by
      have := Nat.div_add_mod (m * kx - A) m
      have := Nat.div_add_mod (m * ky - A) m
      have := Nat.mod_lt (m * kx - A) (by omega : 0 < m)
      have := Nat.mod_lt (m * ky - A) (by omega : 0 < m)
      have : m * ((m * kx - A) / m) = m * ((m * ky - A) / m) := congrArg (m * ·) heq
      omega
    have hlt2 : m * ky - A < m * kx - A + m := by
      have := Nat.div_add_mod (m * kx - A) m
      have := Nat.div_add_mod (m * ky - A) m
      have := Nat.mod_lt (m * kx - A) (by omega : 0 < m)
      have := Nat.mod_lt (m * ky - A) (by omega : 0 < m)
      have : m * ((m * kx - A) / m) = m * ((m * ky - A) / m) := congrArg (m * ·) heq
      omega
    have : kx = ky := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : m * kx + m ≤ m * ky := by
          have := Nat.mul_le_mul_left m (show kx + 1 ≤ ky by omega)
          rwa [Nat.mul_add, mul_one] at this
        omega
      · have : m * ky + m ≤ m * kx := by
          have := Nat.mul_le_mul_left m (show ky + 1 ≤ kx by omega)
          rwa [Nat.mul_add, mul_one] at this
        omega
    rw [this]

private lemma card_dvd_ap_coprime (c₀ a K m : ℕ) (hcop : Nat.Coprime m a) :
    ((range K).filter (fun t => m ∣ c₀ + t * a)).card ≤ K / m + 1 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun t => t / m) (t := range (K / m + 1)) ?_ ?_) (by simp)
  · intro t ht
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)))
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    have hmod : t₁ % m = t₂ % m := by
      by_cases hle : t₁ ≤ t₂
      · have he : (c₀ + t₁ * a) + (t₂ - t₁) * a = c₀ + t₂ * a := by
          rw [Nat.sub_mul]; have := Nat.mul_le_mul_right a hle; omega
        exact (Nat.modEq_iff_dvd' hle).mpr (hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_right h1).mp (he.symm ▸ h2)))
      · have hle' : t₂ ≤ t₁ := by omega
        have he : (c₀ + t₂ * a) + (t₁ - t₂) * a = c₀ + t₁ * a := by
          rw [Nat.sub_mul]; have := Nat.mul_le_mul_right a hle'; omega
        exact ((Nat.modEq_iff_dvd' hle').mpr (hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_right h2).mp (he.symm ▸ h1)))).symm
    have hd1 := Nat.div_add_mod t₁ m
    have hd2 := Nat.div_add_mod t₂ m
    dsimp only at heq; rw [heq, hmod] at hd1; omega

private lemma sum_inv_sq_odd_le (M : ℕ) :
    ∑ k ∈ (Icc 5 M).filter (fun n => n % 2 = 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 6 := by
  have htel : ∀ r : ℕ, 2 ≤ r →
      ∑ j ∈ Icc 2 r, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 : ℝ) / 6 - 1 / (2 * ((2 * r + 1 : ℕ) : ℝ)) := by
    intro r hr; induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ s hs ih =>
      have hIcc : Icc 2 (s + 1) = insert (s + 1) (Icc 2 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / (((2 * (s + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (2 * ((2 * s + 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * (s + 1) + 1 : ℕ) : ℝ)) := by
        have hdiff : 1 / (2 * ((2 * s + 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * (s + 1) + 1 : ℕ) : ℝ)) =
            1 / (((2 * s + 1 : ℕ) : ℝ) * ((2 * (s + 1) + 1 : ℕ) : ℝ)) := by
          field_simp; push_cast; ring
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith
  have hsub : (Icc 5 M).filter (fun n => n % 2 = 1) ⊆
      (Icc 2 (M / 2)).image (fun j : ℕ => 2 * j + 1) := fun n hn => by
    have := Finset.mem_filter.mp hn; have := Finset.mem_Icc.mp this.1
    exact Finset.mem_image.mpr ⟨n / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  calc ∑ k ∈ (Icc 5 M).filter (fun n => n % 2 = 1), (1 : ℝ) / ((k : ℝ) ^ 2)
      ≤ ∑ k ∈ (Icc 2 (M / 2)).image (fun j : ℕ => 2 * j + 1), (1 : ℝ) / ((k : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ j ∈ Icc 2 (M / 2), (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
    _ ≤ 1 / 6 := by
        by_cases hM : 2 ≤ M / 2
        · linarith [htel (M / 2) hM, show (0 : ℝ) ≤ 1 / (2 * ((2 * (M / 2) + 1 : ℕ) : ℝ)) by positivity]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num

private lemma sum_primes_inv_sq_le (M : ℕ) :
    ∑ p ∈ (Icc 1 M).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 19 / 36 := by
  have hsub : (Icc 1 M).filter Nat.Prime ⊆
      {2, 3} ∪ (Icc 5 M).filter (fun n => n % 2 = 1) := fun p hp => by
    have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    have hIb := Finset.mem_Icc.mp hI; have := hpr.two_le
    by_cases hp2 : p = 2
    · exact Finset.mem_union_left _ (by simp [hp2])
    · by_cases hp3 : p = 3
      · exact Finset.mem_union_left _ (by simp [hp3])
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := hpr.eq_two_or_odd; have hge4 : 4 ≤ p := by omega
                                  have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
                                  omega, hIb.2⟩, Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)⟩)
  have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Icc 5 M).filter (fun n => n % 2 = 1)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1; omega
  calc _ ≤ ∑ p ∈ ({2, 3} ∪ (Icc 5 M).filter (fun n => n % 2 = 1)), (1 : ℝ) / ((p : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2)) +
        ∑ p ∈ (Icc 5 M).filter (fun n => n % 2 = 1), (1 : ℝ) / ((p : ℝ) ^ 2) :=
        Finset.sum_union hdisj
    _ ≤ (1 / 4 + 1 / 9) + 1 / 6 := by
        have h23 : ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2) = 1 / 4 + 1 / 9 := by
          norm_num [Finset.sum_pair]
        linarith [h23, sum_inv_sq_odd_le M]
    _ = 19 / 36 := by norm_num

private lemma card_coprime_box_simple (A₁ L₁ Y₁ H₁ : ℕ)
    (hA₁ : 1 ≤ A₁) (hL₁ : 1000000 ≤ L₁) (hH₁ : 10000 ≤ H₁)
    (hHL : H₁ ≤ A₁ + L₁) (hlogH : 100 * (Nat.log 2 (A₁ + L₁) + 2) ≤ H₁)
    (hlogL : 100 * (Nat.log 2 (A₁ + L₁) + 2) ≤ L₁) :
    let B₁ := Ico A₁ (A₁ + L₁) ×ˢ Ico Y₁ (Y₁ + H₁)
    2 * (L₁ * H₁) ≤ 5 * (B₁.filter fun p => Nat.Coprime p.1 p.2).card := by
  classical
  intro B₁
  -- Split primes dividing gcd(p.1, p.2) into p ≤ 10000 and p > 10000?
  -- Even simpler: use 19/36 < 0.528! For p ≤ H₁ / 20, use card_dvd_Ico_le; wait:
  -- For p > H₁ / 20, we still have p ≤ A₁ + L₁, so count bad pairs (a, b) with p ∣ a and p ∣ b:
  -- there are ≤ (L₁ / p + 1) * (H₁ / p + 1) ≤ ...
  -- Use cutoff M := min H₁ 10000? No, for p ∈ (100, A₁ + L₁):
  --   ∑_{p > 100, p prime} 1/p^2 ≤ 1/100 (telescoping), AND for p > H₁, at most 1 multiple of p in Ico Y₁ (Y₁+H₁),
  --   and for each b ∈ Ico Y₁ (Y₁+H₁), wait: each p > H₁ divides at most 1 y, and ∑_{b} #{p > H₁ : p ∣ b}?
  --   Wait: for a fixed a ∈ Ico A₁ (A₁+L₁), #{p > H₁ : p ∣ a} ≤ Nat.log 2 (A₁+L₁) (since 2^r ≤ H₁^r ≤ a < A₁+L₁)!
  --   For EACH such p > H₁, #{y ∈ Ico Y₁ (Y₁+H₁) : p ∣ y} ≤ 1!
  --   So total pairs with some p > H₁ dividing gcd(a, b) is ≤ L₁ * Nat.log 2 (A₁+L₁) ≤ L₁ * H₁ / 100!!
  let P_lo := (Icc 1 H₁).filter Nat.Prime
  let bad_lo := P_lo.biUnion fun p =>
    (Ico A₁ (A₁ + L₁)).filter (fun a => p ∣ a) ×ˢ (Ico Y₁ (Y₁ + H₁)).filter (fun y => p ∣ y)
  let bad_hi := (Ico A₁ (A₁ + L₁)).biUnion fun a =>
    (a.primeFactors.filter fun p => H₁ < p).biUnion fun p =>
      ({a} : Finset ℕ) ×ˢ (Ico Y₁ (Y₁ + H₁)).filter (fun y => p ∣ y)
  have hdiff : B₁ \ B₁.filter (fun p => Nat.Coprime p.1 p.2) ⊆ bad_lo ∪ bad_hi := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hq
    obtain ⟨hqB, hncop⟩ := hq
    have hnot : ¬ Nat.Coprime q.1 q.2 := hncop hqB
    obtain ⟨p, hpr, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hqB
    have ha_pos : 0 < q.1 := by have := (Finset.mem_Ico.mp ha).1; omega
    by_cases hpH : p ≤ H₁
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpH⟩, hpr⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hpa⟩, Finset.mem_filter.mpr ⟨hb, hpb⟩⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q.1, ha,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha_pos.ne'⟩, by omega⟩,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hb, hpb⟩⟩⟩⟩)
  have hbad_hi_le : 100 * bad_hi.card ≤ L₁ * H₁ := by
    have h1 : bad_hi.card ≤ ∑ a ∈ Ico A₁ (A₁ + L₁),
        ∑ p ∈ a.primeFactors.filter (fun p => H₁ < p),
          (({a} : Finset ℕ) ×ˢ (Ico Y₁ (Y₁ + H₁)).filter (fun y => p ∣ y)).card := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ => Finset.card_biUnion_le)
    have h2 : ∀ a ∈ Ico A₁ (A₁ + L₁),
        ∑ p ∈ a.primeFactors.filter (fun p => H₁ < p),
          (({a} : Finset ℕ) ×ˢ (Ico Y₁ (Y₁ + H₁)).filter (fun y => p ∣ y)).card ≤
        Nat.log 2 (A₁ + L₁) := by
      intro a ha
      have ha_lt : a < A₁ + L₁ := (Finset.mem_Ico.mp ha).2
      have ha_pos : 1 ≤ a := by have := (Finset.mem_Ico.mp ha).1; omega
      have heach : ∀ p ∈ a.primeFactors.filter (fun p => H₁ < p),
          (({a} : Finset ℕ) ×ˢ (Ico Y₁ (Y₁ + H₁)).filter (fun y => p ∣ y)).card ≤ 1 := by
        intro p hp
        have hpH : H₁ < p := (Finset.mem_filter.mp hp).2
        rw [Finset.card_product, Finset.card_singleton, one_mul]
        have := card_dvd_Ico_le Y₁ H₁ p (by omega)
        rw [Nat.div_eq_of_lt hpH] at this; exact this
      have hpf_le : (a.primeFactors.filter (fun p => H₁ < p)).card ≤ Nat.log 2 a := by
        set S := a.primeFactors.filter (fun p => H₁ < p)
        have hpow : 2 ^ S.card ≤ ∏ p ∈ S, p := by
          calc 2 ^ S.card = ∏ _p ∈ S, 2 := by simp
            _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp =>
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        have hdvd : (∏ p ∈ S, p) ∣ a :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd a)
        exact Nat.le_log_of_pow_le (by omega) (le_trans hpow (Nat.le_of_dvd (by omega) hdvd))
      calc _ ≤ ∑ _p ∈ a.primeFactors.filter (fun p => H₁ < p), 1 := Finset.sum_le_sum heach
        _ = (a.primeFactors.filter (fun p => H₁ < p)).card := by simp
        _ ≤ Nat.log 2 (A₁ + L₁) := le_trans hpf_le (Nat.log_mono_right ha_lt.le)
    have hcard_le : bad_hi.card ≤ L₁ * Nat.log 2 (A₁ + L₁) := by
      calc bad_hi.card ≤ ∑ _a ∈ Ico A₁ (A₁ + L₁), Nat.log 2 (A₁ + L₁) := le_trans h1 (Finset.sum_le_sum h2)
        _ = L₁ * Nat.log 2 (A₁ + L₁) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]; simp
    nlinarith
  have hbad_lo_le : (bad_lo.card : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) * (19 / 36 + 1 / 25) := by
    have h1 : bad_lo.card ≤ ∑ p ∈ P_lo, (L₁ / p + 1) * (H₁ / p + 1) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p hp => ?_)
      rw [Finset.card_product]
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
      exact Nat.mul_le_mul (card_dvd_Ico_le A₁ L₁ p hp1) (card_dvd_Ico_le Y₁ H₁ p hp1)
    have hsplit : ((bad_lo.card : ℕ) : ℝ) ≤
        (L₁ : ℝ) * (H₁ : ℝ) * (∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) ^ 2)) +
        ∑ p ∈ P_lo, ((L₁ : ℝ) / p + (H₁ : ℝ) / p + 1) := by
      have h1r : (bad_lo.card : ℝ) ≤ ∑ p ∈ P_lo, ((L₁ : ℝ) / p + 1) * ((H₁ : ℝ) / p + 1) := by
        refine le_trans (by exact_mod_cast h1 : (bad_lo.card : ℝ) ≤ ((∑ p ∈ P_lo, (L₁ / p + 1) * (H₁ / p + 1) : ℕ) : ℝ)) ?_
        rw [Nat.cast_sum]; refine Finset.sum_le_sum fun p _ => ?_; push_cast
        exact mul_le_mul (by linarith [Nat.cast_div_le (m := L₁) (n := p) (α := ℝ)])
          (by linarith [Nat.cast_div_le (m := H₁) (n := p) (α := ℝ)]) (by positivity) (by positivity)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact le_trans h1r (le_of_eq (Finset.sum_congr rfl fun p _ => by ring))
    -- Wait: bound ∑_{p ∈ P_lo} (L₁ / p + H₁ / p + 1) using P_lo.card ≤ H₁ / 2 + 1!
    -- Even better: for p ∈ P_lo, H₁ / p ≤ H₁, wait ∑_{p ≤ H₁} 1/p ≤ 4 * (log₂(log₂ H₁ + 1) + 1) ≤ H₁ / 100!
    -- And for the `1` term, we split P_lo at √H₁? Oh! For p > 100, ∑_{p ∈ P_lo, p > 100} 1 ≤ ...
    -- Even cleaner: split `P_lo` at `min H₁ (L₁ / 1000)`?
    -- Wait: `bad_lo` has `P_lo.card ≤ H₁`, and `H₁ ≤ L₁`, so `∑_{p ≤ H₁} 1 = P_lo.card ≤ H₁ ≤ L₁`!
    -- That gives `L₁ * H₁` — wait, `H₁ / p` can be `≤ H₁ / 2`!
    -- Better: split `Icc 1 H₁` at `√H₁`!
    -- For `p ≤ √H₁`: `card ≤ √H₁`, so `∑_{p ≤ √H₁} 1 ≤ √H₁ ≤ H₁ / 100` (since `H₁ ≥ 10000`!).
    -- For `p > √H₁`: `card_dvd_Ico_le` gives `H₁ / p + 1`, so `∑_{p > √H₁} (L₁ / p + 1) * (H₁ / p + 1)` —
    -- Wait: if `p > √H₁`, `(1) * (1)` summed over `p ≤ H₁` is `π(H₁) ≤ H₁` (NOT `o(L₁ H₁)`? WAIT: `H₁ ≤ L₁ * H₁ / 1000000` because `L₁ ≥ 1000000`!!)!
    -- OMG!! `P_lo.card ≤ H₁ ≤ L₁ * H₁ / 1000000`!!
    have hPcard : P_lo.card ≤ H₁ := by
      calc P_lo.card ≤ (Icc 1 H₁).card := Finset.card_filter_le _ _
        _ = H₁ := by simp
    have hsum1 : ∑ _p ∈ P_lo, (1 : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) / 1000000 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : (P_lo.card : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hPcard
      have h2 : (1000000 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
      nlinarith
    have hsum_inv : ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤ ((Nat.log 2 H₁ + 1 : ℕ) : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        (sum_inv_Icc_le_log2 H₁)
    have hlog_mono : Nat.log 2 H₁ ≤ Nat.log 2 (A₁ + L₁) := Nat.log_mono_right hHL
    have hlogH1 : ((Nat.log 2 H₁ + 1 : ℕ) : ℝ) ≤ (H₁ : ℝ) / 100 := by
      have : (100 : ℝ) * ((Nat.log 2 H₁ + 1 : ℕ) : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast (show 100 * (Nat.log 2 H₁ + 1) ≤ H₁ by omega)
      linarith
    have hlogL1 : ((Nat.log 2 H₁ + 1 : ℕ) : ℝ) ≤ (L₁ : ℝ) / 100 := by
      have : (100 : ℝ) * ((Nat.log 2 H₁ + 1 : ℕ) : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast (show 100 * (Nat.log 2 H₁ + 1) ≤ L₁ by omega)
      linarith
    have hsum_inv_L : ∑ p ∈ P_lo, (L₁ : ℝ) / (p : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) / 100 := by
      rw [show ∑ p ∈ P_lo, (L₁ : ℝ) / (p : ℝ) = (L₁ : ℝ) * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring]
      nlinarith [show (0 : ℝ) ≤ (L₁ : ℝ) by positivity]
    have hsum_inv_H : ∑ p ∈ P_lo, (H₁ : ℝ) / (p : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) / 100 := by
      rw [show ∑ p ∈ P_lo, (H₁ : ℝ) / (p : ℝ) = (H₁ : ℝ) * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring]
      nlinarith [show (0 : ℝ) ≤ (H₁ : ℝ) by positivity]
    have hsq := sum_primes_inv_sq_le H₁
    have hLH_nn : (0 : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) := by positivity
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsplit
    linarith [mul_le_mul_of_nonneg_left hsq hLH_nn]
  have hB1c : B₁.card = L₁ * H₁ := by simp [B₁, Finset.card_product, Nat.card_Ico]
  have htot_diff : (B₁.card : ℝ) - ((B₁.filter fun p => Nat.Coprime p.1 p.2).card : ℝ) ≤
      (bad_lo.card : ℝ) + (bad_hi.card : ℝ) := by
    have h1 := Finset.card_le_card hdiff
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h1
    have h2 : B₁.card - (B₁.filter fun p => Nat.Coprime p.1 p.2).card ≤ bad_lo.card + bad_hi.card :=
      le_trans h1 (Finset.card_union_le _ _)
    have hle_c : (B₁.filter fun p => Nat.Coprime p.1 p.2).card ≤ B₁.card := Finset.card_filter_le _ _
    have h3 : ((B₁.card - (B₁.filter fun p => Nat.Coprime p.1 p.2).card : ℕ) : ℝ) ≤
        ((bad_lo.card + bad_hi.card : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub hle_c, Nat.cast_add] at h3
    exact h3
  have hbad_hi_r : (bad_hi.card : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) / 100 := by
    have : (100 : ℝ) * (bad_hi.card : ℝ) ≤ (L₁ : ℝ) * (H₁ : ℝ) := by exact_mod_cast hbad_hi_le
    linarith
  rw [hB1c] at htot_diff
  have hres : (2 : ℝ) * ((L₁ : ℝ) * (H₁ : ℝ)) ≤
      (5 : ℝ) * ((B₁.filter fun p => Nat.Coprime p.1 p.2).card : ℝ) := by
    push_cast at htot_diff
    linarith
  exact_mod_cast hres

private lemma exists_mod_sol_in_Ico {a b n c_lo : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime a b) :
    ∃ c₀ : ℕ, c_lo ≤ c₀ ∧ c₀ < c_lo + a ∧ (a + b) * c₀ ≡ n [MOD a] := by
  have hcop' : Nat.Coprime (a + b) a := by rw [Nat.coprime_self_add_left]; exact hcop.symm
  have : NeZero a := ⟨by omega⟩
  have hunit : IsUnit ((a + b : ℕ) : ZMod a) := (ZMod.isUnit_iff_coprime (a + b) a).mpr hcop'
  let u := hunit.unit
  let z : ZMod a := (n : ZMod a) * (↑(u⁻¹) : ZMod a)
  let r : ℕ := z.val
  have hr_lt : r < a := ZMod.val_lt z
  have hr_mod : (a + b) * r ≡ n [MOD a] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hmul : ((a + b : ℕ) : ZMod a) * (↑(u⁻¹) : ZMod a) = 1 := by
      rw [← hunit.unit_spec]; exact_mod_cast u.mul_inv
    calc ((a + b : ℕ) : ZMod a) * ((n : ZMod a) * (↑(u⁻¹) : ZMod a))
        = (n : ZMod a) * (((a + b : ℕ) : ZMod a) * (↑(u⁻¹) : ZMod a)) := by ring
      _ = (n : ZMod a) := by rw [hmul, mul_one]
  let rem := c_lo % a
  let shift := if rem ≤ r then r - rem else a + r - rem
  let c₀ := c_lo + shift
  have hshift_lt : shift < a := by
    dsimp [shift]; have := Nat.mod_lt c_lo (by omega : 0 < a); split_ifs <;> omega
  have hc0_mod : c₀ ≡ r [MOD a] := by
    dsimp [c₀, shift, rem]
    have hdiv := Nat.div_add_mod c_lo a
    have hrem := Nat.mod_lt c_lo (by omega : 0 < a)
    split_ifs with hle
    · rw [show c_lo + (r - c_lo % a) = a * (c_lo / a) + r by omega]
      exact Nat.ModEq.symm (by rw [Nat.ModEq, Nat.mul_add_mod])
    · rw [show c_lo + (a + r - c_lo % a) = a * (c_lo / a + 1) + r by rw [Nat.mul_add, mul_one]; omega]
      exact Nat.ModEq.symm (by rw [Nat.ModEq, Nat.mul_add_mod])
  exact ⟨c₀, by dsimp [c₀]; omega, by dsimp [c₀]; omega, (Nat.ModEq.mul_left (a + b) hc0_mod).trans hr_mod⟩

private lemma exists_bad_residue_mod_prime (p a b_val c₀ d₀ : ℕ) (hpr : p.Prime)
    (hcop : Nat.Coprime a b_val) :
    ∃ r : ℕ, ∀ t : ℕ, t % p ≠ r % p →
      ¬ (p ∣ c₀ + t * a ∧ p ∣ d₀ - t * (a + b_val)) ∨ d₀ < t * (a + b_val) := by
  have : NeZero p := ⟨hpr.ne_zero⟩
  by_cases hpa : p ∣ a
  · have hnpab : ¬ p ∣ (a + b_val) := by
      intro hd
      have hpb : p ∣ b_val := (Nat.dvd_add_right hpa).mp hd
      exact hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
    have hunit : IsUnit ((a + b_val : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hpr.coprime_iff_not_dvd.mpr hnpab).symm
    let r : ℕ := ((d₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)).val
    refine ⟨r, fun t ht => ?_⟩
    by_cases hle : t * (a + b_val) ≤ d₀
    · left; rintro ⟨_, hpd⟩
      apply ht
      have hmod : (t * (a + b_val) : ℕ) ≡ d₀ [MOD p] := (Nat.modEq_iff_dvd' hle).mpr hpd
      have hz : ((t * (a + b_val) : ℕ) : ZMod p) = (d₀ : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      push_cast at hz
      have hmul : ((a + b_val : ℕ) : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) = 1 := by
        have hspec : (↑hunit.unit : ZMod p) = ((a + b_val : ℕ) : ZMod p) := hunit.unit_spec
        calc ((a + b_val : ℕ) : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)
            = (↑hunit.unit : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := congrArg (· * _) hspec.symm
          _ = 1 := by exact_mod_cast hunit.unit.mul_inv
      have ht_eq : (t : ZMod p) = (d₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := by
        have hz' : (t : ZMod p) * ((a + b_val : ℕ) : ZMod p) = (d₀ : ZMod p) := by
          push_cast; exact hz
        calc (t : ZMod p) = (t : ZMod p) * (((a + b_val : ℕ) : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)) := by rw [hmul, mul_one]
          _ = ((t : ZMod p) * ((a + b_val : ℕ) : ZMod p)) * (↑(hunit.unit⁻¹) : ZMod p) := by ring
          _ = (d₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := by rw [hz']
      change t ≡ r [MOD p]
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [r, ZMod.natCast_zmod_val] using ht_eq
    · exact Or.inr (by omega)
  · have hunit : IsUnit ((a : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hpr.coprime_iff_not_dvd.mpr hpa).symm
    let r : ℕ := (-(c₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)).val
    refine ⟨r, fun t ht => Or.inl ?_⟩
    rintro ⟨hpc, _⟩
    apply ht
    change t ≡ r [MOD p]
    rw [← ZMod.natCast_eq_natCast_iff]
    have hz : ((c₀ + t * a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpc
    push_cast at hz
    have hmul : ((a : ℕ) : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) = 1 := by
      have hspec : (↑hunit.unit : ZMod p) = ((a : ℕ) : ZMod p) := hunit.unit_spec
      calc ((a : ℕ) : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)
          = (↑hunit.unit : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := congrArg (· * _) hspec.symm
        _ = 1 := by exact_mod_cast hunit.unit.mul_inv
    have ht_eq : (t : ZMod p) = -(c₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := by
      have hta : (t : ZMod p) * (a : ZMod p) = -(c₀ : ZMod p) := eq_neg_of_add_eq_zero_right hz
      calc (t : ZMod p) = (t : ZMod p) * ((a : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p)) := by rw [hmul, mul_one]
        _ = ((t : ZMod p) * (a : ZMod p)) * (↑(hunit.unit⁻¹) : ZMod p) := by ring
        _ = -(c₀ : ZMod p) * (↑(hunit.unit⁻¹) : ZMod p) := by rw [hta]
    simpa only [r, ZMod.natCast_zmod_val] using ht_eq

/-! ### Part 4: Main bilinear covering lemma and `R10.H3` proof -/

private lemma exists_coprime_bilinear_solution
    (n b U A₁ L₁ Y₁ H₁ A₂ L₂ Y₂ H₂ K_ap Y_pr m : ℕ)
    (hit₁ hit₂ : Finset (ℕ × ℕ))
    (hsub₁ : hit₁ ⊆ Ico A₁ (A₁ + L₁) ×ˢ Ico Y₁ (Y₁ + H₁))
    (hsub₂ : hit₂ ⊆ Ico A₂ (A₂ + L₂) ×ˢ Ico Y₂ (Y₂ + H₂))
    (hn : 4 ≤ n) (hb_eq : b = Nat.log 2 n) (hb_ge : 2 ^ 200 ≤ b)
    (hA₁ : 1 ≤ A₁) (hL₁ : 1000000 ≤ L₁) (hL₁_b : 20 * b ≤ L₁) (hH₁ : 10000 ≤ H₁)
    (hHL : H₁ ≤ A₁ + L₁) (hlogH : 100 * (Nat.log 2 (A₁ + L₁) + 2) ≤ H₁)
    (hlogL : 100 * (Nat.log 2 (A₁ + L₁) + 2) ≤ L₁)
    (hY_pr : Y_pr = (b + 1) ^ 3)
    (hK_ap : K_ap = 2 ^ (80 * U))
    (hU_eq : U = (Nat.log 2 (32 * (b + 1)) + 1) ^ 2 + 1)
    (hm_odd : m % 2 = 1)
    (hm_lo : 3 * (4 * ((Nat.log 2 (Nat.log 2 Y_pr + 1) + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / 2)
    (hm_hi : m + 1 ≤ 3 * Nat.log 2 b + 2)
    (htail_small : (2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
      (1 : ℝ) / (2 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12))
    (hbig_small : (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ) + 1) <
      (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12))
    (herr2_small : ((m + 1 : ℕ) : ℝ) * (Y_pr : ℝ) ^ m <
      (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12))
    (hwin_lo : (A₁ + L₁ + Y₁ + H₁) * A₂ + (A₁ + L₁) * (Y₂ + H₂) ≤ n)
    (hwin_hi : n < (A₁ + Y₁) * (A₂ + L₂) + A₁ * Y₂)
    (hK_steps : K_ap * (A₁ + L₁ + Y₁ + H₁) ≤ H₂)
    (hL₁_le_A₂ : L₁ ≤ A₂)
    (hmiss₁ : 8 * (B₁_sup_miss : ℕ) < L₁ * H₁)
    (hmiss₂ : 16 * (B₂_sup_miss : ℕ) < L₁ * H₁)
    (hgood₁_miss : ∀ S : Finset (ℕ × ℕ), S ⊆ Ico A₁ (A₁ + L₁) ×ˢ Ico Y₁ (Y₁ + H₁) → (∀ p ∈ S, Nat.Coprime p.1 p.2) →
      (S \ hit₁).card ≤ B₁_sup_miss)
    (himg₂_miss : ∀ S : Finset (ℕ × ℕ), S ⊆ Ico A₂ (A₂ + L₂) ×ˢ Ico Y₂ (Y₂ + H₂) → (∀ q ∈ S, Nat.Coprime q.1 q.2) →
      (S \ hit₂).card ≤ B₂_sup_miss) :
    ∃ p₁ ∈ hit₁, ∃ p₂ ∈ hit₂, p₁.1 * p₂.1 + p₁.1 * p₂.2 + p₁.2 * p₂.1 = n := by
  classical
  let B₁ := Ico A₁ (A₁ + L₁) ×ˢ Ico Y₁ (Y₁ + H₁)
  let B₂ := Ico A₂ (A₂ + L₂) ×ˢ Ico Y₂ (Y₂ + H₂)
  have hB₁_card : B₁.card = L₁ * H₁ := by simp [B₁, Finset.card_product, Nat.card_Ico]
  have hB₂_card : B₂.card = L₂ * H₂ := by simp [B₂, Finset.card_product, Nat.card_Ico]
  let S_small := n.primeFactors.filter fun p => p ≤ Y_pr
  let S_big := n.primeFactors.filter fun p => Y_pr < p
  -- 1. Bound bad a ∈ Ico A₁ (A₁ + L₁) divisible by some p ∈ S_big (≤ L₁ / 10).
  let badA := S_big.biUnion fun p => (Ico A₁ (A₁ + L₁)).filter fun a => p ∣ a
  have hbadA_le : 10 * badA.card ≤ L₁ := by
    have h1 : badA.card ≤ ∑ p ∈ S_big, (L₁ / Y_pr + 1) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p hp => ?_)
      have ⟨hpn, hpY⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpn
      have hc := card_dvd_Ico_le A₁ L₁ p hpr.one_le
      have hdiv := Nat.div_le_div_left (a := L₁) hpY.le (by rw [hY_pr]; positivity : 0 < Y_pr)
      exact le_trans hc (Nat.add_le_add_right hdiv 1)
    have hSb_le : S_big.card ≤ b := by
      have hpow : 2 ^ S_big.card ≤ ∏ p ∈ S_big, p := by
        calc 2 ^ S_big.card = ∏ _p ∈ S_big, 2 := by simp
          _ ≤ ∏ p ∈ S_big, p := Finset.prod_le_prod' fun p hp =>
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have hdvd : (∏ p ∈ S_big, p) ∣ n :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
          (Nat.prod_primeFactors_dvd n)
      have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) (le_trans hpow (Nat.le_of_dvd (by omega) hdvd))
      rwa [← hb_eq] at hlog
    have hsum_le : badA.card ≤ b * (L₁ / Y_pr + 1) := by
      calc badA.card ≤ S_big.card * (L₁ / Y_pr + 1) := by simpa using h1
        _ ≤ b * (L₁ / Y_pr + 1) := Nat.mul_le_mul_right _ hSb_le
    have h10b : 20 * b ≤ Y_pr := by
      rw [hY_pr]
      have hb1 : 20 ≤ b + 1 := by
        have : 20 ≤ 2 ^ 200 := Nat.le_trans (by norm_num : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      calc 20 * b ≤ 20 * (b + 1) := by omega
        _ ≤ (b + 1) * (b + 1) := Nat.mul_le_mul_right _ hb1
        _ ≤ (b + 1) * (b + 1) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (b + 1) ^ 3 := by ring
    have hdiv_bound : 20 * b * (L₁ / Y_pr) ≤ L₁ := by
      calc 20 * b * (L₁ / Y_pr) ≤ Y_pr * (L₁ / Y_pr) := Nat.mul_le_mul_right _ h10b
        _ ≤ L₁ := Nat.mul_div_le L₁ Y_pr
    have hmul : 20 * badA.card ≤ 20 * (b * (L₁ / Y_pr + 1)) := Nat.mul_le_mul_left 20 hsum_le
    have hadd : 20 * (b * (L₁ / Y_pr + 1)) = 20 * b * (L₁ / Y_pr) + 20 * b := by ring
    omega
  let good₁ := B₁.filter fun p => Nat.Coprime p.1 p.2 ∧ p.1 ∉ badA
  have hgood₁_card : 3 * (L₁ * H₁) ≤ 10 * good₁.card := by
    have hcop := card_coprime_box_simple A₁ L₁ Y₁ H₁ hA₁ hL₁ hH₁ hHL hlogH hlogL
    have hsub : B₁.filter (fun p => Nat.Coprime p.1 p.2) ⊆
        good₁ ∪ (badA ×ˢ Ico Y₁ (Y₁ + H₁)) := fun p hp => by
      have ⟨hpB, hcp⟩ := Finset.mem_filter.mp hp
      by_cases h1 : p.1 ∈ badA
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp hpB).2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpB, hcp, h1⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hbc : (badA ×ˢ Ico Y₁ (Y₁ + H₁)).card = badA.card * H₁ := by
      simp [Finset.card_product, Nat.card_Ico]
    have hbb : 10 * (badA.card * H₁) ≤ L₁ * H₁ := by
      have := Nat.mul_le_mul_right H₁ hbadA_le; linarith
    have hcop' : 2 * (L₁ * H₁) ≤ 5 * (B₁.filter fun p => Nat.Coprime p.1 p.2).card := hcop
    rw [hbc] at hle
    omega
  -- 2. For every p₁ = (a, b_val) ∈ good₁, Bonferroni finds t < K_ap giving a COPRIME q ∈ B₂!
  have hsol : ∀ p ∈ good₁, ∃ q ∈ B₂,
      p.1 * q.1 + p.1 * q.2 + p.2 * q.1 = n ∧ Nat.Coprime q.1 q.2 := by
    intro ⟨a, b_val⟩ hp
    have ⟨hpB, hcop_ab, hnot_bad⟩ := Finset.mem_filter.mp hp
    have ⟨haI, hbI⟩ := Finset.mem_product.mp hpB
    have ⟨ha_ge, ha_lt⟩ := Finset.mem_Ico.mp haI
    have ⟨hb_ge', hb_lt⟩ := Finset.mem_Ico.mp hbI
    have ha_pos : 1 ≤ a := by omega
    have haYH : a * (Y₂ + H₂) ≤ n := by
      have h1 : a * (Y₂ + H₂) ≤ (A₁ + L₁) * (Y₂ + H₂) := Nat.mul_le_mul_right (Y₂ + H₂) ha_lt.le
      omega
    let num_lo := n - a * (Y₂ + H₂)
    let c_lo := num_lo / (a + b_val) + 1
    obtain ⟨c₀, hc0_ge, hc0_lt, hc0_mod⟩ := exists_mod_sol_in_Ico (n := n) (c_lo := c_lo) ha_pos hcop_ab
    have ht_valid : ∀ t < K_ap,
        A₂ ≤ c₀ + t * a ∧ c₀ + t * a < A₂ + L₂ ∧
        (a + b_val) * (c₀ + t * a) ≤ n ∧
        a ∣ (n - (a + b_val) * (c₀ + t * a)) ∧
        Y₂ ≤ (n - (a + b_val) * (c₀ + t * a)) / a ∧
        (n - (a + b_val) * (c₀ + t * a)) / a < Y₂ + H₂ := by
      intro t ht
      have hlo_A2 : A₂ ≤ c_lo := by
        have h1 : (a + b_val) * A₂ ≤ num_lo := by
          have h2a : (a + b_val) * A₂ ≤ (A₁ + L₁ + Y₁ + H₁) * A₂ :=
            Nat.mul_le_mul_right A₂ (by omega : a + b_val ≤ A₁ + L₁ + Y₁ + H₁)
          have h2b : a * (Y₂ + H₂) ≤ (A₁ + L₁) * (Y₂ + H₂) :=
            Nat.mul_le_mul_right (Y₂ + H₂) (by omega : a ≤ A₁ + L₁)
          omega
        have hdiv : A₂ ≤ num_lo / (a + b_val) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
        omega
      have hprod_le : (a + b_val) * (c₀ + t * a) + a * Y₂ ≤ n := by
        have hc_lt : c₀ + t * a < c_lo + K_ap * a := by
          have := Nat.mul_le_mul_right a (show t + 1 ≤ K_ap by omega); linarith
        have hmul_lo := Nat.mul_div_le num_lo (a + b_val)
        have hKa : K_ap * (a + b_val) ≤ H₂ :=
          le_trans (Nat.mul_le_mul_left K_ap (by omega : a + b_val ≤ A₁ + L₁ + Y₁ + H₁)) hK_steps
        have hstep1 : (a + b_val) * (c₀ + t * a) ≤ (a + b_val) * (num_lo / (a + b_val) + K_ap * a) :=
          Nat.mul_le_mul_left _ (by dsimp [c_lo] at hc_lt; omega)
        have hstep2 : (a + b_val) * (num_lo / (a + b_val) + K_ap * a) =
            (a + b_val) * (num_lo / (a + b_val)) + a * (K_ap * (a + b_val)) := by ring
        have hstep3 := Nat.mul_le_mul_left a hKa
        have hstep4 : num_lo + a * H₂ + a * Y₂ = n := by
          have hdist : a * (Y₂ + H₂) = a * Y₂ + a * H₂ := by ring
          dsimp [num_lo]; omega
        omega
      have hct_lt : c₀ + t * a < A₂ + L₂ := by
        by_contra hge
        have h1 : (A₁ + Y₁) * (A₂ + L₂) ≤ (a + b_val) * (c₀ + t * a) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : A₁ * Y₂ ≤ a * Y₂ := Nat.mul_le_mul_right Y₂ ha_ge
        omega
      have hdvd : a ∣ (n - (a + b_val) * (c₀ + t * a)) := by
        have hmod : (a + b_val) * (c₀ + t * a) ≡ n [MOD a] :=
          (Nat.ModEq.mul_left (a + b_val) (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])).trans hc0_mod
        exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
      have hd_ge : Y₂ ≤ (n - (a + b_val) * (c₀ + t * a)) / a :=
        (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [Nat.mul_comm]; omega : Y₂ * a ≤ _)
      have hd_lt : (n - (a + b_val) * (c₀ + t * a)) / a < Y₂ + H₂ := by
        apply (Nat.div_lt_iff_lt_mul ha_pos).mpr
        have hgt : num_lo < (a + b_val) * c_lo := Nat.lt_mul_div_succ num_lo (by omega : 0 < a + b_val)
        have hle := Nat.mul_le_mul_left (a + b_val) (show c_lo ≤ c₀ + t * a by omega)
        have hlt_num : num_lo < (a + b_val) * (c₀ + t * a) := lt_of_lt_of_le hgt hle
        dsimp [num_lo] at hlt_num
        rw [Nat.mul_comm (Y₂ + H₂) a]; omega
      exact ⟨by omega, hct_lt, by omega, hdvd, hd_ge, hd_lt⟩
    let d₀ := (n - (a + b_val) * c₀) / a
    have hK_pos : 0 < K_ap := by rw [hK_ap]; positivity
    have hd_step : ∀ t < K_ap, (n - (a + b_val) * (c₀ + t * a)) / a = d₀ - t * (a + b_val) := by
      intro t ht
      have ⟨_, _, hpl0, hdvd0, _, _⟩ := ht_valid 0 hK_pos
      have ⟨_, _, hplt, hdvdt, _, _⟩ := ht_valid t ht
      have h0 : a * d₀ = n - (a + b_val) * c₀ := by
        have hdv0 : a ∣ (n - (a + b_val) * c₀) := by simpa using hdvd0
        exact Nat.mul_div_cancel' hdv0
      have ht' : a * ((n - (a + b_val) * (c₀ + t * a)) / a) = n - (a + b_val) * (c₀ + t * a) :=
        Nat.mul_div_cancel' hdvdt
      have hrel : a * ((n - (a + b_val) * (c₀ + t * a)) / a) + a * (t * (a + b_val)) = a * d₀ := by
        rw [ht', h0]
        have : (a + b_val) * (c₀ + t * a) = (a + b_val) * c₀ + a * (t * (a + b_val)) := by ring
        omega
      have heq_mul : a * ((n - (a + b_val) * (c₀ + t * a)) / a + t * (a + b_val)) = a * d₀ := by
        rw [Nat.mul_add]; exact hrel
      have := Nat.eq_of_mul_eq_mul_left ha_pos heq_mul
      omega
    have hbad_fn : ∀ p : ℕ, ∃ r : ℕ, p.Prime → ∀ t < K_ap, t % p ≠ r % p →
        ¬ (p ∣ c₀ + t * a ∧ p ∣ (n - (a + b_val) * (c₀ + t * a)) / a) := by
      intro p
      by_cases hpr : p.Prime
      · obtain ⟨r, hr⟩ := exists_bad_residue_mod_prime p a b_val c₀ d₀ hpr hcop_ab
        refine ⟨r, fun _ t ht hne => ?_⟩
        rw [hd_step t ht]
        rcases hr t hne with hok | hgt
        · exact hok
        · have ⟨_, _, hpl0, hdvd0, _, _⟩ := ht_valid 0 hK_pos
          have ⟨_, _, hplt, hdvdt, _, _⟩ := ht_valid t ht
          have h0 : a * d₀ = n - (a + b_val) * c₀ := by
            simpa using Nat.mul_div_cancel' (by simpa using hdvd0)
          have ht' : a * ((n - (a + b_val) * (c₀ + t * a)) / a) = n - (a + b_val) * (c₀ + t * a) :=
            Nat.mul_div_cancel' hdvdt
          have : a * (t * (a + b_val)) ≤ a * d₀ := by
            rw [h0]
            have : (a + b_val) * (c₀ + t * a) = (a + b_val) * c₀ + a * (t * (a + b_val)) := by ring
            omega
          have : t * (a + b_val) ≤ d₀ := Nat.le_of_mul_le_mul_left this (by omega)
          omega
      · exact ⟨0, fun h => absurd h hpr⟩
    choose bad hbad using hbad_fn
    have hS_small_prop : ∀ p ∈ S_small, p.Prime ∧ p ≤ Y_pr := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    have hS_small_card : S_small.card ≤ Y_pr := by
      have hsub : S_small ⊆ Icc 1 Y_pr := fun p hp =>
        Finset.mem_Icc.mpr ⟨(hS_small_prop p hp).1.one_le, (hS_small_prop p hp).2⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hbonf := bonferroni_avoid_primes K_ap m S_small bad hm_odd fun p hp => (hS_small_prop p hp).1
    have hH_le : ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) ≤
        4 * ((Nat.log 2 (Nat.log 2 Y_pr + 1) + 1 : ℕ) : ℝ) := by
      have hsub : S_small ⊆ (Icc 1 Y_pr).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS_small_prop p hp).1.one_le, (hS_small_prop p hp).2⟩,
          (hS_small_prop p hp).1⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_primes_le_loglog Y_pr)
    have htail_le : ∑ j ∈ Icc (m + 1) S_small.card,
        (∑ p ∈ S_small, (1 : ℝ) / (p : ℝ)) ^ j / (j.factorial : ℝ) ≤
        (1 : ℝ) / (2 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12) := by
      have hHnn : 0 ≤ ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (bonferroni_tail_le _ hHnn m S_small.card (by linarith)) htail_small
    have herr2_le : ∑ j ∈ range (m + 1), (S_small.card.choose j : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (Y_pr : ℝ) ^ m := by
      calc ∑ j ∈ range (m + 1), (S_small.card.choose j : ℝ)
          ≤ ∑ _j ∈ range (m + 1), (Y_pr : ℝ) ^ m := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hch : S_small.card.choose j ≤ S_small.card ^ j := by
              calc S_small.card.choose j ≤ S_small.card.descFactorial j := by
                    rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _
                _ ≤ S_small.card ^ j := Nat.descFactorial_le_pow _ _
            have hY1 : 1 ≤ Y_pr := by rw [hY_pr]; exact Nat.one_le_pow _ _ (by omega)
            have : S_small.card.choose j ≤ Y_pr ^ m :=
              le_trans hch (le_trans (Nat.pow_le_pow_left hS_small_card j) (Nat.pow_le_pow_right hY1 hjm))
            exact_mod_cast this
        _ = ((m + 1 : ℕ) : ℝ) * (Y_pr : ℝ) ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hprod_lb := prod_one_sub_inv_primes_ge Y_pr S_small hS_small_prop
    set goodT := (range K_ap).filter fun t => ∀ p ∈ S_small, t % p ≠ bad p % p
    have hgoodT_lb : (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12) < (goodT.card : ℝ) := by
      have hKnn : (0 : ℝ) ≤ (K_ap : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hprod_lb hKnn
      have h2 := mul_le_mul_of_nonneg_left htail_le hKnn
      have halg : (K_ap : ℝ) * (1 / ((2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12)) -
          (K_ap : ℝ) * (1 / (2 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12)) -
          (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12) =
          (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((Nat.log 2 Y_pr + 2 : ℕ) : ℝ) ^ 12) := by ring
      dsimp only at hbonf
      linarith [hbonf, h1, h2, herr2_le, herr2_small, halg]
    -- Remove t hitting any p ∈ S_big
    let badT_big := S_big.biUnion fun p => (range K_ap).filter fun t => p ∣ c₀ + t * a
    have hbadT_big_le : (badT_big.card : ℝ) ≤ (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ) + 1) := by
      have h1 : badT_big.card ≤ ∑ p ∈ S_big, (K_ap / Y_pr + 1) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p hp => ?_)
        have ⟨hpn, hpY⟩ := Finset.mem_filter.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hpn
        have hnd : ¬ p ∣ a := fun hpa => hnot_bad (Finset.mem_biUnion.mpr
          ⟨p, hp, Finset.mem_filter.mpr ⟨haI, hpa⟩⟩)
        have hc := card_dvd_ap_coprime c₀ a K_ap p (hpr.coprime_iff_not_dvd.mpr hnd)
        have hdiv : K_ap / p ≤ K_ap / Y_pr := Nat.div_le_div_left (a := K_ap) hpY.le (by rw [hY_pr]; positivity : 0 < Y_pr)
        omega
      have hSb_le : S_big.card ≤ b := by
        have hpow : 2 ^ S_big.card ≤ ∏ p ∈ S_big, p := by
          calc 2 ^ S_big.card = ∏ _p ∈ S_big, 2 := by simp
            _ ≤ ∏ p ∈ S_big, p := Finset.prod_le_prod' fun p hp =>
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        have hdvd : (∏ p ∈ S_big, p) ∣ n :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
            (Nat.prod_primeFactors_dvd n)
        have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) (le_trans hpow (Nat.le_of_dvd (by omega) hdvd))
        rwa [← hb_eq] at hlog
      have hnat : badT_big.card ≤ b * (K_ap / Y_pr + 1) := by
        calc badT_big.card ≤ S_big.card * (K_ap / Y_pr + 1) := by simpa using h1
          _ ≤ b * (K_ap / Y_pr + 1) := Nat.mul_le_mul_right _ hSb_le
      refine le_trans (by exact_mod_cast hnat : (badT_big.card : ℝ) ≤ ((b * (K_ap / Y_pr + 1) : ℕ) : ℝ)) ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_div_le (m := K_ap) (n := Y_pr) (α := ℝ)]) (by positivity)
    have hlt_card : badT_big.card < goodT.card := by exact_mod_cast (lt_of_le_of_lt hbadT_big_le (lt_trans hbig_small hgoodT_lb))
    have hex_t : ∃ t ∈ goodT, t ∉ badT_big := by
      by_contra hall; push Not at hall
      exact absurd (Finset.card_le_card (fun t ht => hall t ht)) (not_le_of_gt hlt_card)
    obtain ⟨t, ht_good, ht_nbig⟩ := hex_t
    have ht_lt : t < K_ap := Finset.mem_range.mp (Finset.mem_filter.mp ht_good).1
    obtain ⟨hc_ge, hc_lt, hprod_le, hdvd, hd_ge, hd_lt⟩ := ht_valid t ht_lt
    let c := c₀ + t * a
    let d' := (n - (a + b_val) * c) / a
    have heq_n : a * c + a * d' + b_val * c = n := by
      have hmul : a * d' = n - (a + b_val) * c := Nat.mul_div_cancel' hdvd
      have hexp : (a + b_val) * c = a * c + b_val * c := by ring
      have hle' : (a + b_val) * c ≤ n := hprod_le
      omega
    have hcop_cd : Nat.Coprime c d' := by
      by_contra hncop
      obtain ⟨p, hpr, hpc, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
      have hpn : p ∣ n := by
        rw [← heq_n]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpc a) (dvd_mul_of_dvd_right hpd a))
          (dvd_mul_of_dvd_right hpc b_val)
      have hmem_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩
      by_cases hpY : p ≤ Y_pr
      · have hpS : p ∈ S_small := Finset.mem_filter.mpr ⟨hmem_pf, hpY⟩
        exact hbad p hpr t ht_lt ((Finset.mem_filter.mp ht_good).2 p hpS) ⟨hpc, hpd⟩
      · have hpS : p ∈ S_big := Finset.mem_filter.mpr ⟨hmem_pf, by omega⟩
        exact ht_nbig (Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hpc⟩⟩)
    exact ⟨(c, d'), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hc_ge, hc_lt⟩, Finset.mem_Ico.mpr ⟨hd_ge, hd_lt⟩⟩,
      heq_n, hcop_cd⟩
  -- 3. Choose φ : good₁ → B₂ with strictly coprime outputs, hence injective on good₁_hit!
  choose φ hφ_mem hφ_eq hφ_cop using hsol
  let good₁_hit := good₁ ∩ hit₁
  have hgh_card : 8 * good₁_hit.card ≥ L₁ * H₁ := by
    have hdiff : (good₁ \ hit₁).card ≤ B₁_sup_miss :=
      hgood₁_miss good₁ (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.1)
    have hsplit : good₁_hit.card + (good₁ \ hit₁).card = good₁.card := by
      dsimp [good₁_hit]; exact Finset.card_inter_add_card_sdiff good₁ hit₁
    omega
  let φ_tot : ℕ × ℕ → ℕ × ℕ := fun p => if hp : p ∈ good₁ then φ p hp else (0, 0)
  have hinj : Set.InjOn φ_tot (good₁_hit : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁g : p₁ ∈ good₁ := (Finset.mem_inter.mp (Finset.mem_coe.mp hp₁)).1
    have hp₂g : p₂ ∈ good₁ := (Finset.mem_inter.mp (Finset.mem_coe.mp hp₂)).1
    simp only [φ_tot, dif_pos hp₁g, dif_pos hp₂g] at heq
    let q := φ p₁ hp₁g
    have hq_mem : q ∈ B₂ := hφ_mem p₁ hp₁g
    have hq_cop : Nat.Coprime q.1 q.2 := hφ_cop p₁ hp₁g
    have heq₁ : p₁.1 * q.1 + p₁.1 * q.2 + p₁.2 * q.1 = n := hφ_eq p₁ hp₁g
    have heq₂ : p₂.1 * q.1 + p₂.1 * q.2 + p₂.2 * q.1 = n := by
      dsimp only [q]; rw [heq]; exact hφ_eq p₂ hp₂g
    have ha₁_b := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁g).1).1
    have ha₂_b := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂g).1).1
    have hc_ge : A₂ ≤ q.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hq_mem).1).1
    have ha_eq : p₁.1 = p₂.1 := by
      by_cases hle : p₁.1 ≤ p₂.1
      · have hd1 : q.1 ∣ (p₂.1 - p₁.1) * q.2 := by
          have hsub : ((p₂.1 - p₁.1 : ℕ) : ℤ) * ((q.1 : ℤ) + (q.2 : ℤ)) =
              ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * (q.1 : ℤ) := by
            have h1 : (p₁.1 : ℤ) * q.1 + p₁.1 * q.2 + p₁.2 * q.1 = n := by exact_mod_cast heq₁
            have h2 : (p₂.1 : ℤ) * q.1 + p₂.1 * q.2 + p₂.2 * q.1 = n := by exact_mod_cast heq₂
            rw [Nat.cast_sub hle]; linarith
          exact Int.ofNat_dvd.mp ⟨(p₁.2 : ℤ) - p₂.2 - (p₂.1 - p₁.1 : ℕ), by rw [Nat.cast_mul]; linarith⟩
        have h0 := Nat.eq_zero_of_dvd_of_lt (hq_cop.dvd_of_dvd_mul_right hd1) (by omega)
        omega
      · have hle' : p₂.1 ≤ p₁.1 := by omega
        have hd1 : q.1 ∣ (p₁.1 - p₂.1) * q.2 := by
          have hsub : ((p₁.1 - p₂.1 : ℕ) : ℤ) * ((q.1 : ℤ) + (q.2 : ℤ)) =
              ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (q.1 : ℤ) := by
            have h1 : (p₁.1 : ℤ) * q.1 + p₁.1 * q.2 + p₁.2 * q.1 = n := by exact_mod_cast heq₁
            have h2 : (p₂.1 : ℤ) * q.1 + p₂.1 * q.2 + p₂.2 * q.1 = n := by exact_mod_cast heq₂
            rw [Nat.cast_sub hle']; linarith
          exact Int.ofNat_dvd.mp ⟨(p₂.2 : ℤ) - p₁.2 - (p₁.1 - p₂.1 : ℕ), by rw [Nat.cast_mul]; linarith⟩
        have h0 := Nat.eq_zero_of_dvd_of_lt (hq_cop.dvd_of_dvd_mul_right hd1) (by omega)
        omega
    have hq1_pos : 0 < q.1 := by omega
    have hb_eq : p₁.2 = p₂.2 := by
      rw [ha_eq] at heq₁
      exact Nat.eq_of_mul_eq_mul_right hq1_pos (by omega)
    exact Prod.ext ha_eq hb_eq
  -- 4. Pigeonhole in B₂ (hit₂ is actually `hit X₂` restricted to B₂, and every coprime q ∈ B₂ is in B(X₂)!)
  let img := good₁_hit.image φ_tot
  have himg_card : img.card = good₁_hit.card := Finset.card_image_of_injOn hinj
  have himg_sub : img ⊆ B₂ := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpg := (Finset.mem_inter.mp hp).1
    simp only [φ_tot, dif_pos hpg]; exact hφ_mem p hpg
  have hex_hit₂ : ∃ q ∈ img, q ∈ hit₂ := by
    by_contra hall; push Not at hall
    have himg_cop : ∀ q ∈ img, Nat.Coprime q.1 q.2 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpg := (Finset.mem_inter.mp hp).1
      simp only [φ_tot, dif_pos hpg]; exact hφ_cop p hpg
    have hsub_sdiff : img ⊆ img \ hit₂ := fun q hq =>
      Finset.mem_sdiff.mpr ⟨hq, hall q hq⟩
    have h1 := le_trans (Finset.card_le_card hsub_sdiff) (himg₂_miss img himg_sub himg_cop)
    rw [himg_card] at h1
    omega
  obtain ⟨q, hq_img, hq_hit₂⟩ := hex_hit₂
  obtain ⟨p, hp_gh, rfl⟩ := Finset.mem_image.mp hq_img
  have hpg := (Finset.mem_inter.mp hp_gh).1
  refine ⟨p, (Finset.mem_inter.mp hp_gh).2, φ_tot p, hq_hit₂, ?_⟩
  simp only [φ_tot, dif_pos hpg]; exact hφ_eq p hpg

private lemma pow_two_ge_quad_R9 (m : ℕ) (hm : 26 ≤ m) :
    32000 * (m ^ 2 + 1) ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub]
    have hstep : (k + 1) ^ 2 + 1 ≤ 2 * (k ^ 2 + 1) := by nlinarith only [hk]
    calc 32000 * ((k + 1) ^ 2 + 1) ≤ 32000 * (2 * (k ^ 2 + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (32000 * (k ^ 2 + 1)) := by ring
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ]; ring

private lemma pow_two_ge_cube_R9 (m : ℕ) (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 100 ≤ k ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h2
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma four_log_add_13_le_half (q : ℕ) (hq : 200 ≤ q) :
    4 * Nat.log 2 (4 * q) + 13 ≤ q / 2 := by
  have hpow : 2 ^ Nat.log 2 (4 * q) ≤ 4 * q := Nat.pow_log_le_self 2 (by omega)
  by_cases h12 : Nat.log 2 (4 * q) ≤ 11
  · omega
  · have hl : 12 ≤ Nat.log 2 (4 * q) := by omega
    have hlin : ∀ k : ℕ, 12 ≤ k → 32 * (k + 4) ≤ 2 ^ k := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ r hr ih =>
        have : 32 * (r + 1 + 4) ≤ 2 * (32 * (r + 4)) := by omega
        calc 32 * (r + 1 + 4) ≤ 2 * (32 * (r + 4)) := this
          _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (r + 1) := by rw [pow_succ]; ring
    have h1 := hlin (Nat.log 2 (4 * q)) hl
    omega

private lemma two_mul_le_two_pow_7 (k : ℕ) (hk : 7 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

private lemma twelve_mul_lt_two_pow_7 (k : ℕ) (hk : 7 ≤ k) : 12 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

set_option maxHeartbeats 800000 in

private lemma two_pow_half_ge_C_U (C q_b : ℕ) (hq : 4 * Nat.log 2 C + 300 ≤ q_b) :
    C ^ 2 * 2 ^ 148 ≤ 2 ^ (q_b / 2) ∧ 4000 * ((q_b + 7) ^ 2 + 1) ≤ 2 ^ (q_b / 2) := by
  constructor
  · have hC : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
    have hC2 : C ^ 2 ≤ 2 ^ (2 * Nat.log 2 C + 2) := by
      calc C ^ 2 ≤ (2 ^ (Nat.log 2 C + 1)) ^ 2 := Nat.pow_le_pow_left hC.le 2
        _ = 2 ^ (2 * Nat.log 2 C + 2) := by rw [← pow_mul]; congr 1; ring
    calc C ^ 2 * 2 ^ 148 ≤ 2 ^ (2 * Nat.log 2 C + 2) * 2 ^ 148 := Nat.mul_le_mul_right _ hC2
      _ = 2 ^ (2 * Nat.log 2 C + 150) := by rw [← pow_add]
      _ ≤ 2 ^ (q_b / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hq2 : 26 ≤ q_b / 2 := by omega
    have hquad := pow_two_ge_quad_R9 (q_b / 2) hq2
    have hU : (q_b + 7) ^ 2 + 1 ≤ 8 * ((q_b / 2) ^ 2 + 1) := by
      have hlin : q_b + 7 ≤ 2 * (q_b / 2) + 8 := by omega
      have h1 : (q_b + 7) ^ 2 ≤ (2 * (q_b / 2) + 8) ^ 2 := Nat.pow_le_pow_left hlin 2
      nlinarith only [h1, hq2]
    have h32 : 32000 * ((q_b / 2) ^ 2 + 1) ≤ 2 ^ (q_b / 2) :=
      le_trans hquad (Nat.pow_le_pow_right (by decide) (by omega))
    omega

private lemma b_dom_C_U (C b : ℕ) (hq : 4 * Nat.log 2 C + 300 ≤ Nat.log 2 b) :
    let q_b := Nat.log 2 b
    let U := (Nat.log 2 (32 * (b + 1)) + 1) ^ 2 + 1
    4000 * 2 ^ 148 * C ^ 2 * U ≤ b ∧ C ^ 2 * 2 ^ 148 ≤ b ∧ 200 ≤ q_b := by
  intro q_b U
  have hqb200 : 200 ≤ q_b := by omega
  have hU_le : U ≤ (q_b + 7) ^ 2 + 1 := by
    have hb_lt : b < 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
    have h32 : 32 * (b + 1) < 2 ^ (q_b + 7) := by
      calc 32 * (b + 1) ≤ 32 * 2 ^ (q_b + 1) := Nat.mul_le_mul_left 32 (by omega)
        _ = 2 ^ (q_b + 6) := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; ring
        _ < 2 ^ (q_b + 7) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlog := Nat.log_lt_of_lt_pow (by positivity) h32
    dsimp [U]
    have : Nat.log 2 (32 * (b + 1)) + 1 ≤ q_b + 7 := by omega
    exact Nat.add_le_add_right (Nat.pow_le_pow_left this 2) 1
  obtain ⟨h1, h2⟩ := two_pow_half_ge_C_U C q_b hq
  have hpow : 2 ^ (q_b / 2) * 2 ^ (q_b / 2) ≤ b := by
    have : 2 ^ (q_b / 2) * 2 ^ (q_b / 2) = 2 ^ (q_b / 2 + q_b / 2) := (pow_add 2 _ _).symm
    rw [this]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_log_le_self 2 (by
      intro hb0; dsimp [q_b] at hqb200; rw [hb0] at hqb200; simp at hqb200))
  have hmain : 4000 * 2 ^ 148 * C ^ 2 * U ≤ b := by
    calc 4000 * 2 ^ 148 * C ^ 2 * U
        = (C ^ 2 * 2 ^ 148) * (4000 * U) := by ring
      _ ≤ (C ^ 2 * 2 ^ 148) * (4000 * ((q_b + 7) ^ 2 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4000 hU_le)
      _ ≤ 2 ^ (q_b / 2) * 2 ^ (q_b / 2) := Nat.mul_le_mul h1 h2
      _ ≤ b := hpow
  have hCb : C ^ 2 * 2 ^ 148 ≤ b := by
    have hU1 : 1 ≤ U := Nat.succ_pos _
    calc C ^ 2 * 2 ^ 148 ≤ 4000 * 2 ^ 148 * C ^ 2 * U := by
          have : 1 ≤ 4000 * U := by omega
          nlinarith only [this, Nat.zero_le (C ^ 2 * 2 ^ 148)]
      _ ≤ b := hmain
  exact ⟨hmain, hCb, hqb200⟩

set_option maxHeartbeats 4000000 in
open Classical in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13.H3 := by
  intro α c₀ c₁ η X₀ hit hα hc₀ hc₁ hη hη4 hhit
  let c₁_L2 : ℝ := min 1 (c₁ / (4 * (α + 2)))
  let c₁_H2 : ℝ := c₁_L2 / 16
  let c₁_1 : ℝ := c₁_L2 / (64 * (α + 3))
  have hc₁L2_pos : 0 < c₁_L2 := lt_min (by norm_num) (div_pos hc₁ (by linarith))
  have hc₁L2_le_one : c₁_L2 ≤ 1 := min_le_left _ _
  have hc₁L2_le_div : c₁_L2 ≤ c₁ / (4 * (α + 2)) := min_le_right _ _
  have hc₁H2_pos : 0 < c₁_H2 := div_pos hc₁L2_pos (by norm_num)
  have hc₁1_pos : 0 < c₁_1 := div_pos hc₁L2_pos (by linarith)
  have hc₁1_le_H2 : c₁_1 ≤ c₁_H2 := by
    dsimp [c₁_1, c₁_H2]
    exact div_le_div_of_nonneg_left hc₁L2_pos.le (by norm_num) (by linarith)
  have hc₁H2_le_L2 : c₁_H2 ≤ c₁_L2 := by dsimp [c₁_H2]; linarith
  have hc₁1_le_one : c₁_1 ≤ 1 := le_trans hc₁1_le_H2 (le_trans hc₁H2_le_L2 hc₁L2_le_one)
  have hc₁L2_le_c₁ : c₁_L2 ≤ c₁ := by
    have : c₁ / (4 * (α + 2)) ≤ c₁ := div_le_self hc₁.le (by linarith)
    exact le_trans hc₁L2_le_div this
  have hmul_c₁L2 : (α + 2) * c₁_L2 ≤ c₁ / 4 := by
    calc (α + 2) * c₁_L2 ≤ (α + 2) * (c₁ / (4 * (α + 2))) :=
          mul_le_mul_of_nonneg_left hc₁L2_le_div (by linarith)
      _ = c₁ / 4 := by field_simp
  let C : ℕ := max (max (max X₀ 1000) (⌈α⌉₊ + ⌈c₀⌉₊ + ⌈c₁⌉₊ + 1))
                   (⌈1 / α⌉₊ + ⌈1 / c₁⌉₊ + ⌈1 / c₁_1⌉₊ + 1)
  have hC_1000 : 1000 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC_X0 : X₀ ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC_pos : 1 ≤ C := by omega
  have hCr_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hCr_ge_1000 : (1000 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_1000
  have hα_le_C : α ≤ (C : ℝ) := by
    have h1 : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have h2 : ⌈α⌉₊ ≤ C := le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact le_trans h1 (by exact_mod_cast h2)
  have hc₀_le_C : c₀ ≤ (C : ℝ) := by
    have h1 : c₀ ≤ (⌈c₀⌉₊ : ℝ) := Nat.le_ceil c₀
    have h2 : ⌈c₀⌉₊ ≤ C := le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact le_trans h1 (by exact_mod_cast h2)
  have hc₁_le_C : c₁ ≤ (C : ℝ) := by
    have h1 : c₁ ≤ (⌈c₁⌉₊ : ℝ) := Nat.le_ceil c₁
    have h2 : ⌈c₁⌉₊ ≤ C := le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact le_trans h1 (by exact_mod_cast h2)
  have hinv_c₁_le_C : 1 / c₁ ≤ (C : ℝ) := by
    have h1 : 1 / c₁ ≤ (⌈1 / c₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈1 / c₁⌉₊ ≤ C := le_trans (by omega) (le_max_right _ _)
    exact le_trans h1 (by exact_mod_cast h2)
  have hinv_c₁1_le_C : 1 / c₁_1 ≤ (C : ℝ) := by
    have h1 : 1 / c₁_1 ≤ (⌈1 / c₁_1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈1 / c₁_1⌉₊ ≤ C := le_trans (by omega) (le_max_right _ _)
    exact le_trans h1 (by exact_mod_cast h2)
  have hc₁1_lb : 1 / (C : ℝ) ≤ c₁_1 := by
    have : 1 / (C : ℝ) ≤ 1 / (1 / c₁_1) := one_div_le_one_div_of_le (by positivity) hinv_c₁1_le_C
    simpa using this
  have hc₁L2_lb : 1 / (C : ℝ) ≤ c₁_L2 := le_trans hc₁1_lb (le_trans hc₁1_le_H2 hc₁H2_le_L2)
  have hc₁_lb : 1 / (C : ℝ) ≤ c₁ := by
    have : 1 / (C : ℝ) ≤ 1 / (1 / c₁) := one_div_le_one_div_of_le (by positivity) hinv_c₁_le_C
    simpa using this
  let q₀ : ℕ := 4 * Nat.log 2 C + 300
  let N₀ : ℕ := 2 ^ (2 ^ q₀)
  refine ⟨N₀, fun n hn => ?_⟩
  let b : ℕ := Nat.log 2 n
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by decide)) hn
  have hn4 : 4 ≤ n := by
    have h1 : 2 ≤ 2 ^ q₀ := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (show 4 ≤ 2 ^ 2 by norm_num) (le_trans (Nat.pow_le_pow_right (by decide) h1) hn)
  have hb_ge_pow : 2 ^ q₀ ≤ b := by
    have := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hb200 : 2 ^ 200 ≤ b := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hb_ge_pow
  have hb_pos : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by decide)) hb200
  have hbr_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hbr_ge_1000 : (1000 : ℝ) ≤ (b : ℝ) := by
    have : 1000 ≤ 2 ^ 200 := le_trans (by norm_num : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast le_trans this hb200
  let q_b : ℕ := Nat.log 2 b
  have hqb_ge_q0 : q₀ ≤ q_b := by
    have := Nat.log_mono_right (b := 2) hb_ge_pow
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hqb_ge : 200 ≤ q_b := by omega
  let U : ℕ := (Nat.log 2 (32 * (b + 1)) + 1) ^ 2 + 1
  obtain ⟨hb_dom, hCb, _⟩ := b_dom_C_U C b hqb_ge_q0
  have hC_le_b : C ≤ b := by
    calc C ≤ C ^ 2 := Nat.le_self_pow (by decide) C
      _ ≤ C ^ 2 * 2 ^ 148 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ b := hCb
  have hCr_le_br : (C : ℝ) ≤ (b : ℝ) := by exact_mod_cast hC_le_b
  have hC2_le_b : 100000 * C ^ 2 ≤ b := by
    have : 100000 ≤ 2 ^ 148 := by norm_num
    nlinarith only [this, hCb, Nat.zero_le (C ^ 2)]
  -- Multiplier M
  let K_mult : ℕ := 16 * C ^ 2 * (b + 1)
  let M : ℕ := 2 ^ (100 * U) * K_mult
  have hK_mult_pos : 1 ≤ K_mult := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hC_pos 2)) (Nat.succ_pos b)
  have hM_pos : 1 ≤ M := Nat.mul_pos (pow_pos (by decide) _) hK_mult_pos
  have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hlogM_nat : 40000 * C ^ 2 * (Nat.log 2 M + 10) ≤ b := by
    have hK_pow : K_mult ≤ 2 ^ (3 * (q_b + 5)) := by
      dsimp [K_mult]
      have hC_lt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
      have hC2_le : C ^ 2 ≤ 2 ^ (2 * Nat.log 2 C + 2) := by
        calc C ^ 2 ≤ (2 ^ (Nat.log 2 C + 1)) ^ 2 := Nat.pow_le_pow_left hC_lt.le 2
          _ = 2 ^ (2 * Nat.log 2 C + 2) := by rw [← pow_mul]; congr 1; ring
      have hb1_le : b + 1 ≤ 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
      calc 16 * C ^ 2 * (b + 1)
          ≤ 2 ^ 4 * 2 ^ (2 * Nat.log 2 C + 2) * 2 ^ (q_b + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hC2_le) hb1_le
        _ = 2 ^ (4 + (2 * Nat.log 2 C + 2) + (q_b + 1)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (3 * (q_b + 5)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hM_lt : M < 2 ^ (100 * U + 3 * (q_b + 5) + 1) := by
      dsimp [M]
      calc 2 ^ (100 * U) * K_mult
          ≤ 2 ^ (100 * U) * 2 ^ (3 * (q_b + 5)) := Nat.mul_le_mul_left _ hK_pow
        _ = 2 ^ (100 * U + 3 * (q_b + 5)) := (pow_add 2 _ _).symm
        _ < 2 ^ (100 * U + 3 * (q_b + 5) + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hlogM_le : Nat.log 2 M ≤ 100 * U + 3 * (q_b + 5) :=
      Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hM_lt)
    have hqb_le_U : q_b + 5 ≤ U := by
      have h1 : 2 ^ (q_b + 5) ≤ 32 * (b + 1) := by
        calc 2 ^ (q_b + 5) = 2 ^ q_b * 2 ^ 5 := pow_add 2 q_b 5
          _ = 32 * 2 ^ q_b := by rw [show (2 : ℕ) ^ 5 = 32 by decide]; ring
          _ ≤ 32 * (b + 1) := Nat.mul_le_mul_left 32 (le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega))
      have h2 := Nat.log_mono_right (b := 2) h1
      rw [Nat.log_pow (by decide : 1 < 2)] at h2
      dsimp [U]
      have h3 : q_b + 5 ≤ Nat.log 2 (32 * (b + 1)) + 1 := by omega
      exact le_trans h3 (le_trans (Nat.le_self_pow (by decide) _) (Nat.le_succ _))
    have hsum : Nat.log 2 M + 10 ≤ 120 * U := by omega
    have h40 : 40000 * C ^ 2 * (120 * U) ≤ 4000 * 2 ^ 148 * C ^ 2 * U := by
      have : 40000 * 120 ≤ 4000 * 2 ^ 148 := by norm_num
      nlinarith only [this, Nat.zero_le (C ^ 2 * U)]
    exact le_trans (Nat.mul_le_mul_left _ hsum) (le_trans h40 hb_dom)
  have hM_le_pow : M ≤ 2 ^ (b / 8) := by
    have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
    have h1 : Nat.log 2 M + 1 ≤ b / 8 := by
      have : 8 * (Nat.log 2 M + 1) ≤ 40000 * C ^ 2 * (Nat.log 2 M + 10) := by
        have hC1 : 1 ≤ C ^ 2 := by nlinarith only [hC_pos]
        nlinarith only [hC1]
      omega
    exact le_trans hlt.le (Nat.pow_le_pow_right (by decide) h1)
  -- Estimated slope, density, and denominator
  let s_est : ℝ := α + 2 * c₀ / (b : ℝ)
  let δ_est : ℝ := 2 * c₁_L2 / (b : ℝ)
  let D_est : ℝ := 1 + 2 * s_est + (s_est + 5 / 8) * δ_est
  have hs_est_pos : 0 < s_est := by dsimp [s_est]; positivity
  have hs_est_le : s_est ≤ α + 1 := by
    dsimp [s_est]
    have h1 : 2 * c₀ / (b : ℝ) ≤ 1 := by
      rw [div_le_one hbr_pos]
      have h2C : 2 * C ≤ b := by nlinarith only [hC2_le_b, hC_pos]
      have h2Cr : 2 * (C : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2C
      linarith only [hc₀_le_C, h2Cr]
    linarith
  have hs_est_le_2C : s_est ≤ 2 * (C : ℝ) := by linarith [hs_est_le, hα_le_C, hCr_ge_1000]
  have hδ_est_pos : 0 < δ_est := by dsimp [δ_est]; positivity
  have hδ_est_le : δ_est ≤ 1 / 500 := by
    dsimp [δ_est]
    rw [div_le_iff₀ hbr_pos]
    linarith [hc₁L2_le_one, hbr_ge_1000]
  have hD_est_ge_one : 1 ≤ D_est := by
    dsimp [D_est]
    have : 0 ≤ (s_est + 5 / 8) * δ_est := by positivity
    linarith
  have hD_est_le : D_est ≤ 6 * (C : ℝ) := by
    dsimp [D_est]
    have h1 : (s_est + 5 / 8) * δ_est ≤ s_est + 1 := by
      have : (s_est + 5 / 8) * δ_est ≤ (s_est + 1) * 1 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    linarith [hs_est_le_2C, hCr_ge_1000]
  -- Choose X₁, X₂
  let P_nat : ℕ := ⌊(n : ℝ) / (D_est * (M : ℝ))⌋₊
  let X₁ : ℕ := Nat.sqrt P_nat
  let X₂ : ℕ := M * X₁
  have h2b_le_n : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hP_ge_pow : 2 ^ (b - b / 4) ≤ P_nat := by
    have hDM : D_est * (M : ℝ) ≤ (2 : ℝ) ^ (b / 4) := by
      have hD_le_pow : D_est ≤ (2 : ℝ) ^ (b / 8) := by
        have h1 : 6 * C ≤ b := by nlinarith only [hC2_le_b, hC_pos]
        have h2 : b ≤ 2 ^ (b / 8) := by
          have hqb_ge2 : 26 ≤ b / 8 := by omega
          have hq := pow_two_ge_quad_R9 (b / 8) hqb_ge2
          have hsq : b ≤ (b / 8) ^ 2 + 1 := by
            have hdiv : b ≤ 8 * (b / 8) + 7 := by omega
            have : 64 ≤ b / 8 := by omega
            nlinarith only [this, hdiv]
          have : 2 ^ (b / 8 - 1) ≤ 2 ^ (b / 8) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact le_trans hD_est_le (by exact_mod_cast le_trans h1 h2)
      have hM_le_pow_r : (M : ℝ) ≤ (2 : ℝ) ^ (b / 8) := by exact_mod_cast hM_le_pow
      calc D_est * (M : ℝ) ≤ (2 : ℝ) ^ (b / 8) * (2 : ℝ) ^ (b / 8) :=
            mul_le_mul hD_le_pow hM_le_pow_r (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (b / 8 + b / 8) := (pow_add 2 _ _).symm
        _ ≤ (2 : ℝ) ^ (b / 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : (2 : ℝ) ^ (b - b / 4) ≤ (n : ℝ) / (D_est * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (b - b / 4) * (D_est * (M : ℝ))
          ≤ (2 : ℝ) ^ (b - b / 4) * (2 : ℝ) ^ (b / 4) :=
            mul_le_mul_of_nonneg_left hDM (by positivity)
        _ = (2 : ℝ) ^ ((b - b / 4) + b / 4) := (pow_add 2 _ _).symm
        _ = (2 : ℝ) ^ b := by congr 1; omega
        _ ≤ (n : ℝ) := by exact_mod_cast h2b_le_n
    exact Nat.le_floor (by push_cast; exact hdiv)
  have hX₁_ge_pow : 2 ^ (b / 4) ≤ X₁ := by
    dsimp [X₁]
    apply Nat.le_sqrt.mpr
    calc 2 ^ (b / 4) * 2 ^ (b / 4) = 2 ^ (b / 4 + b / 4) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (b - b / 4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ P_nat := hP_ge_pow
  have hX₁_ge_b4 : (b + 1) ^ 4 * 100000000 * C ≤ X₁ := by
    have hC_b : C ≤ b + 1 := by omega
    have h1 : (b + 1) ^ 4 * 100000000 * C ≤ 100000000 * (b + 1) ^ 5 := by
      have := Nat.mul_le_mul_left ((b + 1) ^ 4 * 100000000) hC_b
      linarith
    have h2 : 100000000 * (b + 1) ^ 5 ≤ 2 ^ (b / 4) := by
      have hb4_ge : 26 ≤ b / 24 := by omega
      have hcube := pow_two_ge_quad_R9 (b / 24) hb4_ge
      have hlin : 100 * (b + 1) ≤ (b / 24) ^ 2 + 1 := by
        have hdiv : b ≤ 24 * (b / 24) + 23 := by omega
        have : 10000 ≤ b / 24 := by omega
        nlinarith only [this, hdiv]
      have h100 : 100 * (b + 1) ≤ 2 ^ (b / 24) :=
        le_trans hlin (le_trans (by omega : (b / 24) ^ 2 + 1 ≤ 32000 * ((b / 24) ^ 2 + 1))
          (le_trans hcube (Nat.pow_le_pow_right (by decide) (by omega))))
      calc 100000000 * (b + 1) ^ 5 ≤ (100 * (b + 1)) ^ 5 := by
            have heq : (100 * (b + 1)) ^ 5 = 10000000000 * (b + 1) ^ 5 := by ring
            rw [heq]; exact Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2 ^ (b / 24)) ^ 5 := Nat.pow_le_pow_left h100 5
        _ = 2 ^ (b / 24 * 5) := (pow_mul 2 _ 5).symm
        _ ≤ 2 ^ (b / 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (le_trans h1 h2) hX₁_ge_pow
  have hX1_pos : 1 ≤ X₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hX₁_ge_pow
  have hX₁_ge_X0 : X₀ ≤ X₁ := by
    have : C ≤ X₁ := by
      have : 1 ≤ (b + 1) ^ 4 * 100000000 := Nat.mul_pos (pow_pos (Nat.succ_pos b) 4) (by decide)
      nlinarith only [this, hX₁_ge_b4]
    exact le_trans hC_X0 this
  have hX₂_ge_X1 : X₁ ≤ X₂ := Nat.le_mul_of_pos_left X₁ hM_pos
  have hX₂_ge_X0 : X₀ ≤ X₂ := le_trans hX₁_ge_X0 hX₂_ge_X1
  have hX2_pos : 1 ≤ X₂ := le_trans hX1_pos hX₂_ge_X1
  have hX1r_pos : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast hX1_pos
  have hX2r_pos : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast hX2_pos
  have hX₁X₂_le_n : X₁ * X₂ ≤ n := by
    have h1 : (X₁ * X₁ : ℕ) ≤ P_nat := Nat.sqrt_le P_nat
    have h2 : (X₁ : ℝ) * (X₁ : ℝ) ≤ (n : ℝ) / (D_est * (M : ℝ)) :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    have h3 : (X₁ : ℝ) * (X₂ : ℝ) * D_est ≤ (n : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at h2
      have : (X₂ : ℝ) = (M : ℝ) * (X₁ : ℝ) := by dsimp [X₂]; push_cast; rfl
      rw [this]; linarith
    have h4 : (X₁ : ℝ) * (X₂ : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hD_est_ge_one (mul_nonneg hX1r_pos.le hX2r_pos.le)
      linarith
    exact_mod_cast h4
  -- Tight bounds on n / (X₁ * X₂) vs D_est
  have hratio_le : D_est ≤ (n : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hX1r_pos hX2r_pos)]
    have h1 : (X₁ * X₁ : ℕ) ≤ P_nat := Nat.sqrt_le P_nat
    have h2 : (X₁ : ℝ) * (X₁ : ℝ) ≤ (n : ℝ) / (D_est * (M : ℝ)) :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h2
    have hX2_eq : (X₂ : ℝ) = (M : ℝ) * (X₁ : ℝ) := by dsimp [X₂]; push_cast; rfl
    rw [hX2_eq]; linarith
  have hratio_ge : (n : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) ≤ D_est + δ_est / 1000 := by
    have hP_lt : (n : ℝ) / (D_est * (M : ℝ)) < (P_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hX_lt : P_nat < (X₁ + 1) * (X₁ + 1) := Nat.lt_succ_sqrt P_nat
    have hn_lt : (n : ℝ) < D_est * (M : ℝ) * (((X₁ : ℝ) + 1) ^ 2 + 1) := by
      have h1 : (n : ℝ) / (D_est * (M : ℝ)) < ((X₁ : ℝ) + 1) ^ 2 + 1 := by
        have hXr : (P_nat : ℝ) < ((X₁ : ℝ) + 1) ^ 2 := by
          have : (P_nat : ℝ) < ((X₁ + 1 : ℕ) : ℝ) * ((X₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hX_lt
          push_cast at this; linarith
        linarith
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    rw [div_le_iff₀ (mul_pos hX1r_pos hX2r_pos)]
    have hX2_eq : (X₂ : ℝ) = (M : ℝ) * (X₁ : ℝ) := by dsimp [X₂]; push_cast; rfl
    have herr : D_est * (2 * (X₁ : ℝ) + 2) ≤ (δ_est / 1000) * ((X₁ : ℝ) * (X₁ : ℝ)) := by
      have h2X : 2 * (X₁ : ℝ) + 2 ≤ 4 * (X₁ : ℝ) := by
        have : (1 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX1_pos
        linarith only [this]
      have hstep : 24 * (C : ℝ) * (X₁ : ℝ) ≤ (1 / (1000 * (C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) * (X₁ : ℝ)) := by
        have hXbig : 24000 * (C : ℝ) ^ 2 * (b : ℝ) ≤ (X₁ : ℝ) := by
          have h1 : 24000 * C ^ 2 * b ≤ (b + 1) ^ 4 * 100000000 * C := by
            have hC1 : C ≤ b + 1 := by omega
            calc 24000 * C ^ 2 * b = 24000 * (C * b) * C := by ring
              _ ≤ 24000 * ((b + 1) * (b + 1)) * C :=
                  Nat.mul_le_mul_right C (Nat.mul_le_mul_left 24000 (Nat.mul_le_mul hC1 (Nat.le_succ b)))
              _ ≤ 100000000 * ((b + 1) ^ 4) * C := by
                  have hsq : (b + 1) * (b + 1) ≤ (b + 1) ^ 4 := by
                    calc (b + 1) * (b + 1) = (b + 1) ^ 2 := (pow_two _).symm
                      _ ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos b) (by decide)
                  exact Nat.mul_le_mul_right C (Nat.mul_le_mul (by decide) hsq)
              _ = (b + 1) ^ 4 * 100000000 * C := by ring
          exact_mod_cast le_trans h1 hX₁_ge_b4
        have hpos : (0 : ℝ) < 1000 * (C : ℝ) * (b : ℝ) := by positivity
        have hmul : (24 * (C : ℝ) * (X₁ : ℝ)) * (1000 * (C : ℝ) * (b : ℝ)) ≤ (X₁ : ℝ) * (X₁ : ℝ) := by
          nlinarith only [hXbig, hX1r_pos]
        rw [show (1 / (1000 * (C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) * (X₁ : ℝ)) =
          ((X₁ : ℝ) * (X₁ : ℝ)) / (1000 * (C : ℝ) * (b : ℝ)) by ring, le_div_iff₀ hpos]
        linarith
      have hδ_lb : 1 / (1000 * (C : ℝ) * (b : ℝ)) ≤ δ_est / 1000 := by
        dsimp [δ_est]
        rw [show (2 * c₁_L2 / (b : ℝ)) / 1000 = c₁_L2 / (500 * (b : ℝ)) by ring]
        calc 1 / (1000 * (C : ℝ) * (b : ℝ)) = (1 / (C : ℝ)) / (1000 * (b : ℝ)) := by ring
          _ ≤ c₁_L2 / (1000 * (b : ℝ)) := div_le_div_of_nonneg_right hc₁L2_lb (by positivity)
          _ ≤ c₁_L2 / (500 * (b : ℝ)) := div_le_div_of_nonneg_left hc₁L2_pos.le (by positivity) (by linarith)
      calc D_est * (2 * (X₁ : ℝ) + 2) ≤ (6 * (C : ℝ)) * (4 * (X₁ : ℝ)) :=
            mul_le_mul hD_est_le h2X (by positivity) (by positivity)
        _ = 24 * (C : ℝ) * (X₁ : ℝ) := by ring
        _ ≤ (1 / (1000 * (C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) * (X₁ : ℝ)) := hstep
        _ ≤ (δ_est / 1000) * ((X₁ : ℝ) * (X₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hδ_lb (by positivity)
    rw [hX2_eq]
    have hmul_M := mul_le_mul_of_nonneg_left herr hMr_pos.le
    linarith
  -- Tight bounds on lg₁, lg₂ relative to b / 2
  let lg₁ : ℕ := Nat.log 2 X₁ + 1
  let lg₂ : ℕ := Nat.log 2 X₂ + 1
  have hlg₁_le : lg₁ ≤ b + 1 := by
    have : X₁ ≤ n := le_trans (Nat.le_mul_of_pos_right X₁ hX2_pos) hX₁X₂_le_n
    have := Nat.log_mono_right (b := 2) this; dsimp [lg₁, b]; omega
  have hlg₂_le : lg₂ ≤ b + 1 := by
    have : X₂ ≤ n := le_trans (Nat.le_mul_of_pos_left X₂ hX1_pos) hX₁X₂_le_n
    have := Nat.log_mono_right (b := 2) this; dsimp [lg₂, b]; omega
  have hlg₁_ge : b / 4 ≤ lg₁ := by
    have := Nat.log_mono_right (b := 2) hX₁_ge_pow
    rw [Nat.log_pow (by decide : 1 < 2)] at this; dsimp [lg₁]; omega
  have hlg₂_ge : b / 4 ≤ lg₂ := le_trans hlg₁_ge (Nat.add_le_add_right (Nat.log_mono_right hX₂_ge_X1) 1)
  have hlg1r_pos : (0 : ℝ) < (lg₁ : ℝ) := by exact_mod_cast (show 0 < lg₁ by dsimp [lg₁]; omega)
  have hlg2r_pos : (0 : ℝ) < (lg₂ : ℝ) := by exact_mod_cast (show 0 < lg₂ by dsimp [lg₂]; omega)
  have hlg_dev : |(lg₁ : ℝ) - (b : ℝ) / 2| ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) ∧
                 |(lg₂ : ℝ) - (b : ℝ) / 2| ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) := by
    have hlogD : Nat.log 2 (Nat.ceil (2 * D_est)) ≤ Nat.log 2 C + 4 := by
      have hceil : Nat.ceil (2 * D_est) ≤ 12 * C :=
        Nat.ceil_le.mpr (by exact_mod_cast (by linarith [hD_est_le] : 2 * D_est ≤ 12 * (C : ℝ)))
      have hClt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
      have hlt : 12 * C < 2 ^ (Nat.log 2 C + 5) := by
        calc 12 * C < 16 * 2 ^ (Nat.log 2 C + 1) := by
              have : 12 * C < 12 * 2 ^ (Nat.log 2 C + 1) := Nat.mul_lt_mul_of_pos_left hClt (by decide)
              omega
          _ = 2 ^ (Nat.log 2 C + 5) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; ring
      have : Nat.ceil (2 * D_est) < 2 ^ (Nat.log 2 C + 5) := lt_of_le_of_lt hceil hlt
      exact Nat.lt_succ_iff.mp (by
        by_cases hz : Nat.ceil (2 * D_est) = 0
        · simp [hz]
        · exact Nat.log_lt_of_lt_pow hz this)
    have hlogC_le : Nat.log 2 C ≤ Nat.log 2 M + 1 := by
      have h1 : C ≤ M := by
        dsimp [M, K_mult]
        have : C ≤ C ^ 2 := Nat.le_self_pow (by decide) C
        have : 1 ≤ 2 ^ (100 * U) * 16 * (b + 1) := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (by decide)) (Nat.succ_pos b)
        nlinarith only [this, ‹C ≤ C ^ 2›]
      exact le_trans (Nat.log_mono_right h1) (Nat.le_succ _)
    have hupper : 2 * Nat.log 2 X₁ + Nat.log 2 M ≤ b := by
      have hpow : 2 ^ (2 * Nat.log 2 X₁ + Nat.log 2 M) ≤ X₁ * X₂ := by
        have h1 : 2 ^ Nat.log 2 X₁ ≤ X₁ := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
        calc 2 ^ (2 * Nat.log 2 X₁ + Nat.log 2 M)
            = 2 ^ Nat.log 2 X₁ * (2 ^ Nat.log 2 M * 2 ^ Nat.log 2 X₁) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ X₁ * (M * X₁) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h1)
          _ = X₁ * X₂ := rfl
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) (le_trans hpow hX₁X₂_le_n)
    have hlower : b ≤ 2 * lg₁ + Nat.log 2 M + Nat.log 2 (Nat.ceil (2 * D_est)) + 2 := by
      have h1 : (n : ℝ) ≤ (2 * D_est) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right hratio_ge (mul_nonneg hX1r_pos.le hX2r_pos.le)
        rw [div_mul_cancel₀ _ (mul_pos hX1r_pos hX2r_pos).ne'] at h
        have : D_est + δ_est / 1000 ≤ 2 * D_est := by linarith [hD_est_ge_one, hδ_est_le]
        exact le_trans h (mul_le_mul_of_nonneg_right this (mul_nonneg hX1r_pos.le hX2r_pos.le))
      have h2 : n ≤ Nat.ceil (2 * D_est) * (X₁ * X₂) := by
        have hc : 2 * D_est ≤ (Nat.ceil (2 * D_est) : ℝ) := Nat.le_ceil _
        have : (n : ℝ) ≤ (Nat.ceil (2 * D_est) : ℝ) * ((X₁ : ℝ) * (X₂ : ℝ)) :=
          le_trans h1 (mul_le_mul_of_nonneg_right hc (mul_nonneg hX1r_pos.le hX2r_pos.le))
        exact_mod_cast this
      have hX1_lt : X₁ < 2 ^ lg₁ := Nat.lt_pow_succ_log_self (by decide) X₁
      have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hD_lt : Nat.ceil (2 * D_est) < 2 ^ (Nat.log 2 (Nat.ceil (2 * D_est)) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hprod_lt : n < 2 ^ (2 * lg₁ + Nat.log 2 M + Nat.log 2 (Nat.ceil (2 * D_est)) + 2) := by
        calc n ≤ Nat.ceil (2 * D_est) * (X₁ * (M * X₁)) := h2
          _ < 2 ^ (Nat.log 2 (Nat.ceil (2 * D_est)) + 1) * (2 ^ lg₁ * (2 ^ (Nat.log 2 M + 1) * 2 ^ lg₁)) := by
              have h1 : M * X₁ < 2 ^ (Nat.log 2 M + 1) * 2 ^ lg₁ :=
                Nat.mul_lt_mul_of_lt_of_lt hM_lt hX1_lt
              have h2' : X₁ * (M * X₁) < 2 ^ lg₁ * (2 ^ (Nat.log 2 M + 1) * 2 ^ lg₁) :=
                Nat.mul_lt_mul_of_lt_of_lt hX1_lt h1
              exact Nat.mul_lt_mul_of_lt_of_lt hD_lt h2'
          _ = 2 ^ (2 * lg₁ + Nat.log 2 M + Nat.log 2 (Nat.ceil (2 * D_est)) + 2) := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hprod_lt)
    have hlog2_X2_lo : Nat.log 2 X₁ + Nat.log 2 M ≤ Nat.log 2 X₂ := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      rw [Nat.add_comm, pow_add]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (Nat.ne_of_gt hM_pos)) (Nat.pow_log_le_self 2 (Nat.ne_of_gt hX1_pos))
    have hlog2_X2_hi : Nat.log 2 X₂ ≤ Nat.log 2 X₁ + Nat.log 2 M + 1 := by
      have hlt : X₂ < 2 ^ (Nat.log 2 X₁ + Nat.log 2 M + 2) := by
        dsimp [X₂]
        calc M * X₁ < 2 ^ (Nat.log 2 M + 1) * 2 ^ (Nat.log 2 X₁ + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide) M)
                (Nat.lt_pow_succ_log_self (by decide) X₁)
          _ = 2 ^ (Nat.log 2 X₁ + Nat.log 2 M + 2) := by rw [← pow_add]; congr 1; ring
      have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hX2_pos) hlt; omega
    have hslack : 2 * ((Nat.log 2 M : ℝ) + 10) ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) := by
      have : (40000 : ℝ) * (C : ℝ) ^ 2 * ((Nat.log 2 M : ℝ) + 10) ≤ (b : ℝ) := by
        exact_mod_cast hlogM_nat
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1_abs : |(lg₁ : ℝ) - (b : ℝ) / 2| ≤ (Nat.log 2 M : ℝ) + 10 := by
      rw [abs_le]
      have hu : (2 * (Nat.log 2 X₁ : ℝ) + (Nat.log 2 M : ℝ)) ≤ (b : ℝ) := by exact_mod_cast hupper
      have hl : (b : ℝ) ≤ 2 * (lg₁ : ℝ) + (Nat.log 2 M : ℝ) + (Nat.log 2 (Nat.ceil (2 * D_est)) : ℝ) + 2 := by
        exact_mod_cast hlower
      have hld : (Nat.log 2 (Nat.ceil (2 * D_est)) : ℝ) ≤ (Nat.log 2 M : ℝ) + 5 := by
        exact_mod_cast le_trans hlogD (by omega : Nat.log 2 C + 4 ≤ Nat.log 2 M + 5)
      have hlg1_eq : (lg₁ : ℝ) = (Nat.log 2 X₁ : ℝ) + 1 := by dsimp [lg₁]; push_cast; rfl
      constructor <;> linarith
    have h2_abs : |(lg₂ : ℝ) - (b : ℝ) / 2| ≤ (Nat.log 2 M : ℝ) + 10 := by
      rw [abs_le]
      have hu : (2 * (Nat.log 2 X₁ : ℝ) + (Nat.log 2 M : ℝ)) ≤ (b : ℝ) := by exact_mod_cast hupper
      have hl : (b : ℝ) ≤ 2 * (lg₁ : ℝ) + (Nat.log 2 M : ℝ) + (Nat.log 2 (Nat.ceil (2 * D_est)) : ℝ) + 2 := by
        exact_mod_cast hlower
      have hld : (Nat.log 2 (Nat.ceil (2 * D_est)) : ℝ) ≤ (Nat.log 2 M : ℝ) + 5 := by
        exact_mod_cast le_trans hlogD (by omega : Nat.log 2 C + 4 ≤ Nat.log 2 M + 5)
      have hlg1_eq : (lg₁ : ℝ) = (Nat.log 2 X₁ : ℝ) + 1 := by dsimp [lg₁]; push_cast; rfl
      have hlg2_lo : (Nat.log 2 X₁ : ℝ) + (Nat.log 2 M : ℝ) + 1 ≤ (lg₂ : ℝ) := by
        dsimp [lg₂]; exact_mod_cast Nat.add_le_add_right hlog2_X2_lo 1
      have hlg2_hi : (lg₂ : ℝ) ≤ (Nat.log 2 X₁ : ℝ) + (Nat.log 2 M : ℝ) + 2 := by
        dsimp [lg₂]; exact_mod_cast Nat.add_le_add_right hlog2_X2_hi 1
      constructor <;> linarith
    have h1_half : (Nat.log 2 M : ℝ) + 10 ≤ 2 * ((Nat.log 2 M : ℝ) + 10) := by linarith
    exact ⟨le_trans h1_abs (le_trans h1_half hslack), le_trans h2_abs (le_trans h1_half hslack)⟩
  -- Deduce |s_i - s_est| ≤ δ_est / 500 and |δ₂ - δ_est| ≤ δ_est / (5000 * C^2)
  let s₁ : ℝ := α + c₀ / (lg₁ : ℝ)
  let s₂ : ℝ := α + c₀ / (lg₂ : ℝ)
  let δ₂ : ℝ := c₁_L2 / (lg₂ : ℝ)
  have hlg_ge_quarter : (b : ℝ) / 4 ≤ (lg₁ : ℝ) ∧ (b : ℝ) / 4 ≤ (lg₂ : ℝ) := by
    have hC2 : (20000 : ℝ) * (C : ℝ) ^ 2 ≥ 4 := by nlinarith only [hCr_ge_1000]
    have hdev_q : (b : ℝ) / (20000 * (C : ℝ) ^ 2) ≤ (b : ℝ) / 4 :=
      div_le_div_of_nonneg_left hbr_pos.le (by norm_num) hC2
    exact ⟨by linarith [(abs_le.mp hlg_dev.1).1], by linarith [(abs_le.mp hlg_dev.2).1]⟩
  have hs_close : ∀ (lg : ℝ), (b : ℝ) / 4 ≤ lg → |lg - (b : ℝ) / 2| ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) →
      |(α + c₀ / lg) - s_est| ≤ δ_est / 500 := by
    intro lg hlg_q hdev
    have hlg_p : 0 < lg := by linarith
    have heq : (α + c₀ / lg) - s_est = c₀ * (((b : ℝ) / 2 - lg) / (lg * ((b : ℝ) / 2))) := by
      dsimp [s_est]; field_simp [hlg_p.ne', hbr_pos.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg hc₀, abs_div, abs_of_pos (mul_pos hlg_p (by linarith))]
    have habs : |(b : ℝ) / 2 - lg| ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) := by rwa [abs_sub_comm]
    have hden_lb : (b : ℝ) ^ 2 / 8 ≤ lg * ((b : ℝ) / 2) := by nlinarith only [hlg_q, hbr_pos]
    have hdiv_le : |(b : ℝ) / 2 - lg| / (lg * ((b : ℝ) / 2)) ≤ 1 / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) := by
      calc |(b : ℝ) / 2 - lg| / (lg * ((b : ℝ) / 2))
          ≤ ((b : ℝ) / (20000 * (C : ℝ) ^ 2)) / ((b : ℝ) ^ 2 / 8) :=
            div_le_div₀ (by positivity) habs (by positivity) hden_lb
        _ = 1 / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) := by field_simp; ring
    have hprod_le : c₀ * (1 / (2500 * (C : ℝ) ^ 2 * (b : ℝ))) ≤ 1 / (2500 * (C : ℝ) * (b : ℝ)) := by
      have : c₀ / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) ≤ (C : ℝ) / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) :=
        div_le_div_of_nonneg_right hc₀_le_C (by positivity)
      calc c₀ * (1 / (2500 * (C : ℝ) ^ 2 * (b : ℝ))) = c₀ / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) := by ring
        _ ≤ (C : ℝ) / (2500 * (C : ℝ) ^ 2 * (b : ℝ)) := this
        _ = 1 / (2500 * (C : ℝ) * (b : ℝ)) := by field_simp
    have hδ_lb : 1 / (2500 * (C : ℝ) * (b : ℝ)) ≤ δ_est / 500 := by
      dsimp [δ_est]
      rw [show (2 * c₁_L2 / (b : ℝ)) / 500 = c₁_L2 / (250 * (b : ℝ)) by ring]
      calc 1 / (2500 * (C : ℝ) * (b : ℝ)) = (1 / (C : ℝ)) / (2500 * (b : ℝ)) := by ring
        _ ≤ c₁_L2 / (2500 * (b : ℝ)) := div_le_div_of_nonneg_right hc₁L2_lb (by positivity)
        _ ≤ c₁_L2 / (250 * (b : ℝ)) := div_le_div_of_nonneg_left hc₁L2_pos.le (by positivity) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hdiv_le hc₀) (le_trans hprod_le hδ_lb)
  have hs1_close : |s₁ - s_est| ≤ δ_est / 500 := hs_close (lg₁ : ℝ) hlg_ge_quarter.1 hlg_dev.1
  have hs2_close : |s₂ - s_est| ≤ δ_est / 500 := hs_close (lg₂ : ℝ) hlg_ge_quarter.2 hlg_dev.2
  have hs1_le_a2 : s₁ ≤ α + 2 := by linarith [(abs_le.mp hs1_close).2, hs_est_le, hδ_est_le]
  have hs2_le_a2 : s₂ ≤ α + 2 := by linarith [(abs_le.mp hs2_close).2, hs_est_le, hδ_est_le]
  have hs1_ge_a : α ≤ s₁ := by dsimp [s₁]; linarith [show 0 ≤ c₀ / (lg₁ : ℝ) by positivity]
  have hs2_ge_a : α ≤ s₂ := by dsimp [s₂]; linarith [show 0 ≤ c₀ / (lg₂ : ℝ) by positivity]
  have hδ2_close : |δ₂ - δ_est| ≤ δ_est / (5000 * (C : ℝ) ^ 2) := by
    have heq : δ₂ - δ_est = δ_est * (((b : ℝ) / 2 - (lg₂ : ℝ)) / (lg₂ : ℝ)) := by
      dsimp [δ₂, δ_est]; field_simp [hlg2r_pos.ne', hbr_pos.ne']
    rw [heq, abs_mul, abs_of_pos hδ_est_pos, abs_div, abs_of_pos hlg2r_pos]
    have habs : |(b : ℝ) / 2 - (lg₂ : ℝ)| ≤ (b : ℝ) / (20000 * (C : ℝ) ^ 2) := by
      rw [abs_sub_comm]; exact hlg_dev.2
    have hfrac : |(b : ℝ) / 2 - (lg₂ : ℝ)| / (lg₂ : ℝ) ≤ 1 / (5000 * (C : ℝ) ^ 2) := by
      calc |(b : ℝ) / 2 - (lg₂ : ℝ)| / (lg₂ : ℝ)
          ≤ ((b : ℝ) / (20000 * (C : ℝ) ^ 2)) / ((b : ℝ) / 4) :=
            div_le_div₀ (by positivity) habs (by positivity) hlg_ge_quarter.2
        _ = 1 / (5000 * (C : ℝ) ^ 2) := by field_simp; ring
    calc δ_est * (|(b : ℝ) / 2 - (lg₂ : ℝ)| / (lg₂ : ℝ))
        ≤ δ_est * (1 / (5000 * (C : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hfrac hδ_est_pos.le
      _ = δ_est / (5000 * (C : ℝ) ^ 2) := by ring
  have hs_mul_δ_err : s_est * |δ₂ - δ_est| ≤ δ_est / 2500 := by
    calc s_est * |δ₂ - δ_est|
        ≤ (2 * (C : ℝ)) * (δ_est / (5000 * (C : ℝ) ^ 2)) :=
          mul_le_mul hs_est_le_2C hδ2_close (abs_nonneg _) (by positivity)
      _ = δ_est / (2500 * (C : ℝ)) := by field_simp; ring
      _ ≤ δ_est / 2500 := div_le_div_of_nonneg_left hδ_est_pos.le (by norm_num) (by linarith)
  have hδ2_err_100 : |δ₂ - δ_est| ≤ δ_est / 100 :=
    le_trans hδ2_close (div_le_div_of_nonneg_left hδ_est_pos.le (by norm_num) (by nlinarith only [hCr_ge_1000]))
  -- Sub-rectangle parameters inside B_shear(X₁) and B_shear(X₂)
  let L₁ : ℕ := ⌊c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ)⌋₊
  let H₁' : ℕ := L₁
  let Y₁ : ℕ := ⌊s₁ * ((X₁ + L₁ : ℕ) : ℝ)⌋₊
  let L₂ : ℕ := ⌊c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ)⌋₊
  let H₂' : ℕ := ⌊c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ)⌋₊
  let Y₂ : ℕ := ⌊s₂ * ((X₂ + L₂ : ℕ) : ℝ)⌋₊
  let H₁_band : ℕ := max 1 ⌊c₁ * (X₁ : ℝ) / (lg₁ : ℝ)⌋₊
  let H₂_band : ℕ := max 1 ⌊c₁ * (X₂ : ℝ) / (lg₂ : ℝ)⌋₊
  let Q₁ : ℕ := ⌊(X₁ : ℝ) ^ η⌋₊
  let Q₂ : ℕ := ⌊(X₂ : ℝ) ^ η⌋₊
  let box₁ : Finset (ℕ × ℕ) :=
    (Ico X₁ (2 * X₁)).biUnion fun a => (Ico ⌊s₁ * (a : ℝ)⌋₊ (⌊s₁ * (a : ℝ)⌋₊ + H₁_band)).image (a, ·)
  let box₂ : Finset (ℕ × ℕ) :=
    (Ico X₂ (2 * X₂)).biUnion fun a => (Ico ⌊s₂ * (a : ℝ)⌋₊ (⌊s₂ * (a : ℝ)⌋₊ + H₂_band)).image (a, ·)
  let B₁_filt := box₁.filter fun q => ∀ p ≤ Q₁, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  let B₂_filt := box₂.filter fun q => ∀ p ≤ Q₂, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  obtain ⟨hsub1_B, hdens1⟩ := hhit X₁ hX₁_ge_X0
  obtain ⟨hsub2_B, hdens2⟩ := hhit X₂ hX₂_ge_X0
  -- Bounds on L₁, L₂, H₂'
  have hL1_lb : (X₁ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) ≤ (L₁ : ℝ) := by
    have hraw : (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) ≤ c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) := by
      have h1 : (1 / (C : ℝ)) * (X₁ : ℝ) / ((b : ℝ) + 1) ≤ c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁1_lb hX1r_pos.le)
          hlg1r_pos (by exact_mod_cast hlg₁_le : (lg₁ : ℝ) ≤ (b : ℝ) + 1)
      have : (1 / (C : ℝ)) * (X₁ : ℝ) / ((b : ℝ) + 1) = (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by field_simp
      linarith only [h1, this]
    have hfl : c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) - 1 < (L₁ : ℝ) := by
      have h := Nat.lt_floor_add_one (c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ)); linarith only [h]
    have h2 : 2 ≤ (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : 2 * C * (b + 1) ≤ X₁ := by
        have : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos b)
        nlinarith only [this, hX₁_ge_b4, Nat.zero_le (C * (b + 1))]
      rw [← mul_assoc]; exact_mod_cast hnat
    have hhalf : (X₁ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) = ((X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1))) / 2 := by rw [div_div]; congr 1; ring
    linarith only [hraw, hfl, h2, hhalf]
  have hL1_ub : (L₁ : ℝ) ≤ c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) := Nat.floor_le (by positivity)
  have hL2_ub : (L₂ : ℝ) ≤ c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ) := Nat.floor_le (by positivity)
  have hH2'_ub : (H₂' : ℝ) ≤ c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ) := Nat.floor_le (by positivity)
  have hL2_lb : c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ) - 1 < (L₂ : ℝ) := by
    have := Nat.lt_floor_add_one (c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ)); linarith
  have hL1_le_X1_div10 : 10 * L₁ ≤ X₁ := by
    have h1 : (L₁ : ℝ) ≤ (X₁ : ℝ) / 10 := by
      have : c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) ≤ 1 * (X₁ : ℝ) / 10 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁1_le_one hX1r_pos.le)
          (by norm_num) (by linarith [hlg_ge_quarter.1, hbr_ge_1000])
      linarith [hL1_ub]
    exact_mod_cast (by linarith : (10 * L₁ : ℝ) ≤ (X₁ : ℝ))
  have hL2_le_X2_div10 : 10 * L₂ ≤ X₂ := by
    have h1 : (L₂ : ℝ) ≤ (X₂ : ℝ) / 10 := by
      have : c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ) ≤ 1 * (X₂ : ℝ) / 10 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁L2_le_one hX2r_pos.le)
          (by norm_num) (by linarith [hlg_ge_quarter.2, hbr_ge_1000])
      linarith [hL2_ub]
    exact_mod_cast (by linarith : (10 * L₂ : ℝ) ≤ (X₂ : ℝ))
  have hL1_ge_1e6b : 1000000 * (b + 1) ≤ L₁ := by
    have hnat : 2000000 * C * (b + 1) ^ 2 ≤ X₁ := by
      have : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos b)
      nlinarith only [this, hX₁_ge_b4, Nat.zero_le (C * (b + 1) ^ 2)]
    have hreal : (1000000 * (b + 1) : ℝ) ≤ (X₁ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hr : (2000000 * (C : ℝ) * ((b : ℝ) + 1) ^ 2) ≤ (X₁ : ℝ) := by exact_mod_cast hnat
      linarith
    exact_mod_cast le_trans hreal hL1_lb
  have hL₁_1e6 : 1000000 ≤ L₁ := by omega
  have hL₁_b : 20 * b ≤ L₁ := by omega
  have hH₁_10000 : 10000 ≤ H₁' := by dsimp [H₁']; omega
  have hlogH : 100 * (Nat.log 2 (X₁ + L₁) + 2) ≤ H₁' := by
    have h1 : Nat.log 2 (X₁ + L₁) ≤ b + 1 := by
      have h2 : X₁ + L₁ ≤ 2 * n := by
        have : X₁ ≤ n := le_trans (Nat.le_mul_of_pos_right X₁ hX2_pos) hX₁X₂_le_n
        omega
      have h3 := Nat.log_mono_right (b := 2) h2
      have hbase : Nat.log 2 (2 * n) = b + 1 := by
        dsimp [b]; rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
      rwa [hbase] at h3
    dsimp [H₁']; omega
  have hlogL : 100 * (Nat.log 2 (X₁ + L₁) + 2) ≤ L₁ := hlogH
  have hH₁_le_XL : H₁' ≤ X₁ + L₁ := by dsimp [H₁']; omega
  -- Sub-rectangle containment
  let B₁_box : Finset (ℕ × ℕ) := Ico X₁ (X₁ + L₁) ×ˢ Ico Y₁ (Y₁ + H₁')
  let B₂_box : Finset (ℕ × ℕ) := Ico X₂ (X₂ + L₂) ×ˢ Ico Y₂ (Y₂ + H₂')
  have hrect1_sub : B₁_box ⊆ box₁ := by
    intro ⟨a, y⟩ hp
    have ⟨ha, hy⟩ := Finset.mem_product.mp hp
    have ⟨ha_ge, ha_lt⟩ := Finset.mem_Ico.mp ha
    have ⟨hy_ge, hy_lt⟩ := Finset.mem_Ico.mp hy
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha_ge, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨y, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
    · exact le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast ha_lt.le) (by linarith))) hy_ge
    · have hgap : (Y₁ : ℝ) + (H₁' : ℝ) ≤ (⌊s₁ * (a : ℝ)⌋₊ : ℝ) + (H₁_band : ℝ) := by
        have hY1_le : (Y₁ : ℝ) ≤ s₁ * ((X₁ : ℝ) + (L₁ : ℝ)) := by
          exact le_trans (Nat.floor_le (by positivity)) (by simp [Nat.cast_add])
        have hYa_gt : s₁ * (X₁ : ℝ) - 1 < (⌊s₁ * (a : ℝ)⌋₊ : ℝ) := by
          have h1 := Nat.lt_floor_add_one (s₁ * (a : ℝ))
          have h2 : s₁ * (X₁ : ℝ) ≤ s₁ * (a : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha_ge) (by linarith)
          linarith
        have hHb_gt : c₁ * (X₁ : ℝ) / (lg₁ : ℝ) - 1 < (H₁_band : ℝ) := by
          have h1 := Nat.lt_floor_add_one (c₁ * (X₁ : ℝ) / (lg₁ : ℝ))
          have h2 : (⌊c₁ * (X₁ : ℝ) / (lg₁ : ℝ)⌋₊ : ℝ) ≤ (H₁_band : ℝ) := by exact_mod_cast le_max_right _ _
          linarith
        have hsum : s₁ * (L₁ : ℝ) + (H₁' : ℝ) ≤ (c₁ / 2) * (X₁ : ℝ) / (lg₁ : ℝ) := by
          have hL : (H₁' : ℝ) = (L₁ : ℝ) := rfl
          have hcoeff : (s₁ + 1) * c₁_1 ≤ c₁ / 2 := by
            have h1 : s₁ + 1 ≤ α + 3 := by linarith [hs1_le_a2]
            have h2 : (α + 3) * c₁_1 ≤ c₁_L2 / 64 := by dsimp [c₁_1]; field_simp; linarith
            exact le_trans (mul_le_mul_of_nonneg_right h1 hc₁1_pos.le) (le_trans h2 (by linarith [hc₁L2_le_c₁]))
          calc s₁ * (L₁ : ℝ) + (H₁' : ℝ) = (s₁ + 1) * (L₁ : ℝ) := by rw [hL]; ring
            _ ≤ (s₁ + 1) * (c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ)) := mul_le_mul_of_nonneg_left hL1_ub (by linarith)
            _ = ((s₁ + 1) * c₁_1) * (X₁ : ℝ) / (lg₁ : ℝ) := by ring
            _ ≤ (c₁ / 2) * (X₁ : ℝ) / (lg₁ : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hX1r_pos.le) hlg1r_pos.le
        have hbig : 4 ≤ c₁ * (X₁ : ℝ) / (lg₁ : ℝ) := by
          have h1 : (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) ≤ c₁ * (X₁ : ℝ) / (lg₁ : ℝ) := by
            have := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁_lb hX1r_pos.le)
              hlg1r_pos (by exact_mod_cast hlg₁_le : (lg₁ : ℝ) ≤ (b : ℝ) + 1)
            have heq : (1 / (C : ℝ)) * (X₁ : ℝ) / ((b : ℝ) + 1) = (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by field_simp
            linarith only [this, heq]
          have h2 : 4 ≤ (X₁ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by
            rw [le_div_iff₀ (by positivity)]
            have h4X : 4 * C * (b + 1) ≤ X₁ := by
              have : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos b)
              nlinarith only [this, hX₁_ge_b4, Nat.zero_le (C * (b + 1))]
            rw [← mul_assoc]; exact_mod_cast h4X
          linarith only [h1, h2]
        have heq_c : (c₁ / 2) * (X₁ : ℝ) / (lg₁ : ℝ) = (c₁ * (X₁ : ℝ) / (lg₁ : ℝ)) / 2 := by ring
        linarith only [hY1_le, hYa_gt, hHb_gt, hsum, hbig, heq_c]
      exact lt_of_lt_of_le hy_lt (by exact_mod_cast hgap)
  have hrect2_sub : B₂_box ⊆ box₂ := by
    intro ⟨a, y⟩ hp
    have ⟨ha, hy⟩ := Finset.mem_product.mp hp
    have ⟨ha_ge, ha_lt⟩ := Finset.mem_Ico.mp ha
    have ⟨hy_ge, hy_lt⟩ := Finset.mem_Ico.mp hy
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha_ge, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨y, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
    · exact le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast ha_lt.le) (by linarith))) hy_ge
    · have hgap : (Y₂ : ℝ) + (H₂' : ℝ) ≤ (⌊s₂ * (a : ℝ)⌋₊ : ℝ) + (H₂_band : ℝ) := by
        have hY2_le : (Y₂ : ℝ) ≤ s₂ * ((X₂ : ℝ) + (L₂ : ℝ)) := by
          exact le_trans (Nat.floor_le (by positivity)) (by simp [Nat.cast_add])
        have hYa_gt : s₂ * (X₂ : ℝ) - 1 < (⌊s₂ * (a : ℝ)⌋₊ : ℝ) := by
          have h1 := Nat.lt_floor_add_one (s₂ * (a : ℝ))
          have h2 : s₂ * (X₂ : ℝ) ≤ s₂ * (a : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha_ge) (by linarith)
          linarith
        have hHb_gt : c₁ * (X₂ : ℝ) / (lg₂ : ℝ) - 1 < (H₂_band : ℝ) := by
          have h1 := Nat.lt_floor_add_one (c₁ * (X₂ : ℝ) / (lg₂ : ℝ))
          have h2 : (⌊c₁ * (X₂ : ℝ) / (lg₂ : ℝ)⌋₊ : ℝ) ≤ (H₂_band : ℝ) := by exact_mod_cast le_max_right _ _
          linarith
        have hsum : s₂ * (L₂ : ℝ) + (H₂' : ℝ) ≤ (c₁ / 2) * (X₂ : ℝ) / (lg₂ : ℝ) := by
          have h1 : s₂ * (L₂ : ℝ) ≤ (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) := by
            calc s₂ * (L₂ : ℝ) ≤ (α + 2) * (c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ)) :=
                  mul_le_mul hs2_le_a2 hL2_ub (by positivity) (by linarith)
              _ = ((α + 2) * c₁_L2) * (X₂ : ℝ) / (lg₂ : ℝ) := by ring
              _ ≤ (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_c₁L2 hX2r_pos.le) hlg2r_pos.le
          have h2 : (H₂' : ℝ) ≤ (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) := by
            have : c₁_H2 ≤ c₁ / 4 := by dsimp [c₁_H2]; linarith [hc₁L2_le_c₁]
            calc (H₂' : ℝ) ≤ c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ) := hH2'_ub
              _ ≤ (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hX2r_pos.le) hlg2r_pos.le
          have heq_half : (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) + (c₁ / 4) * (X₂ : ℝ) / (lg₂ : ℝ) =
              (c₁ / 2) * (X₂ : ℝ) / (lg₂ : ℝ) := by ring
          linarith only [h1, h2, heq_half]
        have hbig : 4 ≤ c₁ * (X₂ : ℝ) / (lg₂ : ℝ) := by
          have h1 : (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) ≤ c₁ * (X₂ : ℝ) / (lg₂ : ℝ) := by
            have := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁_lb hX2r_pos.le)
              hlg2r_pos (by exact_mod_cast hlg₂_le : (lg₂ : ℝ) ≤ (b : ℝ) + 1)
            have heq : (1 / (C : ℝ)) * (X₂ : ℝ) / ((b : ℝ) + 1) = (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by field_simp
            linarith only [this, heq]
          have h2 : 4 ≤ (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by
            rw [le_div_iff₀ (by positivity)]
            have h4X2 : 4 * C * (b + 1) ≤ X₂ := by
              have : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos b)
              have hX : 4 * C * (b + 1) ≤ X₁ := by nlinarith only [this, hX₁_ge_b4, Nat.zero_le (C * (b + 1))]
              exact le_trans hX hX₂_ge_X1
            rw [← mul_assoc]; exact_mod_cast h4X2
          linarith only [h1, h2]
        have heq_c : (c₁ / 2) * (X₂ : ℝ) / (lg₂ : ℝ) = (c₁ * (X₂ : ℝ) / (lg₂ : ℝ)) / 2 := by ring
        linarith only [hY2_le, hYa_gt, hHb_gt, hsum, hbig, heq_c]
      exact lt_of_lt_of_le hy_lt (by exact_mod_cast hgap)
  -- Window inequalities: hwin_lo and hwin_hi
  have hlg2_le_3lg1 : (lg₂ : ℝ) ≤ 3 * (lg₁ : ℝ) := by
    have h1 := (abs_le.mp hlg_dev.1).1
    have h2 := (abs_le.mp hlg_dev.2).2
    have hC2 : (20000 : ℝ) * (C : ℝ) ^ 2 ≥ 8 := by nlinarith only [hCr_ge_1000]
    have hdev : (b : ℝ) / (20000 * (C : ℝ) ^ 2) ≤ (b : ℝ) / 8 :=
      div_le_div_of_nonneg_left hbr_pos.le (by norm_num) hC2
    linarith only [h1, h2, hdev, hbr_pos]
  have hwin_lo : (X₁ + L₁ + Y₁ + H₁') * X₂ + (X₁ + L₁) * (Y₂ + H₂') ≤ n := by
    have hreal : ((X₁ : ℝ) + (L₁ : ℝ) + (Y₁ : ℝ) + (H₁' : ℝ)) * (X₂ : ℝ) +
        ((X₁ : ℝ) + (L₁ : ℝ)) * ((Y₂ : ℝ) + (H₂' : ℝ)) ≤ D_est * ((X₁ : ℝ) * (X₂ : ℝ)) := by
      let δ₁ : ℝ := c₁_1 / (lg₁ : ℝ)
      have hδ1_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
      have hδ2_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
      have hδ1_le : (2 + s₁ + s₂) * δ₁ ≤ δ₂ / 10 := by
        have h1 : 2 + s₁ + s₂ ≤ 2 * (α + 3) := by linarith only [hs1_le_a2, hs2_le_a2]
        have h2 : δ₁ ≤ 3 * c₁_1 / (lg₂ : ℝ) := by
          dsimp [δ₁]
          rw [div_le_div_iff₀ hlg1r_pos hlg2r_pos]
          nlinarith only [hlg2_le_3lg1, hc₁1_pos]
        have h3 : (2 * (α + 3)) * (3 * c₁_1 / (lg₂ : ℝ)) = 6 / 64 * δ₂ := by
          dsimp [c₁_1, δ₂]; field_simp; ring
        have h4 : (2 + s₁ + s₂) * δ₁ ≤ (2 * (α + 3)) * (3 * c₁_1 / (lg₂ : ℝ)) :=
          mul_le_mul h1 h2 hδ1_pos.le (by linarith only [hα])
        linarith only [h3, h4, hδ2_pos]
      have hL1_d : (L₁ : ℝ) ≤ δ₁ * (X₁ : ℝ) := by
        dsimp [δ₁]; linarith only [hL1_ub, show c₁_1 * (X₁ : ℝ) / (lg₁ : ℝ) = (c₁_1 / (lg₁ : ℝ)) * (X₁ : ℝ) by ring]
      have hH1_d : (H₁' : ℝ) ≤ δ₁ * (X₁ : ℝ) := hL1_d
      have hL2_d : (L₂ : ℝ) ≤ δ₂ * (X₂ : ℝ) := by
        dsimp [δ₂]; linarith only [hL2_ub, show c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ) = (c₁_L2 / (lg₂ : ℝ)) * (X₂ : ℝ) by ring]
      have hH2_d : (H₂' : ℝ) ≤ (δ₂ / 16) * (X₂ : ℝ) := by
        dsimp [δ₂, c₁_H2] at *
        have heq : (c₁_L2 / 16) * (X₂ : ℝ) / (lg₂ : ℝ) = (c₁_L2 / (lg₂ : ℝ) / 16) * (X₂ : ℝ) := by ring
        linarith only [hH2'_ub, heq]
      have hY1_d : (Y₁ : ℝ) ≤ s₁ * (1 + δ₁) * (X₁ : ℝ) := by
        have h1 : (Y₁ : ℝ) ≤ s₁ * ((X₁ : ℝ) + (L₁ : ℝ)) := by
          exact le_trans (Nat.floor_le (by positivity)) (by simp [Nat.cast_add])
        nlinarith only [h1, hL1_d, hs1_ge_a, hα]
      have hY2_d : (Y₂ : ℝ) ≤ s₂ * (1 + δ₂) * (X₂ : ℝ) := by
        have h1 : (Y₂ : ℝ) ≤ s₂ * ((X₂ : ℝ) + (L₂ : ℝ)) := by
          exact le_trans (Nat.floor_le (by positivity)) (by simp [Nat.cast_add])
        nlinarith only [h1, hL2_d, hs2_ge_a, hα]
      have hfactor : (1 + δ₁ + s₁ * (1 + δ₁) + δ₁) + (1 + δ₁) * (s₂ * (1 + δ₂) + δ₂ / 16) ≤ D_est := by
        have hexp : (1 + δ₁ + s₁ * (1 + δ₁) + δ₁) + (1 + δ₁) * (s₂ * (1 + δ₂) + δ₂ / 16) =
            (1 + s₁ + s₂) + (2 + s₁ + s₂) * δ₁ + (s₂ + 1 / 16) * δ₂ + (s₂ + 1 / 16) * δ₂ * δ₁ := by ring
        rw [hexp]
        have hcross : (s₂ + 1 / 16) * δ₂ * δ₁ ≤ (1 / 16) * δ₂ := by
          have h1 : (s₂ + 1 / 16) * δ₁ ≤ (2 + s₁ + s₂) * δ₁ := by nlinarith only [hs1_ge_a, hα, hδ1_pos]
          have hδ2_le1 : δ₂ ≤ 1 / 100 := by linarith only [(abs_le.mp hδ2_err_100).2, hδ_est_le]
          have h2 : (s₂ + 1 / 16) * δ₁ ≤ 1 / 16 := by linarith only [h1, hδ1_le, hδ2_le1]
          nlinarith only [h2, hδ2_pos]
        have hs_sum : s₁ + s₂ ≤ 2 * s_est + δ_est / 250 := by
          linarith only [(abs_le.mp hs1_close).2, (abs_le.mp hs2_close).2]
        have hs2δ2 : s₂ * δ₂ ≤ s_est * δ_est + δ_est / 2500 + (δ_est / 500) * δ₂ := by
          have h1 : s₂ ≤ s_est + δ_est / 500 := by linarith only [(abs_le.mp hs2_close).2]
          have h2 : δ₂ ≤ δ_est + |δ₂ - δ_est| := by linarith only [le_abs_self (δ₂ - δ_est)]
          have h3 : s_est * δ₂ ≤ s_est * δ_est + s_est * |δ₂ - δ_est| := by nlinarith only [h2, hs_est_pos]
          nlinarith only [h1, h3, hs_mul_δ_err, hδ2_pos]
        have hδ2_ub : δ₂ ≤ (101 / 100) * δ_est := by linarith only [(abs_le.mp hδ2_err_100).2]
        have hδ2_small : δ₂ ≤ 1 / 100 := by linarith only [hδ2_ub, hδ_est_le]
        have hprod_tiny : (δ_est / 500) * δ₂ ≤ δ_est / 50000 := by nlinarith only [hδ2_small, hδ_est_pos]
        dsimp [D_est]; linarith only [hδ1_le, hcross, hs_sum, hs2δ2, hδ2_ub, hprod_tiny, hδ_est_pos]
      have hlhs : ((X₁ : ℝ) + (L₁ : ℝ) + (Y₁ : ℝ) + (H₁' : ℝ)) * (X₂ : ℝ) +
          ((X₁ : ℝ) + (L₁ : ℝ)) * ((Y₂ : ℝ) + (H₂' : ℝ)) ≤
          ((1 + δ₁ + s₁ * (1 + δ₁) + δ₁) + (1 + δ₁) * (s₂ * (1 + δ₂) + δ₂ / 16)) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
        have hA : ((X₁ : ℝ) + (L₁ : ℝ) + (Y₁ : ℝ) + (H₁' : ℝ)) * (X₂ : ℝ) ≤
            (1 + δ₁ + s₁ * (1 + δ₁) + δ₁) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
          nlinarith only [hL1_d, hH1_d, hY1_d, hX2r_pos]
        have hB : ((X₁ : ℝ) + (L₁ : ℝ)) * ((Y₂ : ℝ) + (H₂' : ℝ)) ≤
            ((1 + δ₁) * (X₁ : ℝ)) * ((s₂ * (1 + δ₂) + δ₂ / 16) * (X₂ : ℝ)) :=
          mul_le_mul (by linarith only [hL1_d]) (by linarith only [hY2_d, hH2_d]) (by positivity) (by positivity)
        linarith only [hA, hB]
      exact le_trans hlhs (mul_le_mul_of_nonneg_right hfactor (mul_nonneg hX1r_pos.le hX2r_pos.le))
    have hnr : D_est * ((X₁ : ℝ) * (X₂ : ℝ)) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hratio_le (mul_nonneg hX1r_pos.le hX2r_pos.le)
      rwa [div_mul_cancel₀ _ (mul_pos hX1r_pos hX2r_pos).ne'] at this
    exact_mod_cast le_trans hreal hnr
  have hwin_hi : n < (X₁ + Y₁) * (X₂ + L₂) + X₁ * Y₂ := by
    have hreal : (D_est + δ_est / 1000) * ((X₁ : ℝ) * (X₂ : ℝ)) <
        ((X₁ : ℝ) + (Y₁ : ℝ)) * ((X₂ : ℝ) + (L₂ : ℝ)) + (X₁ : ℝ) * (Y₂ : ℝ) := by
      have hδ2_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
      have hY1_lb : s₁ * (X₁ : ℝ) - 1 < (Y₁ : ℝ) := by
        have h1 := Nat.lt_floor_add_one (s₁ * ((X₁ + L₁ : ℕ) : ℝ))
        have h2 : s₁ * (X₁ : ℝ) ≤ s₁ * ((X₁ + L₁ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right X₁ L₁) (by linarith)
        linarith
      have hL2_d : δ₂ * (X₂ : ℝ) - 1 < (L₂ : ℝ) := by
        dsimp [δ₂]; linarith [hL2_lb, show c₁_L2 * (X₂ : ℝ) / (lg₂ : ℝ) = (c₁_L2 / (lg₂ : ℝ)) * (X₂ : ℝ) by ring]
      have hY2_lb : s₂ * (1 + δ₂) * (X₂ : ℝ) - (s₂ + 1) < (Y₂ : ℝ) := by
        have h1 := Nat.lt_floor_add_one (s₂ * ((X₂ + L₂ : ℕ) : ℝ))
        have h2 : (X₂ : ℝ) + (δ₂ * (X₂ : ℝ) - 1) ≤ ((X₂ + L₂ : ℕ) : ℝ) := by push_cast; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ s₂ by linarith)
        linarith
      have hinvX1 : 1 / (X₁ : ℝ) ≤ δ_est / 10000 := by
        rw [div_le_iff₀ hX1r_pos]
        have hδ_lb : 1 / ((C : ℝ) * (b : ℝ)) ≤ δ_est := by
          dsimp [δ_est]
          have h1 : 1 / ((C : ℝ) * (b : ℝ)) = (1 / (C : ℝ)) / (b : ℝ) := by ring
          rw [h1]; exact div_le_div_of_nonneg_right (by linarith [hc₁L2_lb]) hbr_pos.le
        have hXbig : 10000 * (C : ℝ) * (b : ℝ) ≤ (X₁ : ℝ) := by
          have : 10000 * C * b ≤ (b + 1) ^ 4 * 100000000 * C := by
            have : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos b)
            nlinarith only [this, Nat.zero_le (C * b)]
          exact_mod_cast le_trans this hX₁_ge_b4
        have : 1 ≤ (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) := by
          have hp : (0 : ℝ) < (C : ℝ) * (b : ℝ) := by positivity
          rw [show (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) = (X₁ : ℝ) / (10000 * (C : ℝ) * (b : ℝ)) by ring,
              le_div_iff₀ (by positivity)]
          linarith
        nlinarith only [this, hδ_lb, hX1r_pos]
      have hinvX2 : (s₂ + 2) / (X₂ : ℝ) ≤ δ_est / 10000 := by
        have h1 : s₂ + 2 ≤ 3 * (C : ℝ) := by linarith [hs2_le_a2, hα_le_C, hCr_ge_1000]
        have h2 : 3 * (C : ℝ) / (X₁ : ℝ) ≤ δ_est / 10000 := by
          rw [div_le_iff₀ hX1r_pos]
          have hδ_lb : 1 / ((C : ℝ) * (b : ℝ)) ≤ δ_est := by
            dsimp [δ_est]
            rw [show 1 / ((C : ℝ) * (b : ℝ)) = (1 / (C : ℝ)) / (b : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith [hc₁L2_lb]) hbr_pos.le
          have hXbig : 30000 * (C : ℝ) ^ 2 * (b : ℝ) ≤ (X₁ : ℝ) := by
            have : C ≤ b + 1 := by omega
            have hnat : 30000 * C ^ 2 * b ≤ (b + 1) ^ 4 * 100000000 * C := by
              calc 30000 * C ^ 2 * b = 30000 * (C * b) * C := by ring
                _ ≤ 30000 * ((b + 1) * (b + 1)) * C :=
                    Nat.mul_le_mul_right C (Nat.mul_le_mul_left 30000 (Nat.mul_le_mul ‹C ≤ b + 1› (Nat.le_succ b)))
                _ ≤ 100000000 * ((b + 1) ^ 4) * C := by
                    have hsq : (b + 1) * (b + 1) ≤ (b + 1) ^ 4 := by
                      calc (b + 1) * (b + 1) = (b + 1) ^ 2 := (pow_two _).symm
                        _ ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos b) (by decide)
                    exact Nat.mul_le_mul_right C (Nat.mul_le_mul (by decide) hsq)
                _ = (b + 1) ^ 4 * 100000000 * C := by ring
            exact_mod_cast le_trans hnat hX₁_ge_b4
          have : 3 * (C : ℝ) ≤ (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) := by
            rw [show (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) = (X₁ : ℝ) / (10000 * (C : ℝ) * (b : ℝ)) by ring,
                le_div_iff₀ (by positivity)]
            linarith
          nlinarith only [this, hδ_lb, hX1r_pos]
        calc (s₂ + 2) / (X₂ : ℝ) ≤ 3 * (C : ℝ) / (X₂ : ℝ) := div_le_div_of_nonneg_right h1 hX2r_pos.le
          _ ≤ 3 * (C : ℝ) / (X₁ : ℝ) := div_le_div_of_nonneg_left (by positivity) hX1r_pos (by exact_mod_cast hX₂_ge_X1)
          _ ≤ δ_est / 10000 := h2
      have hX2_err : (1 + s₁) * (X₁ : ℝ) + (1 + δ₂) * (X₂ : ℝ) + (s₂ + 1) * (X₁ : ℝ) ≤
          (δ_est / 100) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
        have hA : (s₁ + s₂ + 2) / (X₂ : ℝ) ≤ 3 * (δ_est / 10000) := by
          have : s₁ ≤ 2 * (C : ℝ) := by linarith [hs1_le_a2, hα_le_C, hCr_ge_1000]
          have : s₂ ≤ 2 * (C : ℝ) := by linarith [hs2_le_a2, hα_le_C, hCr_ge_1000]
          have : s₁ + s₂ + 2 ≤ 2 * (s₂ + 2) + 2 * (C : ℝ) := by
            have : s₁ ≤ s₂ + δ_est / 250 := by linarith [(abs_le.mp hs1_close).2, (abs_le.mp hs2_close).1]
            linarith [hδ_est_le, hs2_ge_a, hCr_ge_1000]
          calc (s₁ + s₂ + 2) / (X₂ : ℝ) ≤ 2 * ((s₂ + 2) / (X₂ : ℝ)) + 2 * (C : ℝ) / (X₂ : ℝ) := by
                rw [show 2 * ((s₂ + 2) / (X₂ : ℝ)) + 2 * (C : ℝ) / (X₂ : ℝ) = (2 * (s₂ + 2) + 2 * (C : ℝ)) / (X₂ : ℝ) by ring]
                exact div_le_div_of_nonneg_right this hX2r_pos.le
            _ ≤ 2 * (δ_est / 10000) + (δ_est / 10000) := by
                have hC2 : 2 * (C : ℝ) / (X₂ : ℝ) ≤ δ_est / 10000 := by
                  calc 2 * (C : ℝ) / (X₂ : ℝ) ≤ 3 * (C : ℝ) / (X₂ : ℝ) := div_le_div_of_nonneg_right (by linarith) hX2r_pos.le
                    _ ≤ 3 * (C : ℝ) / (X₁ : ℝ) := div_le_div_of_nonneg_left (by positivity) hX1r_pos (by exact_mod_cast hX₂_ge_X1)
                    _ ≤ δ_est / 10000 := by
                        rw [div_le_iff₀ hX1r_pos]
                        have hδ_lb : 1 / ((C : ℝ) * (b : ℝ)) ≤ δ_est := by
                          dsimp [δ_est]
                          rw [show 1 / ((C : ℝ) * (b : ℝ)) = (1 / (C : ℝ)) / (b : ℝ) by ring]
                          exact div_le_div_of_nonneg_right (by linarith [hc₁L2_lb]) hbr_pos.le
                        have hXbig : 30000 * (C : ℝ) ^ 2 * (b : ℝ) ≤ (X₁ : ℝ) := by
                          have : C ≤ b + 1 := by omega
                          have hnat : 30000 * C ^ 2 * b ≤ (b + 1) ^ 4 * 100000000 * C := by
                            calc 30000 * C ^ 2 * b = 30000 * (C * b) * C := by ring
                              _ ≤ 30000 * ((b + 1) * (b + 1)) * C :=
                                  Nat.mul_le_mul_right C (Nat.mul_le_mul_left 30000 (Nat.mul_le_mul ‹C ≤ b + 1› (Nat.le_succ b)))
                              _ ≤ 100000000 * ((b + 1) ^ 4) * C := by
                                  have hsq : (b + 1) * (b + 1) ≤ (b + 1) ^ 4 := by
                                    calc (b + 1) * (b + 1) = (b + 1) ^ 2 := (pow_two _).symm
                                      _ ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos b) (by decide)
                                  exact Nat.mul_le_mul_right C (Nat.mul_le_mul (by decide) hsq)
                              _ = (b + 1) ^ 4 * 100000000 * C := by ring
                          exact_mod_cast le_trans hnat hX₁_ge_b4
                        have : 3 * (C : ℝ) ≤ (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) := by
                          rw [show (1 / ((C : ℝ) * (b : ℝ))) * ((X₁ : ℝ) / 10000) = (X₁ : ℝ) / (10000 * (C : ℝ) * (b : ℝ)) by ring,
                              le_div_iff₀ (by positivity)]
                          linarith
                        nlinarith only [this, hδ_lb, hX1r_pos]
                linarith [hinvX2, hC2]
            _ = 3 * (δ_est / 10000) := by ring
        have hB : (1 + δ₂) / (X₁ : ℝ) ≤ 2 * (δ_est / 10000) := by
          have h12 : 1 + δ₂ ≤ 2 := by linarith only [(abs_le.mp hδ2_err_100).2, hδ_est_le]
          calc (1 + δ₂) / (X₁ : ℝ) ≤ 2 * (1 / (X₁ : ℝ)) := by
                rw [show 2 * (1 / (X₁ : ℝ)) = 2 / (X₁ : ℝ) by ring]
                exact div_le_div_of_nonneg_right h12 hX1r_pos.le
            _ ≤ 2 * (δ_est / 10000) := by linarith only [hinvX1]
        have hA' : (s₁ + s₂ + 2) * (X₁ : ℝ) ≤ (3 * (δ_est / 10000)) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
          rw [div_le_iff₀ hX2r_pos] at hA; nlinarith only [hA, hX1r_pos]
        have hB' : (1 + δ₂) * (X₂ : ℝ) ≤ (2 * (δ_est / 10000)) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
          rw [div_le_iff₀ hX1r_pos] at hB; nlinarith only [hB, hX2r_pos]
        have hprod_nn : 0 ≤ δ_est * ((X₁ : ℝ) * (X₂ : ℝ)) := mul_nonneg hδ_est_pos.le (mul_nonneg hX1r_pos.le hX2r_pos.le)
        linarith only [hA', hB', hprod_nn]
      have hlhs_lb : ((1 + s₁) * (1 + δ₂) + s₂ * (1 + δ₂)) * ((X₁ : ℝ) * (X₂ : ℝ)) -
          ((1 + s₁) * (X₁ : ℝ) + (1 + δ₂) * (X₂ : ℝ) + (s₂ + 1) * (X₁ : ℝ)) <
          ((X₁ : ℝ) + (Y₁ : ℝ)) * ((X₂ : ℝ) + (L₂ : ℝ)) + (X₁ : ℝ) * (Y₂ : ℝ) := by
        have hA : ((1 + s₁) * (X₁ : ℝ) - 1) * ((1 + δ₂) * (X₂ : ℝ) - 1) ≤
            ((X₁ : ℝ) + (Y₁ : ℝ)) * ((X₂ : ℝ) + (L₂ : ℝ)) :=
          mul_le_mul (by linarith only [hY1_lb]) (by linarith only [hL2_d]) (by
            have : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hX2_pos
            nlinarith only [this, hδ2_pos]) (by positivity)
        have hB : (X₁ : ℝ) * (s₂ * (1 + δ₂) * (X₂ : ℝ) - (s₂ + 1)) < (X₁ : ℝ) * (Y₂ : ℝ) :=
          mul_lt_mul_of_pos_left hY2_lb hX1r_pos
        nlinarith only [hA, hB, hX1r_pos, hX2r_pos, hδ2_pos, hs1_ge_a, hs2_ge_a, hα]
      have hs_sum_lb : 2 * s_est - δ_est / 250 ≤ s₁ + s₂ := by
        linarith only [(abs_le.mp hs1_close).1, (abs_le.mp hs2_close).1]
      have hs2δ2_lb : s_est * δ_est - δ_est / 2500 - (δ_est / 500) * δ₂ ≤ s₂ * δ₂ := by
        have h1 : s_est - δ_est / 500 ≤ s₂ := by linarith only [(abs_le.mp hs2_close).1]
        have h2 : δ_est - |δ₂ - δ_est| ≤ δ₂ := by linarith only [neg_abs_le (δ₂ - δ_est)]
        have h3 : s_est * δ_est - s_est * |δ₂ - δ_est| ≤ s_est * δ₂ := by nlinarith only [h2, hs_est_pos]
        nlinarith only [h1, h3, hs_mul_δ_err, hδ2_pos]
      have hδ2_lb : (99 / 100) * δ_est ≤ δ₂ := by linarith only [(abs_le.mp hδ2_err_100).1]
      have hδ2_ub : δ₂ ≤ (101 / 100) * δ_est := by linarith only [(abs_le.mp hδ2_err_100).2]
      have hfactor : D_est + δ_est / 1000 + δ_est / 100 ≤ (1 + s₁) * (1 + δ₂) + s₂ * (1 + δ₂) := by
        have hexp : (1 + s₁) * (1 + δ₂) + s₂ * (1 + δ₂) = (1 + s₁ + s₂) + (1 + s₁) * δ₂ + s₂ * δ₂ := by ring
        rw [hexp]
        have h1s1 : δ₂ ≤ (1 + s₁) * δ₂ := by nlinarith only [hs1_ge_a, hα, hδ2_pos]
        have hprod_tiny : (δ_est / 500) * δ₂ ≤ δ_est / 50000 := by
          have hδ2_s : δ₂ ≤ 1 / 100 := by linarith only [hδ2_ub, hδ_est_le]
          nlinarith only [hδ2_s, hδ_est_pos]
        dsimp [D_est]
        linarith only [hs_sum_lb, hs2δ2_lb, hδ2_lb, hδ2_ub, hδ_est_pos, h1s1, hprod_tiny]
      have hmult := mul_le_mul_of_nonneg_right hfactor (mul_nonneg hX1r_pos.le hX2r_pos.le)
      linarith only [hlhs_lb, hX2_err, hmult]
    have hnr : (n : ℝ) ≤ (D_est + δ_est / 1000) * ((X₁ : ℝ) * (X₂ : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hratio_ge (mul_nonneg hX1r_pos.le hX2r_pos.le)
      rwa [div_mul_cancel₀ _ (mul_pos hX1r_pos hX2r_pos).ne'] at this
    exact_mod_cast lt_of_le_of_lt hnr hreal
  -- Parameters for Bonferroni (verbatim from R10.H3)
  let Y_pr := (b + 1) ^ 3
  let K_ap := 2 ^ (80 * U)
  let L_Y := Nat.log 2 Y_pr + 1
  let H_max := 4 * (Nat.log 2 L_Y + 1) + 1
  let m := 2 * (3 * H_max) + 1
  have hLY_le : L_Y ≤ 3 * q_b + 4 := by
    have hb1_le : b + 1 ≤ 2 ^ (q_b + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) b)
    have hY_lt : Y_pr < 2 ^ (3 * (q_b + 1) + 1) := by
      dsimp [Y_pr]
      calc (b + 1) ^ 3 ≤ (2 ^ (q_b + 1)) ^ 3 := Nat.pow_le_pow_left hb1_le 3
        _ = 2 ^ (3 * (q_b + 1)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (3 * (q_b + 1) + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have h1 := Nat.log_lt_of_lt_pow (by dsimp [Y_pr]; positivity : Y_pr ≠ 0) hY_lt
    dsimp [L_Y]; omega
  have hLY_ge : 3 * q_b ≤ L_Y := by
    have h1 : 2 ^ (3 * q_b) ≤ Y_pr := by
      dsimp [Y_pr]
      calc 2 ^ (3 * q_b) = (2 ^ q_b) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left (le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega)) 3
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by omega : 1 < 2)] at h2
    dsimp [L_Y]; omega
  have hlogLY_ge : Nat.log 2 q_b + 1 ≤ Nat.log 2 L_Y := by
    have h1 : 2 ^ (Nat.log 2 q_b + 1) ≤ L_Y := by
      calc 2 ^ (Nat.log 2 q_b + 1) = 2 * 2 ^ Nat.log 2 q_b := pow_succ' 2 _
        _ ≤ 2 * q_b := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
        _ ≤ L_Y := by omega
    have := Nat.log_mono_right (b := 2) h1
    rwa [Nat.log_pow (by omega : 1 < 2)] at this
  have hlogLY_le : Nat.log 2 L_Y ≤ Nat.log 2 (4 * q_b) :=
    Nat.log_mono_right (by omega)
  have hU_ge_qb : (q_b + 6) ^ 2 + 1 ≤ U := by
    have h1 : 2 ^ (q_b + 5) ≤ 32 * (b + 1) := by
      calc 2 ^ (q_b + 5) = 2 ^ q_b * 2 ^ 5 := pow_add 2 q_b 5
        _ = 32 * 2 ^ q_b := by rw [show (2 : ℕ) ^ 5 = 32 by decide]; ring
        _ ≤ 32 * (b + 1) := Nat.mul_le_mul_left 32 (le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega))
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by decide : 1 < 2)] at h2
    dsimp [U]
    have hsq : (q_b + 6) * (q_b + 6) ≤ (Nat.log 2 (32 * (b + 1)) + 1) * (Nat.log 2 (32 * (b + 1)) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two, ← pow_two] at hsq
    omega
  have hm_hi : m + 1 ≤ 3 * q_b + 2 := by
    have := four_log_add_13_le_half q_b hqb_ge
    dsimp [m, H_max]; omega
  have hdenom_le : (4 : ℝ) * (2 ^ 16 : ℝ) * (L_Y + 1 : ℝ) ^ 12 ≤ (2 : ℝ) ^ (12 * Nat.log 2 q_b + 66) := by
    have hL1 : L_Y + 1 ≤ 2 ^ (Nat.log 2 q_b + 4) := by
      have h1 : q_b < 2 ^ (Nat.log 2 q_b + 1) := Nat.lt_pow_succ_log_self (by decide) q_b
      have h2 : 2 ^ (Nat.log 2 q_b + 4) = 8 * 2 ^ (Nat.log 2 q_b + 1) := by
        rw [show Nat.log 2 q_b + 4 = (Nat.log 2 q_b + 1) + 3 by ring, pow_add,
            show (2 : ℕ) ^ 3 = 8 by decide]; ring
      calc L_Y + 1 ≤ 3 * q_b + 5 := by omega
        _ ≤ 8 * q_b := by omega
        _ ≤ 8 * 2 ^ (Nat.log 2 q_b + 1) := Nat.mul_le_mul_left 8 h1.le
        _ = 2 ^ (Nat.log 2 q_b + 4) := h2.symm
    have hnat : 4 * 2 ^ 16 * (L_Y + 1) ^ 12 ≤ 2 ^ (12 * Nat.log 2 q_b + 66) := by
      calc 4 * 2 ^ 16 * (L_Y + 1) ^ 12
          ≤ 2 ^ 18 * (2 ^ (Nat.log 2 q_b + 4)) ^ 12 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hL1 12)
        _ = 2 ^ (12 * Nat.log 2 q_b + 66) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have htail_small : (2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
      (1 : ℝ) / (2 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) := by
    have hm_ge : 12 * Nat.log 2 q_b + 66 ≤ m := by
      have hlg : 7 ≤ Nat.log 2 q_b := by
        have := Nat.log_mono_right (b := 2) (show 2 ^ 7 ≤ q_b by omega)
        rwa [Nat.log_pow (by omega : 1 < 2)] at this
      dsimp [m, H_max]; omega
    have hpow : (2 : ℝ) * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12 ≤ (2 : ℝ) ^ m := by
      push_cast
      have h1 : (2 : ℝ) * (2 ^ 16 : ℝ) * (L_Y + 1 : ℝ) ^ 12 ≤ 4 * 2 ^ 16 * (L_Y + 1 : ℝ) ^ 12 := by
        have hnn : (0 : ℝ) ≤ (2 ^ 16 : ℝ) * (L_Y + 1 : ℝ) ^ 12 := by positivity
        linarith only [hnn]
      exact le_trans h1 (le_trans hdenom_le (pow_le_pow_right₀ (by norm_num) hm_ge))
    rw [show (2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) = (1 : ℝ) / (2 : ℝ) ^ m by
      rw [pow_succ, one_div_pow]; have h2p : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num); field_simp [h2p]]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hdenom_le_q : (4 : ℝ) * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12 ≤ (2 : ℝ) ^ (12 * q_b) := by
    have hlg : 7 ≤ Nat.log 2 q_b := by
      have h := Nat.log_mono_right (b := 2) (show 2 ^ 7 ≤ q_b by omega)
      rwa [Nat.log_pow (by decide : 1 < 2)] at h
    have hlg_le : 12 * Nat.log 2 q_b + 66 ≤ 12 * q_b := by
      have hl : 2 * Nat.log 2 q_b ≤ 2 ^ Nat.log 2 q_b := two_mul_le_two_pow_7 _ hlg
      have hp : 2 ^ Nat.log 2 q_b ≤ q_b := Nat.pow_log_le_self 2 (by omega)
      omega
    push_cast
    exact le_trans hdenom_le (pow_le_pow_right₀ (by norm_num) hlg_le)
  have hbig_small : (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ) + 1) <
      (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) := by
    have h1 : (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ)) ≤ (K_ap : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2 := by
      rw [show (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ)) = (K_ap : ℝ) * ((b : ℝ) / (Y_pr : ℝ)) by ring]
      rw [show (K_ap : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2 = (K_ap : ℝ) * (1 / ((b + 1 : ℕ) : ℝ) ^ 2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by dsimp [Y_pr]; positivity) (by positivity)]
      have hY : (Y_pr : ℝ) = ((b + 1 : ℕ) : ℝ) ^ 3 := by dsimp [Y_pr]; push_cast; rfl
      rw [hY]
      have hb_le : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ b
      calc (b : ℝ) * ((b + 1 : ℕ) : ℝ) ^ 2
          ≤ ((b + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)
        _ = 1 * ((b + 1 : ℕ) : ℝ) ^ 3 := by ring
    have hb2_gt : 2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) < ((b + 1 : ℕ) : ℝ) ^ 2 := by
      have hb_ge : (2 : ℝ) ^ q_b ≤ ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.pow_log_le_self 2 (by omega)) (Nat.le_succ b)
      have hsq : (2 : ℝ) ^ (2 * q_b) ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := by
        calc (2 : ℝ) ^ (2 * q_b) = ((2 : ℝ) ^ q_b) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hb_ge 2
      have h12 : 2 * (2 : ℝ) ^ (12 * Nat.log 2 q_b + 66) < (2 : ℝ) ^ (2 * q_b) := by
        have hlt : 12 * Nat.log 2 q_b + 67 < 2 * q_b := by
          have hl : 7 ≤ Nat.log 2 q_b := by
            have h := Nat.log_mono_right (b := 2) (show 2 ^ 7 ≤ q_b by omega)
            rwa [Nat.log_pow (by decide : 1 < 2)] at h
          have hlog_small : 12 * Nat.log 2 q_b < q_b :=
            lt_of_lt_of_le (twelve_mul_lt_two_pow_7 _ hl) (Nat.pow_log_le_self 2 (by omega))
          omega
        calc 2 * (2 : ℝ) ^ (12 * Nat.log 2 q_b + 66) = (2 : ℝ) ^ (12 * Nat.log 2 q_b + 67) := by
              rw [pow_succ']; ring
          _ < (2 : ℝ) ^ (2 * q_b) := pow_lt_pow_right₀ (by norm_num) hlt
      have hden' : 2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) ≤ 2 * (2 : ℝ) ^ (12 * Nat.log 2 q_b + 66) := by
        push_cast; linarith
      linarith
    have hK_pos_r : (0 : ℝ) < (K_ap : ℝ) := by
      dsimp [K_ap]; exact_mod_cast (pow_pos (by decide : 0 < 2) (80 * U))
    have hK_half1 : (K_ap : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2 <
        (K_ap : ℝ) / (2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12)) :=
      div_lt_div_of_pos_left hK_pos_r (by positivity) hb2_gt
    have hK_half2 : (b : ℝ) < (K_ap : ℝ) / (2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hnat : b * 2 ^ (12 * q_b + 1) < K_ap := by
        have hblt : b < 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
        have hexp : 13 * q_b + 2 ≤ 80 * U :=
          calc 13 * q_b + 2 ≤ 80 * (q_b + 6) := by omega
            _ ≤ 80 * ((q_b + 6) ^ 2 + 1) :=
                Nat.mul_le_mul_left 80 (le_trans (Nat.le_self_pow (by decide) _) (Nat.le_succ _))
            _ ≤ 80 * U := Nat.mul_le_mul_left 80 hU_ge_qb
        calc b * 2 ^ (12 * q_b + 1) < 2 ^ (q_b + 1) * 2 ^ (12 * q_b + 1) :=
              Nat.mul_lt_mul_of_pos_right hblt (pow_pos (by decide) _)
          _ = 2 ^ (13 * q_b + 2) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (80 * U) := Nat.pow_le_pow_right (by decide) hexp
      have hreal : (b : ℝ) * (2 : ℝ) ^ (12 * q_b + 1) < (K_ap : ℝ) := by exact_mod_cast hnat
      have h2d : 2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) ≤ (2 : ℝ) ^ (12 * q_b + 1) := by
        calc 2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12)
            ≤ 2 * (2 : ℝ) ^ (12 * q_b) := mul_le_mul_of_nonneg_left hdenom_le_q (by norm_num)
          _ = (2 : ℝ) ^ (12 * q_b + 1) := (pow_succ' 2 (12 * q_b)).symm
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2d (Nat.cast_nonneg b)) hreal
    calc (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ) + 1)
        = (b : ℝ) * ((K_ap : ℝ) / (Y_pr : ℝ)) + (b : ℝ) := by ring
      _ < (K_ap : ℝ) / (2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12)) +
          (K_ap : ℝ) / (2 * (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12)) :=
          add_lt_add_of_le_of_lt (le_trans h1 hK_half1.le) hK_half2
      _ = (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) := by ring
  have herr2_small : ((m + 1 : ℕ) : ℝ) * (Y_pr : ℝ) ^ m <
      (K_ap : ℝ) / (4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12) := by
    have hD_pos : (0 : ℝ) < 4 * (2 ^ 16 : ℝ) * ((L_Y + 1 : ℕ) : ℝ) ^ 12 :=
      mul_pos (by norm_num) (pow_pos (by exact_mod_cast Nat.succ_pos L_Y) 12)
    rw [lt_div_iff₀ hD_pos]
    have hnat : (m + 1) * Y_pr ^ m * 2 ^ (12 * q_b) < K_ap := by
      have hm1_pow : m + 1 < 2 ^ (q_b + 2) := by
        have h1 : q_b < 2 ^ q_b := Nat.lt_pow_self (by decide)
        have h2 : 2 ^ (q_b + 2) = 4 * 2 ^ q_b := by rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]; ring
        omega
      have hY_pow : Y_pr ≤ 2 ^ (3 * (q_b + 1)) := by
        dsimp [Y_pr]
        have : b + 1 ≤ 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
        calc (b + 1) ^ 3 ≤ (2 ^ (q_b + 1)) ^ 3 := Nat.pow_le_pow_left this 3
          _ = 2 ^ (3 * (q_b + 1)) := by rw [← pow_mul, mul_comm]
      have hYm : Y_pr ^ m ≤ 2 ^ (3 * (q_b + 1) * (3 * q_b + 2)) := by
        calc Y_pr ^ m ≤ (2 ^ (3 * (q_b + 1))) ^ m := Nat.pow_le_pow_left hY_pow m
          _ = 2 ^ (3 * (q_b + 1) * m) := by rw [← pow_mul]
          _ ≤ 2 ^ (3 * (q_b + 1) * (3 * q_b + 2)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
      have hexp : (q_b + 2) + 3 * (q_b + 1) * (3 * q_b + 2) + 12 * q_b ≤ 80 * U := by
        have hsq : (q_b + 2) + 3 * (q_b + 1) * (3 * q_b + 2) + 12 * q_b ≤ 80 * ((q_b + 6) ^ 2 + 1) := by
          have : 3 * (q_b + 1) * (3 * q_b + 2) = 9 * q_b ^ 2 + 15 * q_b + 6 := by ring
          have : (q_b + 6) ^ 2 = q_b ^ 2 + 12 * q_b + 36 := by ring
          omega
        exact le_trans hsq (Nat.mul_le_mul_left 80 hU_ge_qb)
      calc (m + 1) * Y_pr ^ m * 2 ^ (12 * q_b)
          < 2 ^ (q_b + 2) * 2 ^ (3 * (q_b + 1) * (3 * q_b + 2)) * 2 ^ (12 * q_b) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_lt_of_le hm1_pow hYm (pow_pos (by decide) _))
              (pow_pos (by decide) _)
        _ = 2 ^ ((q_b + 2) + 3 * (q_b + 1) * (3 * q_b + 2) + 12 * q_b) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (80 * U) := Nat.pow_le_pow_right (by decide) hexp
    have hr : ((m + 1 : ℕ) : ℝ) * (Y_pr : ℝ) ^ m * (2 : ℝ) ^ (12 * q_b) < (K_ap : ℝ) := by exact_mod_cast hnat
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hdenom_le_q (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))) hr
  -- hK_steps: K_ap * (X₁ + L₁ + Y₁ + H₁') ≤ H₂'
  have hK_steps : K_ap * (X₁ + L₁ + Y₁ + H₁') ≤ H₂' := by
    have hsum_le : ((X₁ + L₁ + Y₁ + H₁' : ℕ) : ℝ) ≤ 8 * (C : ℝ) * (X₁ : ℝ) := by
      have hY1 : (Y₁ : ℝ) ≤ s₁ * ((X₁ : ℝ) + (L₁ : ℝ)) := by
        exact le_trans (Nat.floor_le (by positivity)) (by simp [Nat.cast_add])
      have hL1 : (L₁ : ℝ) ≤ (X₁ : ℝ) := by
        exact_mod_cast le_trans (by omega : L₁ ≤ 10 * L₁) hL1_le_X1_div10
      have hH1 : (H₁' : ℝ) = (L₁ : ℝ) := rfl
      have h1 : s₁ ≤ 2 * (C : ℝ) := by linarith only [hs1_le_a2, hα_le_C, hCr_ge_1000]
      push_cast; nlinarith only [hY1, hL1, hH1, h1, hX1r_pos, hCr_ge_1000]
    have hH2'_lb2 : (X₂ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) ≤ (H₂' : ℝ) := by
      have hraw : (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) ≤ c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ) := by
        have hcH2_lb : 1 / (C : ℝ) ≤ c₁_H2 := le_trans hc₁1_lb hc₁1_le_H2
        have h1 : (1 / (C : ℝ)) * (X₂ : ℝ) / ((b : ℝ) + 1) ≤ c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hcH2_lb hX2r_pos.le)
            hlg2r_pos (by exact_mod_cast hlg₂_le : (lg₂ : ℝ) ≤ (b : ℝ) + 1)
        have heq : (1 / (C : ℝ)) * (X₂ : ℝ) / ((b : ℝ) + 1) = (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by field_simp
        linarith
      have h2 : 2 ≤ (X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : 2 * C * (b + 1) ≤ X₂ := by
          have : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos b)
          have hX : 2 * C * (b + 1) ≤ X₁ := by nlinarith only [this, hX₁_ge_b4, Nat.zero_le (C * (b + 1))]
          exact le_trans hX hX₂_ge_X1
        rw [← mul_assoc]; exact_mod_cast hnat
      have hH2'_lb : c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ) - 1 < (H₂' : ℝ) := by linarith only [Nat.lt_floor_add_one (c₁_H2 * (X₂ : ℝ) / (lg₂ : ℝ))]
      have hhalf2 : (X₂ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) = ((X₂ : ℝ) / ((C : ℝ) * ((b : ℝ) + 1))) / 2 := by rw [div_div]; congr 1; ring
      linarith only [hraw, h2, hH2'_lb, hhalf2]
    have hKM : (K_ap : ℝ) * (8 * (C : ℝ)) * (2 * (C : ℝ) * ((b : ℝ) + 1)) ≤ (M : ℝ) := by
      have hnat : K_ap * 16 * C ^ 2 * (b + 1) ≤ M := by
        dsimp [K_ap, M, K_mult]
        have hp : 2 ^ (80 * U) ≤ 2 ^ (100 * U) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ (80 * U) * 16 * C ^ 2 * (b + 1)
            = 2 ^ (80 * U) * (16 * C ^ 2 * (b + 1)) := by ring
          _ ≤ 2 ^ (100 * U) * (16 * C ^ 2 * (b + 1)) := Nat.mul_le_mul_right _ hp
      exact_mod_cast (by
        have hr : ((K_ap * 16 * C ^ 2 * (b + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
        push_cast at hr; linarith)
    have hreal : ((K_ap * (X₁ + L₁ + Y₁ + H₁') : ℕ) : ℝ) ≤ (H₂' : ℝ) := by
      push_cast
      have h1 : (K_ap : ℝ) * ((X₁ + L₁ + Y₁ + H₁' : ℕ) : ℝ) ≤ (K_ap : ℝ) * (8 * (C : ℝ) * (X₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have h2 : (K_ap : ℝ) * (8 * (C : ℝ) * (X₁ : ℝ)) ≤ (X₂ : ℝ) / (2 * (C : ℝ) * ((b : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have hX2_eq : (X₂ : ℝ) = (M : ℝ) * (X₁ : ℝ) := by dsimp [X₂]; push_cast; rfl
        rw [hX2_eq]
        nlinarith only [hKM, hX1r_pos]
      push_cast at h1; linarith only [h1, h2, hH2'_lb2]
    exact_mod_cast hreal
  have hL₁_le_A₂ : L₁ ≤ X₂ := le_trans (by omega : L₁ ≤ X₁) hX₂_ge_X1
  -- Density & miss bounds
  have hbox_card_le : ∀ (X H : ℕ) (s : ℝ),
      (((Ico X (2 * X)).biUnion fun a => (Ico ⌊s * (a : ℝ)⌋₊ (⌊s * (a : ℝ)⌋₊ + H)).image (a, ·)).card) ≤ X * H := by
    intro X H s
    calc (((Ico X (2 * X)).biUnion fun a => (Ico ⌊s * (a : ℝ)⌋₊ (⌊s * (a : ℝ)⌋₊ + H)).image (a, ·)).card)
        ≤ ∑ a ∈ Ico X (2 * X), ((Ico ⌊s * (a : ℝ)⌋₊ (⌊s * (a : ℝ)⌋₊ + H)).image (a, ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Ico X (2 * X), H := Finset.sum_le_sum fun a _ =>
          le_trans Finset.card_image_le (by simp [Nat.card_Ico])
      _ = X * H := by simp [Nat.card_Ico]; omega
  have hU1_ge : U ≤ (Nat.log 2 (Nat.log 2 X₁ + 2) + 10) ^ 2 := by
    have h1 : 2 ^ (q_b - 2) ≤ b / 4 := by
      have hqb : 2 ^ q_b ≤ b := Nat.pow_log_le_self 2 (by omega)
      have hq4 : 4 * 2 ^ (q_b - 2) = 2 ^ q_b := by
        calc 4 * 2 ^ (q_b - 2) = 2 ^ 2 * 2 ^ (q_b - 2) := by rw [show (2 : ℕ) ^ 2 = 4 by decide]
          _ = 2 ^ (2 + (q_b - 2)) := (pow_add 2 2 (q_b - 2)).symm
          _ = 2 ^ q_b := by congr 1; omega
      omega
    have h3 : 2 ^ (q_b - 2) ≤ Nat.log 2 X₁ + 2 := by
      have := Nat.log_mono_right (b := 2) hX₁_ge_pow
      rw [Nat.log_pow (by omega : 1 < 2)] at this; omega
    have h4 : q_b - 2 ≤ Nat.log 2 (Nat.log 2 X₁ + 2) := by
      have := Nat.log_mono_right (b := 2) h3
      rwa [Nat.log_pow (by omega : 1 < 2)] at this
    have h5 : Nat.log 2 (32 * (b + 1)) ≤ q_b + 6 := by
      have hlt : b < 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by omega) b
      have : 32 * (b + 1) < 2 ^ (q_b + 7) := by
        calc 32 * (b + 1) ≤ 32 * 2 ^ (q_b + 1) := Nat.mul_le_mul_left 32 (by omega)
          _ = 2 ^ (q_b + 6) := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; ring
          _ < 2 ^ (q_b + 7) := Nat.pow_lt_pow_right (by omega) (by omega)
      have := Nat.log_lt_of_lt_pow (by positivity) this; omega
    dsimp [U]
    have hsq : (Nat.log 2 (32 * (b + 1)) + 1) ^ 2 ≤ (q_b + 7) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hstep : (q_b + 7) ^ 2 + 1 ≤ (q_b + 8) ^ 2 := by
      rw [pow_two, pow_two]
      have hring : (q_b + 8) * (q_b + 8) = (q_b + 7) * (q_b + 7) + (2 * q_b + 15) := by ring
      rw [hring]; omega
    exact le_trans (by omega : (Nat.log 2 (32 * (b + 1)) + 1) ^ 2 + 1 ≤ (q_b + 8) ^ 2)
      (Nat.pow_le_pow_left (by omega) 2)
  have hU2_ge : U ≤ (Nat.log 2 (Nat.log 2 X₂ + 2) + 10) ^ 2 :=
    le_trans hU1_ge (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right hX₂_ge_X1) 2)) 10) 2)
  have hmiss₁ : 8 * (B₁_filt.card - (hit X₁).card) < L₁ * H₁' := by
    have hB1_le : B₁_filt.card ≤ X₁ * X₁ := by
      have hH1_le : H₁_band ≤ X₁ := by
        have hfl : (⌊c₁ * (X₁ : ℝ) / (lg₁ : ℝ)⌋₊ : ℝ) ≤ (X₁ : ℝ) := by
          have : c₁ * (X₁ : ℝ) / (lg₁ : ℝ) ≤ (C : ℝ) * (X₁ : ℝ) / ((b : ℝ) / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁_le_C hX1r_pos.le) (by linarith) hlg_ge_quarter.1
          have : (C : ℝ) * (X₁ : ℝ) / ((b : ℝ) / 4) ≤ (X₁ : ℝ) := by
            rw [div_le_iff₀ (by linarith only [hbr_pos])]
            have h4C : (4 : ℝ) * (C : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 4 * C ≤ b by nlinarith only [hC2_le_b, hC_pos])
            nlinarith only [h4C, hX1r_pos]
          exact le_trans (Nat.floor_le (by positivity)) (by linarith)
        exact max_le hX1_pos (by exact_mod_cast hfl)
      exact le_trans (Finset.card_filter_le _ _) (le_trans (hbox_card_le X₁ H₁_band s₁) (Nat.mul_le_mul_left _ hH1_le))
    have hX1_le : X₁ * X₁ ≤ 4 * C ^ 2 * (b + 1) ^ 2 * (L₁ * H₁') := by
      have hL1_mul : (X₁ : ℝ) ≤ 2 * (C : ℝ) * ((b : ℝ) + 1) * (L₁ : ℝ) := by
        have h := hL1_lb; rw [div_le_iff₀ (by positivity)] at h; linarith only [h]
      have hsq : (X₁ : ℝ) * (X₁ : ℝ) ≤ 4 * (C : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2 * ((L₁ : ℝ) * (H₁' : ℝ)) := by
        dsimp [H₁']; exact le_trans (mul_le_mul hL1_mul hL1_mul hX1r_pos.le (by positivity)) (le_of_eq (by ring))
      exact_mod_cast hsq
    have hpow_gt : 32 * C ^ 2 * (b + 1) ^ 2 < 2 ^ (500 * U) := by
      have h1 : 32 * C ^ 2 * (b + 1) ^ 2 ≤ (b + 1) ^ 5 := by
        have : 32 ≤ b + 1 := by omega
        have : C ≤ b + 1 := by omega
        have : C ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left this 2
        calc 32 * C ^ 2 * (b + 1) ^ 2 ≤ (b + 1) * (b + 1) ^ 2 * (b + 1) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul ‹32 ≤ b + 1› this)
          _ = (b + 1) ^ 5 := by ring
      have h2 : (b + 1) ^ 5 ≤ 2 ^ (5 * (q_b + 1)) := by
        have : b + 1 ≤ 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
        calc (b + 1) ^ 5 ≤ (2 ^ (q_b + 1)) ^ 5 := Nat.pow_le_pow_left this 5
          _ = 2 ^ (5 * (q_b + 1)) := by rw [← pow_mul, mul_comm]
      exact lt_of_le_of_lt (le_trans h1 h2) (Nat.pow_lt_pow_right (by decide) (by
        have : q_b + 1 ≤ U := by
          have := hU_ge_qb; nlinarith only [this]
        omega))
    have hLH_pos : 1 ≤ L₁ * H₁' := by dsimp [H₁']; exact Nat.mul_pos (by omega) (by omega)
    have hchain : 8 * (B₁_filt.card - (hit X₁).card) * 2 ^ (500 * U) < L₁ * H₁' * 2 ^ (500 * U) := by
      calc 8 * (B₁_filt.card - (hit X₁).card) * 2 ^ (500 * U)
          = 8 * ((B₁_filt.card - (hit X₁).card) * 2 ^ (500 * U)) := by ring
        _ ≤ 8 * ((B₁_filt.card - (hit X₁).card) * 2 ^ (500 * (Nat.log 2 (Nat.log 2 X₁ + 2) + 10) ^ 2)) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        _ ≤ 8 * B₁_filt.card := Nat.mul_le_mul_left 8 hdens1
        _ ≤ 8 * (X₁ * X₁) := Nat.mul_le_mul_left 8 hB1_le
        _ ≤ 8 * (4 * C ^ 2 * (b + 1) ^ 2 * (L₁ * H₁')) := Nat.mul_le_mul_left 8 hX1_le
        _ = L₁ * H₁' * (32 * C ^ 2 * (b + 1) ^ 2) := by ring
        _ < L₁ * H₁' * 2 ^ (500 * U) := Nat.mul_lt_mul_of_pos_left hpow_gt hLH_pos
    exact Nat.lt_of_mul_lt_mul_right hchain
  have hmiss₂ : 16 * (B₂_filt.card - (hit X₂).card) < L₁ * H₁' := by
    have hB2_le : B₂_filt.card ≤ X₂ * X₂ := by
      have hH2_le : H₂_band ≤ X₂ := by
        have hfl : (⌊c₁ * (X₂ : ℝ) / (lg₂ : ℝ)⌋₊ : ℝ) ≤ (X₂ : ℝ) := by
          have : c₁ * (X₂ : ℝ) / (lg₂ : ℝ) ≤ (C : ℝ) * (X₂ : ℝ) / ((b : ℝ) / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₁_le_C hX2r_pos.le) (by linarith) hlg_ge_quarter.2
          have : (C : ℝ) * (X₂ : ℝ) / ((b : ℝ) / 4) ≤ (X₂ : ℝ) := by
            rw [div_le_iff₀ (by linarith only [hbr_pos])]
            have h4C : (4 : ℝ) * (C : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 4 * C ≤ b by nlinarith only [hC2_le_b, hC_pos])
            nlinarith only [h4C, hX2r_pos]
          exact le_trans (Nat.floor_le (by positivity)) (by linarith)
        exact max_le hX2_pos (by exact_mod_cast hfl)
      exact le_trans (Finset.card_filter_le _ _) (le_trans (hbox_card_le X₂ H₂_band s₂) (Nat.mul_le_mul_left _ hH2_le))
    have hX1_le : X₁ * X₁ ≤ 4 * C ^ 2 * (b + 1) ^ 2 * (L₁ * H₁') := by
      have hL1_mul : (X₁ : ℝ) ≤ 2 * (C : ℝ) * ((b : ℝ) + 1) * (L₁ : ℝ) := by
        have h := hL1_lb; rw [div_le_iff₀ (by positivity)] at h; linarith only [h]
      have hsq : (X₁ : ℝ) * (X₁ : ℝ) ≤ 4 * (C : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2 * ((L₁ : ℝ) * (H₁' : ℝ)) := by
        dsimp [H₁']; exact le_trans (mul_le_mul hL1_mul hL1_mul hX1r_pos.le (by positivity)) (le_of_eq (by ring))
      exact_mod_cast hsq
    have hM_small : 64 * M ^ 2 * C ^ 2 * (b + 1) ^ 2 < 2 ^ (500 * U) := by
      dsimp [M, K_mult]
      have h1 : 64 * (16 * C ^ 2 * (b + 1)) ^ 2 * C ^ 2 * (b + 1) ^ 2 ≤ (b + 1) ^ 12 := by
        have : 64 * 256 ≤ (b + 1) ^ 2 := by
          have : 200 ≤ b + 1 := by omega
          nlinarith only [this]
        have hC6 : C ^ 6 ≤ (b + 1) ^ 6 := Nat.pow_le_pow_left (by omega : C ≤ b + 1) 6
        calc 64 * (16 * C ^ 2 * (b + 1)) ^ 2 * C ^ 2 * (b + 1) ^ 2
            = (64 * 256) * C ^ 6 * (b + 1) ^ 4 := by ring
          _ ≤ (b + 1) ^ 2 * (b + 1) ^ 6 * (b + 1) ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul this hC6)
          _ = (b + 1) ^ 12 := by ring
      have h2 : (b + 1) ^ 12 ≤ 2 ^ (12 * (q_b + 1)) := by
        have : b + 1 ≤ 2 ^ (q_b + 1) := Nat.lt_pow_succ_log_self (by decide) b
        calc (b + 1) ^ 12 ≤ (2 ^ (q_b + 1)) ^ 12 := Nat.pow_le_pow_left this 12
          _ = 2 ^ (12 * (q_b + 1)) := by rw [← pow_mul, mul_comm]
      calc 64 * (2 ^ (100 * U) * (16 * C ^ 2 * (b + 1))) ^ 2 * C ^ 2 * (b + 1) ^ 2
          = 2 ^ (200 * U) * (64 * (16 * C ^ 2 * (b + 1)) ^ 2 * C ^ 2 * (b + 1) ^ 2) := by
            rw [mul_pow, ← pow_mul, show 100 * U * 2 = 200 * U by ring]; ring
        _ ≤ 2 ^ (200 * U) * 2 ^ (12 * (q_b + 1)) := Nat.mul_le_mul_left _ (le_trans h1 h2)
        _ = 2 ^ (200 * U + 12 * (q_b + 1)) := (pow_add 2 _ _).symm
        _ < 2 ^ (500 * U) := Nat.pow_lt_pow_right (by decide) (by
            have : q_b + 1 ≤ U := by
              have := hU_ge_qb; nlinarith only [this]
            omega)
    have hLH_pos : 1 ≤ L₁ * H₁' := by dsimp [H₁']; exact Nat.mul_pos (by omega) (by omega)
    have hchain : 16 * (B₂_filt.card - (hit X₂).card) * 2 ^ (500 * U) < L₁ * H₁' * 2 ^ (500 * U) := by
      calc 16 * (B₂_filt.card - (hit X₂).card) * 2 ^ (500 * U)
          = 16 * ((B₂_filt.card - (hit X₂).card) * 2 ^ (500 * U)) := by ring
        _ ≤ 16 * ((B₂_filt.card - (hit X₂).card) * 2 ^ (500 * (Nat.log 2 (Nat.log 2 X₂ + 2) + 10) ^ 2)) :=
            Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        _ ≤ 16 * B₂_filt.card := Nat.mul_le_mul_left 16 hdens2
        _ ≤ 16 * (X₂ * X₂) := Nat.mul_le_mul_left 16 hB2_le
        _ = 16 * M ^ 2 * (X₁ * X₁) := by dsimp [X₂]; ring
        _ ≤ 16 * M ^ 2 * (4 * C ^ 2 * (b + 1) ^ 2 * (L₁ * H₁')) := Nat.mul_le_mul_left _ hX1_le
        _ = L₁ * H₁' * (64 * M ^ 2 * C ^ 2 * (b + 1) ^ 2) := by ring
        _ < L₁ * H₁' * 2 ^ (500 * U) := Nat.mul_lt_mul_of_pos_left hM_small hLH_pos
    exact Nat.lt_of_mul_lt_mul_right hchain
  let hit₁ := B₁_box ∩ hit X₁
  have hsub₁ : hit₁ ⊆ B₁_box := Finset.inter_subset_left
  let hit₂' := B₂_box ∩ hit X₂
  have hgood₁_miss : ∀ S : Finset (ℕ × ℕ), S ⊆ B₁_box → (∀ p ∈ S, Nat.Coprime p.1 p.2) →
      (S \ hit₁).card ≤ B₁_filt.card - (hit X₁).card := by
    intro S hSB hScop
    have hsub : S \ hit₁ ⊆ B₁_filt \ hit X₁ := by
      intro p hp
      have ⟨hpS, hnh⟩ := Finset.mem_sdiff.mp hp
      have hpB1 := hSB hpS
      have hp_filt : p ∈ B₁_filt := Finset.mem_filter.mpr ⟨hrect1_sub hpB1, fun pr _ hpr ⟨h1, h2⟩ =>
        hpr.not_dvd_one (hScop p hpS ▸ Nat.dvd_gcd h1 h2)⟩
      exact Finset.mem_sdiff.mpr ⟨hp_filt, fun h => hnh (Finset.mem_inter.mpr ⟨hpB1, h⟩)⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset hsub1_B] at this
  have himg₂_miss : ∀ S : Finset (ℕ × ℕ), S ⊆ B₂_box → (∀ q ∈ S, Nat.Coprime q.1 q.2) →
      (S \ hit₂').card ≤ B₂_filt.card - (hit X₂).card := by
    intro S hSB hScop
    have hsub : S \ hit₂' ⊆ B₂_filt \ hit X₂ := by
      intro q hq
      have ⟨hqS, hnh⟩ := Finset.mem_sdiff.mp hq
      have hqB2 := hSB hqS
      have hq_filt : q ∈ B₂_filt := Finset.mem_filter.mpr ⟨hrect2_sub hqB2, fun pr _ hpr ⟨h1, h2⟩ =>
        hpr.not_dvd_one (hScop q hqS ▸ Nat.dvd_gcd h1 h2)⟩
      exact Finset.mem_sdiff.mpr ⟨hq_filt, fun h => hnh (Finset.mem_inter.mpr ⟨hqB2, h⟩)⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset hsub2_B] at this
  have hm_odd : m % 2 = 1 := by dsimp [m]; rw [Nat.mul_add_mod]
  have hm_lo : 3 * (4 * ((Nat.log 2 (Nat.log 2 Y_pr + 1) + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * (3 * (4 * (Nat.log 2 L_Y + 1))) ≤ m + 1 := by
      dsimp [m, H_max]; omega
    have hr : (2 : ℝ) * (3 * (4 * ((Nat.log 2 L_Y + 1 : ℕ) : ℝ))) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    change (3 : ℝ) * (4 * ((Nat.log 2 L_Y + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / 2
    linarith only [hr]
  obtain ⟨p₁, hp₁, p₂, hp₂, heq_n⟩ :=
    exists_coprime_bilinear_solution n b U X₁ L₁ Y₁ H₁' X₂ L₂ Y₂ H₂' K_ap Y_pr m hit₁ hit₂'
      hsub₁ Finset.inter_subset_left hn4 rfl hb200 hX1_pos hL₁_1e6 hL₁_b hH₁_10000 hH₁_le_XL hlogH hlogL
      rfl rfl rfl hm_odd hm_lo
      hm_hi htail_small hbig_small herr2_small hwin_lo hwin_hi hK_steps hL₁_le_A₂
      hmiss₁ hmiss₂ hgood₁_miss himg₂_miss
  exact ⟨X₁, X₂, hX₁_ge_X0, hX₂_ge_X0, hX1_pos, hX2_pos, hX₁X₂_le_n,
    p₁, (Finset.mem_inter.mp hp₁).2, p₂, (Finset.mem_inter.mp hp₂).2, heq_n.symm⟩

end R10H3Helpers
