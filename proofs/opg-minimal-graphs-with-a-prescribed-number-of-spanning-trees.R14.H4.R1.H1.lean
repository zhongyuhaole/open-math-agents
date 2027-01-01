import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H1
-- Elementary Q-sieve lower bound |B₀| ≤ 4 |B|, Z = 2^(1100 U) ≤ Q = ⌊X^(1/8)⌋₊, and
-- bounding box B₀ ⊆ [0, M)² via pure natural-number induction and ∑_{p prime} 1/p² < 11/20.

namespace OMA.R14H4R1H1Proof

open Finset

private lemma quad_le_pow_two : ∀ k : ℕ, 26 ≤ k → 8800 * (k + 10) ^ 2 + 10 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 8800 * (m + 1 + 10) ^ 2 + 10 ≤ 2 * (8800 * (m + 10) ^ 2 + 10) := by
      nlinarith
    calc 8800 * (m + 1 + 10) ^ 2 + 10
        ≤ 2 * (8800 * (m + 10) ^ 2 + 10) := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma lin_le_pow_two : ∀ k : ℕ, 10 ≤ k → 8 * k + 10 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc 8 * (m + 1) + 10 ≤ 2 * (8 * m + 10) := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma card_filter_dvd_Ico (a n p : ℕ) (hp : 0 < p) :
    ((Ico a (a + n)).filter (p ∣ ·)).card ≤ n / p + 2 := by
  have hinj : Set.InjOn (fun x : ℕ => x / p) (((Ico a (a + n)).filter (p ∣ ·) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hdx : p ∣ x := (Finset.mem_filter.mp hx).2
    have hdy : p ∣ y := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hxy]
  have hsub : ((Ico a (a + n)).filter (p ∣ ·)).image (· / p) ⊆ Icc (a / p) ((a + n) / p) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have hxI := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hxI.1, Nat.div_le_div_right hxI.2.le⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hdiv : (a + n) / p ≤ a / p + n / p + 1 := by
    have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have h2 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have h3 : a % p < p := Nat.mod_lt a hp
    have h4 : n % p < p := Nat.mod_lt n hp
    have h5 : a + n < p * (a / p + n / p + 2) := by nlinarith
    have h6 : (a + n) / p < a / p + n / p + 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith)
    omega
  have hle_ap : a / p ≤ (a + n) / p := Nat.div_le_div_right (Nat.le_add_right a n)
  omega

private lemma sum_inv_mul_pred_le (N : ℕ) :
    ∑ k ∈ Icc 11 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 10 := by
  have htele : ∀ m : ℕ, ∑ k ∈ Icc 11 (10 + m), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤ 1 / 10 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hIcc : Icc 11 (10 + (j + 1)) = insert (10 + (j + 1)) (Icc 11 (10 + j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (10 + (j + 1)) ∉ Icc 11 (10 + j) := by simp
      have hsum_exact : ∀ t : ℕ, ∑ k ∈ Icc 11 (10 + t), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          1 / 10 - 1 / ((10 + t : ℕ) : ℝ) := by
        intro t
        induction t with
        | zero => simp
        | succ u ihu =>
          have hI : Icc 11 (10 + (u + 1)) = insert (10 + (u + 1)) (Icc 11 (10 + u)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn : (10 + (u + 1)) ∉ Icc 11 (10 + u) := by simp
          rw [hI, Finset.sum_insert hn, ihu]
          have hsub : 10 + (u + 1) - 1 = 10 + u := by omega
          rw [hsub]; ring
      rw [hsum_exact]
      have hpos : (0 : ℝ) ≤ 1 / ((10 + (j + 1) : ℕ) : ℝ) := by positivity
      linarith
  have hle : ∑ k ∈ Icc 11 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      ∑ k ∈ Icc 11 N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk11 : 11 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hdiff : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      rw [div_sub_div _ _ hkm1.ne' hkr.ne', one_mul, mul_one, hcast]; ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (by positivity)
    rw [hcast, sq]
    nlinarith
  by_cases hN : N ≤ 10
  · have hemp : Icc 11 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · have hEq : N = 10 + (N - 10) := by omega
    calc ∑ k ∈ Icc 11 N, (1 : ℝ) / ((k : ℝ) ^ 2)
        ≤ ∑ k ∈ Icc 11 N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := hle
      _ = ∑ k ∈ Icc 11 (10 + (N - 10)), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by rw [← hEq]
      _ ≤ 1 / 10 := htele (N - 10)

private lemma sum_prime_inv_sq_le (Q : ℕ) :
    ∑ p ∈ (Icc 2 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 11 / 20 := by
  have hsub : (Icc 2 Q).filter Nat.Prime ⊆ ({2, 3, 5, 7} : Finset ℕ) ∪ Icc 11 Q := by
    intro p hp
    have ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hp2, hpQ⟩ := Finset.mem_Icc.mp hpI
    rw [Finset.mem_union]
    by_cases h11 : 11 ≤ p
    · exact Or.inr (Finset.mem_Icc.mpr ⟨h11, hpQ⟩)
    · left
      have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hpr (by decide)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hpr (by decide)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hpr (by decide)
        · exact absurd hpr (by decide)
        · exact absurd hpr (by decide)
      simp [this]
  have hle1 : ∑ p ∈ (Icc 2 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ) ∪ Icc 11 Q, (1 : ℝ) / ((p : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hdisj : Disjoint ({2, 3, 5, 7} : Finset ℕ) (Icc 11 Q) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    have := (Finset.mem_Icc.mp hx2).1
    omega
  rw [Finset.sum_union hdisj] at hle1
  have hsmall : ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2) =
      1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have htail := sum_inv_mul_pred_le Q
  linarith

end OMA.R14H4R1H1Proof

open Classical Finset in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1.H1 := by
  intro α c₀ c₁ hα hc₀ hc₁
  let C₁ : ℕ := ⌈1 / c₁⌉₊ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hc₁_lb : (1 : ℝ) / (C₁ : ℝ) ≤ c₁ := by
    have h1 : 1 / c₁ ≤ (C₁ : ℝ) := by
      have : 1 / c₁ ≤ (⌈1 / c₁⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈1 / c₁⌉₊ : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast (show ⌈1 / c₁⌉₊ ≤ C₁ by omega)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast hC₁_pos)]
    have h2 : 1 ≤ (C₁ : ℝ) * c₁ := (div_le_iff₀ hc₁).mp h1
    linarith
  let E : ℕ := max (2 ^ 26) (8 * (20 + C₁))
  refine ⟨2 ^ E, ?_⟩
  intro X hX
  dsimp only
  let lg := Nat.log 2 X + 1
  let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
  let Q := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  let Z := 2 ^ (1100 * U)
  let Y (a : ℕ) := ⌊(α + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
  let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
  let B₀ := (Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)
  let B := B₀.filter fun q => ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  let M := max (2 * X) (⌊(α + c₀) * ((2 * X : ℕ) : ℝ)⌋₊ + H + 2)
  have hE26 : 2 ^ 26 ≤ E := le_max_left _ _
  have hE_C : 8 * (20 + C₁) ≤ E := le_max_right _ _
  have hX_pos : 0 < X := lt_of_lt_of_le (Nat.pow_pos (by omega)) hX
  have hL_ge : E ≤ Nat.log 2 X := by
    have := Nat.log_mono_right (b := 2) hX
    rwa [Nat.log_pow (by omega : 1 < 2)] at this
  have hL_26 : 2 ^ 26 ≤ Nat.log 2 X := le_trans hE26 hL_ge
  have hpow_le_X : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 hX_pos.ne'
  -- Lower bound Q ≥ 2 ^ (Nat.log 2 X / 8)
  have hQ_lb : 2 ^ (Nat.log 2 X / 8) ≤ Q := by
    apply Nat.le_floor
    have hpow8 : (((2 ^ (Nat.log 2 X / 8) : ℕ) : ℝ) ^ (8 : ℕ)) ≤ (X : ℝ) := by
      rw [← Nat.cast_pow, ← pow_mul]
      have hmul : (Nat.log 2 X / 8) * 8 ≤ Nat.log 2 X := Nat.div_mul_le_self _ _
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) hmul) hpow_le_X
    have hnonneg : (0 : ℝ) ≤ (2 ^ (Nat.log 2 X / 8) : ℕ) := by positivity
    calc ((2 ^ (Nat.log 2 X / 8) : ℕ) : ℝ)
        = (((2 ^ (Nat.log 2 X / 8) : ℕ) : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num)
  -- Upper bound Q ^ 8 ≤ X
  have hQ8_le_X : Q ^ 8 ≤ X := by
    have hfl : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have h8 : (Q : ℝ) ^ (8 : ℕ) ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hfl 8
    have hrhs : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hrhs] at h8
    exact_mod_cast h8
  -- Prove Z ≤ Q
  have hZQ : Z ≤ Q := by
    let K := Nat.log 2 (Nat.log 2 X + 2)
    have hK26 : 26 ≤ K := by
      have := Nat.log_mono_right (b := 2) (show 2 ^ 26 ≤ Nat.log 2 X + 2 by omega)
      rwa [Nat.log_pow (by omega : 1 < 2)] at this
    have h2K_le : 2 ^ K ≤ Nat.log 2 X + 2 := Nat.pow_log_le_self 2 (by omega)
    have hquad := OMA.R14H4R1H1Proof.quad_le_pow_two K hK26
    have hexp_le : 1100 * U ≤ Nat.log 2 X / 8 := by
      have : 8800 * U + 8 ≤ Nat.log 2 X := by
        dsimp only [U, K] at hquad h2K_le ⊢
        omega
      omega
    exact le_trans (Nat.pow_le_pow_right (by omega) hexp_le) hQ_lb
  -- Prove 20 * Q ≤ H and 20 * Q ≤ X
  have hQ_ge_big : 2 ^ (20 + C₁) ≤ Q :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : 20 + C₁ ≤ Nat.log 2 X / 8)) hQ_lb
  have hQ_ge_20 : 20 ≤ Q := by
    have : 20 ≤ 2 ^ (20 + C₁) := le_trans (by norm_num : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans this hQ_ge_big
  have h20Q_le_X : 20 * Q ≤ X := by
    have h1 : 20 * Q ≤ Q ^ 2 := by nlinarith
    have h2 : Q ^ 2 ≤ Q ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h1 (le_trans h2 hQ8_le_X)
  have hlg_le_Q : lg ≤ Q := by
    have hL8_ge10 : 10 ≤ Nat.log 2 X / 8 := by omega
    have hlin := OMA.R14H4R1H1Proof.lin_le_pow_two (Nat.log 2 X / 8) hL8_ge10
    have hlg_le : lg ≤ 8 * (Nat.log 2 X / 8) + 10 := by dsimp only [lg]; omega
    exact le_trans hlg_le (le_trans hlin hQ_lb)
  have h20Q_le_H : 20 * Q ≤ H := by
    have h1 : 20 * Q ≤ ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hlg_pos : (0 : ℝ) < (lg : ℝ) := by exact_mod_cast (show 0 < lg by omega)
      rw [le_div_iff₀ hlg_pos]
      have hC1_le_Q : C₁ ≤ Q := by
        have h1' : C₁ ≤ 2 ^ (20 + C₁) := le_trans (by omega : C₁ ≤ 20 + C₁) (Nat.lt_two_pow_self.le)
        exact le_trans h1' hQ_ge_big
      have hnat : 20 * Q * lg * C₁ ≤ X := by
        have hQ4 : 20 * Q * lg * C₁ ≤ Q ^ 4 := by
          have : 20 * Q * lg * C₁ ≤ Q * Q * Q * Q := by
            have h1' : 20 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ_ge_20
            have h2' : 20 * Q * lg ≤ Q * Q * Q := Nat.mul_le_mul h1' hlg_le_Q
            exact Nat.mul_le_mul h2' hC1_le_Q
          linarith [show Q * Q * Q * Q = Q ^ 4 by ring]
        exact le_trans hQ4 (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 8)) hQ8_le_X)
      have hreal : ((20 * Q : ℕ) : ℝ) * (lg : ℝ) * (C₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat
      have hC1_rpos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast hC₁_pos
      have hdiv : ((20 * Q : ℕ) : ℝ) * (lg : ℝ) ≤ (1 / (C₁ : ℝ)) * (X : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hC1_rpos]; exact hreal
      exact le_trans hdiv (mul_le_mul_of_nonneg_right hc₁_lb (by positivity))
    exact le_trans h1 (le_max_right _ _)
  -- Bounding box B₀ ⊆ [0, M)²
  have hB0_box : ∀ q ∈ B₀, q.1 < M ∧ q.2 < M := by
    intro q hq
    obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hb
    have haI := Finset.mem_Ico.mp ha
    have hbI' := Finset.mem_Ico.mp hbI
    constructor
    · exact lt_of_lt_of_le haI.2 (le_max_left _ _)
    · have hlg1 : (1 : ℝ) ≤ (lg : ℝ) := by exact_mod_cast (show 1 ≤ lg by omega)
      have hc0_le : c₀ / (lg : ℝ) ≤ c₀ := div_le_self hc₀ hlg1
      have hYa_le : Y a ≤ ⌊(α + c₀) * ((2 * X : ℕ) : ℝ)⌋₊ := by
        apply Nat.floor_mono
        have ha_le : (a : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast haI.2.le
        exact mul_le_mul (by linarith) ha_le (by positivity) (by linarith)
      have hlt : b < ⌊(α + c₀) * ((2 * X : ℕ) : ℝ)⌋₊ + H + 2 := by omega
      exact lt_of_lt_of_le hlt (le_max_right _ _)
  -- Exact cardinality B₀.card = X * H
  have hB0_card : B₀.card = X * H := by
    dsimp only [B₀]
    rw [Finset.card_biUnion]
    · have hterm : ∀ a ∈ Ico X (2 * X), ((Ico (Y a) (Y a + H)).image (a, ·)).card = H := by
        intro a _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
        show 2 * X - X = X by omega]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj hEq).1.symm
  -- Sieve upper bound on (B₀ \ B).card
  have hsdiff_sub : B₀ \ B ⊆ ((Icc 2 Q).filter Nat.Prime).biUnion fun p => B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2 := by
    intro q hq
    have ⟨hq0, hnotB⟩ := Finset.mem_sdiff.mp hq
    have hnot : ¬(∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)) := fun h =>
      hnotB (Finset.mem_filter.mpr ⟨hq0, h⟩)
    push_neg at hnot
    obtain ⟨p, hpQ, hpr, h1, h2⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hpQ⟩, hpr⟩,
      Finset.mem_filter.mpr ⟨hq0, h1, h2⟩⟩
  have hbad_p : ∀ p ∈ (Icc 2 Q).filter Nat.Prime,
      ((B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card : ℝ) ≤ (121 / 100 : ℝ) * ((X * H : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
    intro p hp
    have ⟨hpI, _⟩ := Finset.mem_filter.mp hp
    have ⟨hp2, hpQ⟩ := Finset.mem_Icc.mp hpI
    have hp_pos : 0 < p := by omega
    have hsub_p : B₀.filter (fun q => p ∣ q.1 ∧ p ∣ q.2) ⊆
        ((Ico X (2 * X)).filter (p ∣ ·)).biUnion fun a =>
          ((Ico (Y a) (Y a + H)).filter (p ∣ ·)).image (a, ·) := by
      intro q hq
      have ⟨hq0, hd1, hd2⟩ := Finset.mem_filter.mp hq
      obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hq0
      obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hd1⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, hd2⟩, rfl⟩⟩
    have hcard_p : (B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card ≤ (X / p + 2) * (H / p + 2) := by
      calc (B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card
          ≤ (((Ico X (2 * X)).filter (p ∣ ·)).biUnion fun a =>
              ((Ico (Y a) (Y a + H)).filter (p ∣ ·)).image (a, ·)).card := Finset.card_le_card hsub_p
        _ ≤ ∑ a ∈ (Ico X (2 * X)).filter (p ∣ ·),
              (((Ico (Y a) (Y a + H)).filter (p ∣ ·)).image (a, ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ (Ico X (2 * X)).filter (p ∣ ·), (H / p + 2) := Finset.sum_le_sum fun a _ =>
              le_trans Finset.card_image_le (OMA.R14H4R1H1Proof.card_filter_dvd_Ico (Y a) H p hp_pos)
        _ = ((Ico X (2 * X)).filter (p ∣ ·)).card * (H / p + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (X / p + 2) * (H / p + 2) := by
              apply Nat.mul_le_mul_right
              have h2X : 2 * X = X + X := by omega
              rw [h2X]
              exact OMA.R14H4R1H1Proof.card_filter_dvd_Ico X X p hp_pos
    have hpr_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hX_div : ((X / p + 2 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * (X : ℝ) / (p : ℝ) := by
      have h1 : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := Nat.cast_div_le
      have h2 : (2 : ℝ) ≤ (1 / 10 : ℝ) * (X : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hpr_pos]
        have : 20 * p ≤ X := le_trans (Nat.mul_le_mul_left 20 hpQ) h20Q_le_X
        have hr : (20 : ℝ) * (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
        linarith
      have hsum : (X : ℝ) / (p : ℝ) + (1 / 10 : ℝ) * (X : ℝ) / (p : ℝ) = (11 / 10 : ℝ) * (X : ℝ) / (p : ℝ) := by ring
      push_cast; linarith
    have hH_div : ((H / p + 2 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * (H : ℝ) / (p : ℝ) := by
      have h1 : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := Nat.cast_div_le
      have h2 : (2 : ℝ) ≤ (1 / 10 : ℝ) * (H : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hpr_pos]
        have : 20 * p ≤ H := le_trans (Nat.mul_le_mul_left 20 hpQ) h20Q_le_H
        have hr : (20 : ℝ) * (p : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
        linarith
      have hsum : (H : ℝ) / (p : ℝ) + (1 / 10 : ℝ) * (H : ℝ) / (p : ℝ) = (11 / 10 : ℝ) * (H : ℝ) / (p : ℝ) := by ring
      push_cast; linarith
    have hcast : ((B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card : ℝ) ≤ ((X / p + 2 : ℕ) : ℝ) * ((H / p + 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard_p
    calc ((B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card : ℝ)
        ≤ ((X / p + 2 : ℕ) : ℝ) * ((H / p + 2 : ℕ) : ℝ) := hcast
      _ ≤ ((11 / 10 : ℝ) * (X : ℝ) / (p : ℝ)) * ((11 / 10 : ℝ) * (H : ℝ) / (p : ℝ)) :=
          mul_le_mul hX_div hH_div (by positivity) (by positivity)
      _ = (121 / 100 : ℝ) * ((X * H : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by push_cast; ring
  have hsdiff_le : ((B₀ \ B).card : ℝ) ≤ (3 / 4 : ℝ) * ((X * H : ℕ) : ℝ) := by
    have h1 : (B₀ \ B).card ≤ ∑ p ∈ (Icc 2 Q).filter Nat.Prime, (B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card :=
      le_trans (Finset.card_le_card hsdiff_sub) Finset.card_biUnion_le
    have h2 : ((B₀ \ B).card : ℝ) ≤ ∑ p ∈ (Icc 2 Q).filter Nat.Prime, ((B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card : ℝ) := by
      exact_mod_cast h1
    calc ((B₀ \ B).card : ℝ)
        ≤ ∑ p ∈ (Icc 2 Q).filter Nat.Prime, ((B₀.filter fun q => p ∣ q.1 ∧ p ∣ q.2).card : ℝ) := h2
      _ ≤ ∑ p ∈ (Icc 2 Q).filter Nat.Prime, (121 / 100 : ℝ) * ((X * H : ℕ) : ℝ) / ((p : ℝ) ^ 2) :=
          Finset.sum_le_sum hbad_p
      _ = (121 / 100 : ℝ) * ((X * H : ℕ) : ℝ) * ∑ p ∈ (Icc 2 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (121 / 100 : ℝ) * ((X * H : ℕ) : ℝ) * (11 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (OMA.R14H4R1H1Proof.sum_prime_inv_sq_le Q) (by positivity)
      _ ≤ (3 / 4 : ℝ) * ((X * H : ℕ) : ℝ) := by
          have hXH : (0 : ℝ) ≤ ((X * H : ℕ) : ℝ) := by positivity
          nlinarith
  have hB_sub : B ⊆ B₀ := Finset.filter_subset _ _
  have hB_le_B0 : B.card ≤ B₀.card := Finset.card_le_card hB_sub
  have hB0_4B : B₀.card ≤ 4 * B.card := by
    have hdiff : ((B₀.card - B.card : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (B₀.card : ℝ) := by
      rw [← Finset.card_sdiff_of_subset hB_sub, hB0_card]
      exact hsdiff_le
    rw [Nat.cast_sub hB_le_B0] at hdiff
    have hr : (B₀.card : ℝ) ≤ 4 * (B.card : ℝ) := by linarith
    exact_mod_cast hr
  have hB_pos : 0 < B.card := by
    have hB0_pos : 0 < B₀.card := by
      rw [hB0_card]
      exact Nat.mul_pos hX_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    omega
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega : 0 < 2 * X) (le_max_left _ _)
  exact ⟨hM_pos, hZQ, hB_pos, hB0_4B, hB0_box⟩
