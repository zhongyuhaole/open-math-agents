import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1
-- Eliminates the polynomial-scale coprimality sieve Q = ⌊X^η⌋₊ from R14.H4 and converts
-- the physical-space L² variance on B into a 2D finite Discrete Fourier Transform (Parseval)
-- energy bound on the unsieved sheared band B₀ with the short Möbius filter Λ_Z (Z = 2^(1100 U)).
--   * H1: elementary Q-sieve lower bound |B₀| ≤ 4 |B|, Z ≤ Q, and bounding box B₀ ⊆ [0, M)² (η = 1/8).
--   * H2: exact 2D finite Parseval identity on (Fin M)² for real functions supported on S ⊆ [0, M)².
--   * H3: 2D Fourier energy bound on (Fin M)² for the short-Möbius-filtered Twin-Signed weight
--         (completely free of the polynomial sieve Q = ⌊X^η⌋₊!).

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1

open OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14 Finset

open Classical in
/-- Elementary Q-sieve and bounding-box estimates for the sheared band at `η = 1/8`. -/
def H1 : Prop :=
∀ (α c₀ c₁ : ℝ), 0 < α → 0 ≤ c₀ → 0 < c₁ →
∃ X₁ : ℕ, ∀ X ≥ X₁,
let lg := Nat.log 2 X + 1; let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
let Q := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊; let Z := 2 ^ (1100 * U)
let Y (a : ℕ) := ⌊(α + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊; let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
let B₀ := (Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)
let B := B₀.filter fun q => ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
let M := max (2 * X) (⌊(α + c₀) * ((2 * X : ℕ) : ℝ)⌋₊ + H + 2)
0 < M ∧ Z ≤ Q ∧ 0 < B.card ∧ B₀.card ≤ 4 * B.card ∧ ∀ q ∈ B₀, q.1 < M ∧ q.2 < M

/-- Exact 2D finite Parseval identity on `(Fin M)²` for real-valued functions supported on `S ⊆ [0, M)²`. -/
def H2 : Prop :=
∀ (M : ℕ) (_ : 0 < M) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
(∀ q ∈ S, q.1 < M ∧ q.2 < M) →
∑ q ∈ S, (f q) ^ 2 =
  (1 / ((M : ℝ) ^ 2)) * ∑ k₁ : Fin M, ∑ k₂ : Fin M,
    ‖∑ q ∈ S, (f q : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((k₁.1 * q.1 + k₂.1 * q.2 : ℕ) : ℂ) / (M : ℂ)))‖ ^ 2

open Classical ArithmeticFunction Complex in
/-- Core 2D Fourier / exponential-sum bound for the short-Möbius-filtered (`Z = 2^(1100 U)`)
Twin-Signed Graph weight on the unsieved sheared band `B₀` — completely independent of `Q = ⌊X^η⌋₊`. -/
def H3 : Prop :=
∀ δ : ℝ, 0 < δ → ∃ (X₀ : ℕ) (α c₀ c₁ : ℝ), 0 < α ∧ 0 ≤ c₀ ∧ 0 < c₁ ∧
∀ X ≥ X₀, let lg := Nat.log 2 X + 1; let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2; let Z := 2 ^ (1100 * U)
let Y (a : ℕ) := ⌊(α + c₀ / lg) * a⌋₊; let H := max 1 ⌊c₁ * X / lg⌋₊
let B₀ := (Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)
let Bz := B₀.filter fun q => ∀ p ≤ Z, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
let M := max (2 * X) (⌊(α + c₀) * (2 * X : ℕ)⌋₊ + H + 2)
let hit₀ := B₀.filter fun q =>
∃ (r : ℕ) (_ : 2 ≤ r) (a σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool),
(∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧ (∀ i j, σ i j = σ j i) ∧ rc ⟨0, by omega⟩ = false ∧
((2 * r + 2 : ℕ) : ℝ) ≤ δ * Real.log X ∧
let d0 (i : Fin r) : ℤ := #(univ.filter (a i ·)) + if rc i then 1 else 0
let Ls : Matrix (Fin r) (Fin r) ℤ := .of fun i j => if i = j then d0 i else if a i j then -1 else 0
let La : Matrix (Fin r) (Fin r) ℤ := .of fun i j =>
  if i = j then d0 i + (if i.1 = 1 then 1 else 0) + (if x i then 2 else 0)
  else if a i j then (if σ i j then 1 else -1) else 0
let f0 (i : Fin (r - 1)) : Fin r := ⟨i.1 + 1, by omega⟩
let f1 (i : Fin (r - 1)) : Fin r := if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
let f01 (i : Fin (r - 2)) : Fin r := ⟨i.1 + 2, by omega⟩
let As := Ls.det; let Bs := (Ls.submatrix f0 f0).det; let Cs := (Ls.submatrix f1 f1).det
let Ds := (Ls.submatrix f01 f01).det; let Aa := La.det; let Ba := (La.submatrix f0 f0).det
(q.1 : ℤ) = (2 * As + Bs) * Aa + As * Ba ∧ 2 * (q.2 : ℤ) = (2 * As + Bs + 2 * Cs + Ds) * Aa + (As + Cs) * Ba
let lam (q : ℕ × ℕ) : ℝ := ∑ d ∈ (Icc 1 Z).filter fun d => d ∣ q.1 ∧ d ∣ q.2, (moebius d : ℝ)
∃ μ₀ : ℕ × ℕ → ℝ, (∀ q ∈ B₀, q ∉ hit₀ → μ₀ q = 0) ∧
(1 / (M : ℝ) ^ 2) * ∑ k₁ : Fin M, ∑ k₂ : Fin M,
  ‖∑ q ∈ B₀, ((lam q * (μ₀ q - 1 / #Bz) : ℝ) : ℂ) *
    exp (2 * Real.pi * I * (((k₁.1 * q.1 + k₂.1 * q.2 : ℕ) : ℂ) / M))‖ ^ 2 ≤ 1 / (4 * (#Bz : ℝ) * 2 ^ (500 * U))

section Helpers

private lemma lam_eq_one_of_coprime {Z Q : ℕ} {q : ℕ × ℕ}
    (hZ1 : 1 ≤ Z) (hZQ : Z ≤ Q) (hq : ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)) :
    ∑ d ∈ (Icc 1 Z).filter (fun d => d ∣ q.1 ∧ d ∣ q.2), (ArithmeticFunction.moebius d : ℝ) = 1 := by
  have hfilt : (Icc 1 Z).filter (fun d => d ∣ q.1 ∧ d ∣ q.2) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdZ⟩, hdq1, hdq2⟩
      by_contra hne
      have hd2 : 2 ≤ d := by omega
      have hpr : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hle : d.minFac ≤ Q := le_trans (Nat.minFac_le (by omega)) (le_trans hdZ hZQ)
      have hdvd : d.minFac ∣ d := Nat.minFac_dvd d
      exact hq d.minFac hle hpr ⟨dvd_trans hdvd hdq1, dvd_trans hdvd hdq2⟩
    · rintro rfl
      exact ⟨⟨le_rfl, hZ1⟩, one_dvd _, one_dvd _⟩
  rw [hfilt, Finset.sum_singleton]
  simp [ArithmeticFunction.moebius_apply_one]

end Helpers

open Classical in
theorem main : H1 → H2 → H3 →
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14.H4 := by
  intro hsieve hparseval hfourier δ hδ
  obtain ⟨X₀, α, c₀, c₁, hα, hc₀, hc₁, hX₀⟩ := hfourier δ hδ
  obtain ⟨X₁, hX₁⟩ := hsieve α c₀ c₁ hα hc₀ hc₁
  refine ⟨max X₀ X₁, α, c₀, c₁, (1 / 8 : ℝ), hα, hc₀, hc₁, by norm_num, by norm_num, ?_⟩
  intro X hX
  have hX_0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX_1 : X₁ ≤ X := le_trans (le_max_right _ _) hX
  dsimp only
  let lg := Nat.log 2 X + 1
  let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
  let Q := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  let Z := 2 ^ (1100 * U)
  let Y (a : ℕ) := ⌊(α + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
  let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
  let B₀ := (Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)
  let B := B₀.filter fun q => ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  let Bz := B₀.filter fun q => ∀ p ≤ Z, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  let M := max (2 * X) (⌊(α + c₀) * ((2 * X : ℕ) : ℝ)⌋₊ + H + 2)
  let lam (q : ℕ × ℕ) : ℝ := ∑ d ∈ (Icc 1 Z).filter (fun d => d ∣ q.1 ∧ d ∣ q.2), (ArithmeticFunction.moebius d : ℝ)
  have ⟨hM_pos, hZQ, hB_pos, hB_card, hB0_box⟩ := hX₁ X hX_1
  obtain ⟨μ₀, hsupp₀, hfour⟩ := hX₀ X hX_0
  have hB_sub_Bz : B ⊆ Bz := by
    intro q hq
    have ⟨hq0, hcop⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq0, fun p hp hpr => hcop p (le_trans hp hZQ) hpr⟩
  have hBz_sub_B0 : Bz ⊆ B₀ := Finset.filter_subset _ _
  have hB_sub_B0 : B ⊆ B₀ := Finset.filter_subset _ _
  have hBz_pos : 0 < Bz.card := lt_of_lt_of_le hB_pos (Finset.card_le_card hB_sub_Bz)
  have hBz_le_4B : Bz.card ≤ 4 * B.card := le_trans (Finset.card_le_card hBz_sub_B0) hB_card
  let μ : ℕ × ℕ → ℝ := fun q => ((Bz.card : ℝ) / (B.card : ℝ)) * μ₀ q
  refine ⟨μ, ?_, ?_⟩
  · intro q hqB hqnot
    have hq0 : q ∈ B₀ := hB_sub_B0 hqB
    have hqnot0 : q ∉ B₀.filter (fun q =>
        ∃ (r : ℕ) (_ : 2 ≤ r) (adj0 σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool),
          (∀ i, adj0 i i = false) ∧ (∀ i j, adj0 i j = adj0 j i) ∧ (∀ i j, σ i j = σ j i) ∧ rc ⟨0, by omega⟩ = false ∧
          ((2 * r + 2 : ℕ) : ℝ) ≤ δ * Real.log X ∧
          let deg0 (i : Fin r) : ℤ := #(univ.filter (adj0 i ·)) + if rc i then 1 else 0
          let Ls : Matrix (Fin r) (Fin r) ℤ := .of fun i j => if i = j then deg0 i else if adj0 i j then -1 else 0
          let La : Matrix (Fin r) (Fin r) ℤ := .of fun i j =>
            if i = j then deg0 i + (if i.1 = 1 then 1 else 0) + (if x i then 2 else 0)
            else if adj0 i j then (if σ i j then 1 else -1) else 0
          let f0 : Fin (r - 1) → Fin r := fun i => ⟨i.1 + 1, by omega⟩
          let f1 : Fin (r - 1) → Fin r := fun i => if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
          let f01 : Fin (r - 2) → Fin r := fun i => ⟨i.1 + 2, by omega⟩
          let As := Ls.det; let Bs := (Ls.submatrix f0 f0).det
          let Cs := (Ls.submatrix f1 f1).det; let Ds := (Ls.submatrix f01 f01).det
          let Aa := La.det; let Ba := (La.submatrix f0 f0).det
          (q.1 : ℤ) = (2 * As + Bs) * Aa + As * Ba ∧
          2 * (q.2 : ℤ) = (2 * As + Bs + 2 * Cs + Ds) * Aa + (As + Cs) * Ba) := by
      intro hc
      exact hqnot (Finset.mem_filter.mpr ⟨hqB, (Finset.mem_filter.mp hc).2⟩)
    simp only [μ, hsupp₀ q hq0 hqnot0, mul_zero]
  · have hB_rpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
    have hBz_rpos : (0 : ℝ) < (Bz.card : ℝ) := by exact_mod_cast hBz_pos
    have hZ1 : 1 ≤ Z := Nat.one_le_pow _ 2 (by omega)
    let f : ℕ × ℕ → ℝ := fun q => lam q * (μ₀ q - 1 / (Bz.card : ℝ))
    have hparse := hparseval M hM_pos B₀ f hB0_box
    have hf_B0 : ∑ q ∈ B₀, (f q) ^ 2 ≤ 1 / (4 * (Bz.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by
      rw [hparse]
      exact hfour
    have hterm_eq : ∀ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 = ((Bz.card : ℝ) / (B.card : ℝ)) ^ 2 * (f q) ^ 2 := by
      intro q hq
      have hcop := (Finset.mem_filter.mp hq).2
      have hlam1 : lam q = 1 := lam_eq_one_of_coprime hZ1 hZQ hcop
      have hneB : (B.card : ℝ) ≠ 0 := hB_rpos.ne'
      have hneBz : (Bz.card : ℝ) ≠ 0 := hBz_rpos.ne'
      dsimp only [μ, f]
      rw [hlam1, one_mul]
      have hfact : ((Bz.card : ℝ) / (B.card : ℝ)) * μ₀ q - 1 / (B.card : ℝ) =
          ((Bz.card : ℝ) / (B.card : ℝ)) * (μ₀ q - 1 / (Bz.card : ℝ)) := by
        field_simp
      rw [hfact, mul_pow]
    calc ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2
        = ∑ q ∈ B, ((Bz.card : ℝ) / (B.card : ℝ)) ^ 2 * (f q) ^ 2 := Finset.sum_congr rfl hterm_eq
      _ = ((Bz.card : ℝ) / (B.card : ℝ)) ^ 2 * ∑ q ∈ B, (f q) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((Bz.card : ℝ) / (B.card : ℝ)) ^ 2 * ∑ q ∈ B₀, (f q) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hB_sub_B0 fun _ _ _ => sq_nonneg _)
            (sq_nonneg _)
      _ ≤ ((Bz.card : ℝ) / (B.card : ℝ)) ^ 2 * (1 / (4 * (Bz.card : ℝ) * (2 : ℝ) ^ (500 * U))) :=
          mul_le_mul_of_nonneg_left hf_B0 (sq_nonneg _)
      _ = ((Bz.card : ℝ) / (4 * (B.card : ℝ))) * (1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))) := by
          have hneB : (B.card : ℝ) ≠ 0 := hB_rpos.ne'
          have hneBz : (Bz.card : ℝ) ≠ 0 := hBz_rpos.ne'
          have hne2 : ((2 : ℝ) ^ (500 * U)) ≠ 0 := by positivity
          field_simp
      _ ≤ 1 * (1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]
          exact_mod_cast hBz_le_4B
      _ = 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := one_mul _

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14_H4_R1
