import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14
-- Ultra-clean 2-terminal Twin-Signed Graph architecture replacing R13's heavy SL₂(ℤ) + S₂ stack:
--   * Eliminates Bourgain–Varjú, Bourgain–Kontorovich, Guivarc'h–Raugi/LLT, and path+hubs S₂;
--   * Uses the (2r + 2)-vertex Twin-Signed Graph G(H₀; rc, x, σ) + e* with symmetric terminal t*,
--     whose reduced Laplacian block-diagonalizes into a fixed r×r base matrix Ls(H₀, rc) and
--     a fixed-diagonal symmetric ±1 matrix La(H₀, rc, x, σ) = D + E₁₁ + 2 diag(x) + Σ;
--   * Reuses the already-proved R13.H2 (1-hub + bridge gluing), R13.H3 (sheared-band bilinear
--     covering), and inline Chebyshev bridge (R13.H4.R2.H2);
--   * Leaves ONLY H4: the 2D L² variance bound on sheared band B for the pure r×r pair (Ls, La).

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

open Classical in
/-- Graph-theoretic realization of the `(2r + 2)`-vertex Twin-Signed Graph with exact `r × r`
block-diagonalization identity for both `τ(G)` and `2 · f_{h, t}(G)`. -/
def H1 : Prop :=
∀ (r : ℕ) (_ : 2 ≤ r) (adj0 σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool),
(∀ i, adj0 i i = false) → (∀ i j, adj0 i j = adj0 j i) → (∀ i j, σ i j = σ j i) → rc ⟨0, by omega⟩ = false →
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
∃ (G : SimpleGraph (Fin (2 * r + 2))) (h t : Fin (2 * r + 2)), h ≠ t ∧
(numSpanningTrees G : ℤ) = (2 * As + Bs) * Aa + As * Ba ∧
2 * ({T : Set (Sym2 (Fin (2 * r + 2))) | T ⊆ G.edgeSet ∧ s(h, t) ∉ T ∧
  (SimpleGraph.fromEdgeSet (insert s(h, t) T)).IsTree}.ncard : ℤ) =
  (2 * As + Bs + 2 * Cs + Ds) * Aa + (As + Cs) * Ba

/-- Simple 1-shared-hub + bridge-edge composition of two 2-terminal graphs on `k₁ + k₂ - 1`
vertices with `τ(G) = τ₁ τ₂ + τ₁ f₂ + f₁ τ₂`. -/
def H2 : Prop :=
∀ (k₁ k₂ : ℕ) (G₁ : SimpleGraph (Fin k₁)) (h₁ t₁ : Fin k₁) (G₂ : SimpleGraph (Fin k₂)) (h₂ t₂ : Fin k₂),
1 ≤ k₁ → 1 ≤ k₂ → h₁ ≠ t₁ → h₂ ≠ t₂ →
∃ G : SimpleGraph (Fin (k₁ + k₂ - 1)),
numSpanningTrees G = numSpanningTrees G₁ * numSpanningTrees G₂ +
numSpanningTrees G₁ * {T : Set (Sym2 (Fin k₂)) | T ⊆ G₂.edgeSet ∧ s(h₂, t₂) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T)).IsTree}.ncard +
{T : Set (Sym2 (Fin k₁)) | T ⊆ G₁.edgeSet ∧ s(h₁, t₁) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T)).IsTree}.ncard * numSpanningTrees G₂

open Classical in
/-- Sheared-band 2D-to-1D bilinear covering with `H = max 1 ⌊c₁ X / lg⌋₊`, `Q = ⌊X^η⌋₊`, and
miss fraction `≤ 1 / 2^(500 U)` (`U = (log₂(log₂ X + 2) + 10)²`). -/
def H3 : Prop :=
∀ (α c₀ c₁ η : ℝ) (X₀ : ℕ) (hit : ℕ → Finset (ℕ × ℕ)), 0 < α → 0 ≤ c₀ → 0 < c₁ → 0 < η → η < 1 / 4 →
(∀ X ≥ X₀, let lg := Nat.log 2 X + 1; let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2; let Q := ⌊(X : ℝ) ^ η⌋₊
  let Y (a : ℕ) := ⌊(α + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊; let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
  let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
    ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  hit X ⊆ B ∧ (B.card - (hit X).card) * 2 ^ (500 * U) ≤ B.card) →
∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ X₁ X₂ : ℕ, X₀ ≤ X₁ ∧ X₀ ≤ X₂ ∧ 1 ≤ X₁ ∧ 1 ≤ X₂ ∧ X₁ * X₂ ≤ n ∧
  ∃ p₁ ∈ hit X₁, ∃ p₂ ∈ hit X₂, n = p₁.1 * p₂.1 + p₁.1 * p₂.2 + p₁.2 * p₂.1

open Classical in
/-- Single remaining random-matrix leaf: existence of a weight `μ` supported on the `(2r + 2)`-vertex
Twin-Signed Matrix image `hit ⊆ B` (with `2r + 2 ≤ δ log X`) having `L²` variance
`∑ q ∈ B, (μ q - 1 / |B|)² ≤ 1 / (|B| · 2^(500 U))`. -/
def H4 : Prop :=
∀ δ : ℝ, 0 < δ → ∃ (X₀ : ℕ) (α c₀ c₁ η : ℝ), 0 < α ∧ 0 ≤ c₀ ∧ 0 < c₁ ∧ 0 < η ∧ η < 1 / 4 ∧
∀ X ≥ X₀, let lg := Nat.log 2 X + 1; let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2; let Q := ⌊(X : ℝ) ^ η⌋₊
let Y (a : ℕ) := ⌊(α + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊; let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
  ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
let hit := B.filter fun q =>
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
    2 * (q.2 : ℤ) = (2 * As + Bs + 2 * Cs + Ds) * Aa + (As + Cs) * Ba
∃ μ : ℕ × ℕ → ℝ, (∀ q ∈ B, q ∉ hit → μ q = 0) ∧
  ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 ≤ 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))

section Helpers

private lemma l2_to_miss_fraction (B hit : Finset (ℕ × ℕ)) (U : ℕ) (μ : ℕ × ℕ → ℝ)
    (hsub : hit ⊆ B) (hsupp : ∀ q ∈ B, q ∉ hit → μ q = 0)
    (hl2 : ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 ≤ 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))) :
    (B.card - hit.card) * 2 ^ (500 * U) ≤ B.card := by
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

end Helpers

open Filter Asymptotics Classical in
theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hreal hcomp hcov hbox
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨X₀, α₀, c₀, c₁, η, hα₀, hc₀, hc₁, hη, hη4, hX₀⟩ := hbox ε hε
  let hit : ℕ → Finset (ℕ × ℕ) := fun X =>
    let lg := Nat.log 2 X + 1
    let Q := ⌊(X : ℝ) ^ η⌋₊
    let Y (a : ℕ) := ⌊(α₀ + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
    let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
    let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
      ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
    B.filter fun q =>
      ∃ (r : ℕ) (_ : 2 ≤ r) (adj0 σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool),
        (∀ i, adj0 i i = false) ∧ (∀ i j, adj0 i j = adj0 j i) ∧ (∀ i j, σ i j = σ j i) ∧ rc ⟨0, by omega⟩ = false ∧
        ((2 * r + 2 : ℕ) : ℝ) ≤ ε * Real.log X ∧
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
        2 * (q.2 : ℤ) = (2 * As + Bs + 2 * Cs + Ds) * Aa + (As + Cs) * Ba
  have hhit_prop : ∀ X ≥ X₀,
      let lg := Nat.log 2 X + 1
      let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
      let Q := ⌊(X : ℝ) ^ η⌋₊
      let Y (a : ℕ) := ⌊(α₀ + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
      let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
      let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
        ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
      hit X ⊆ B ∧ (B.card - (hit X).card) * 2 ^ (500 * U) ≤ B.card := by
    intro X hX
    obtain ⟨μ, hsupp, hl2⟩ := hX₀ X hX
    exact ⟨Finset.filter_subset _ _, l2_to_miss_fraction _ (hit X) _ μ (Finset.filter_subset _ _) hsupp hl2⟩
  obtain ⟨N₀, hN₀⟩ := hcov α₀ c₀ c₁ η X₀ hit hα₀ hc₀ hc₁ hη hη4 hhit_prop
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨X₁, X₂, _, _, hX₁_pos, hX₂_pos, hprod_le, p₁, hp₁, p₂, hp₂, heq_n⟩ := hN₀ n hn0
  obtain ⟨_, r₁, hr₁, adj₁, σ₁, rc₁, x₁, hirr₁, hsym₁, hσ₁, hrc₁, hlog₁, hq1a, hq2a⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨_, r₂, hr₂, adj₂, σ₂, rc₂, x₂, hirr₂, hsym₂, hσ₂, hrc₂, hlog₂, hq1b, hq2b⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨G₁, h₁, t₁, hne₁, hτG₁, hFG₁⟩ := hreal r₁ hr₁ adj₁ σ₁ rc₁ x₁ hirr₁ hsym₁ hσ₁ hrc₁
  obtain ⟨G₂, h₂, t₂, hne₂, hτG₂, hFG₂⟩ := hreal r₂ hr₂ adj₂ σ₂ rc₂ x₂ hirr₂ hsym₂ hσ₂ hrc₂
  have hG₁_τ : numSpanningTrees G₁ = p₁.1 := by exact_mod_cast (hτG₁.trans hq1a.symm)
  have hG₁_F : {T : Set (Sym2 (Fin (2 * r₁ + 2))) |
      T ⊆ G₁.edgeSet ∧ s(h₁, t₁) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T)).IsTree}.ncard = p₁.2 := by
    have h2eq : (2 : ℤ) * ({T : Set (Sym2 (Fin (2 * r₁ + 2))) |
        T ⊆ G₁.edgeSet ∧ s(h₁, t₁) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T)).IsTree}.ncard : ℤ) =
        2 * (p₁.2 : ℤ) := hFG₁.trans hq2a.symm
    omega
  have hG₂_τ : numSpanningTrees G₂ = p₂.1 := by exact_mod_cast (hτG₂.trans hq1b.symm)
  have hG₂_F : {T : Set (Sym2 (Fin (2 * r₂ + 2))) |
      T ⊆ G₂.edgeSet ∧ s(h₂, t₂) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T)).IsTree}.ncard = p₂.2 := by
    have h2eq : (2 : ℤ) * ({T : Set (Sym2 (Fin (2 * r₂ + 2))) |
        T ⊆ G₂.edgeSet ∧ s(h₂, t₂) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T)).IsTree}.ncard : ℤ) =
        2 * (p₂.2 : ℤ) := hFG₂.trans hq2b.symm
    omega
  let k₁ := 2 * r₁ + 2
  let k₂ := 2 * r₂ + 2
  obtain ⟨G, hG⟩ := hcomp k₁ k₂ G₁ h₁ t₁ G₂ h₂ t₂ (by omega) (by omega) hne₁ hne₂
  rw [hG₁_τ, hG₁_F, hG₂_τ, hG₂_F, ← heq_n] at hG
  have hα_le : α n ≤ k₁ + k₂ - 1 := Nat.sInf_le ⟨G, hG⟩
  have hlog_sum : Real.log (X₁ : ℝ) + Real.log (X₂ : ℝ) ≤ Real.log (n : ℝ) := by
    have hx1 : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast hX₁_pos
    have hx2 : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast hX₂_pos
    rw [← Real.log_mul hx1.ne' hx2.ne']
    exact Real.log_le_log (mul_pos hx1 hx2) (by exact_mod_cast hprod_le)
  have hk_le : ((k₁ + k₂ - 1 : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have hnat : k₁ + k₂ - 1 ≤ k₁ + k₂ := Nat.sub_le _ _
    have h1 : ((k₁ + k₂ - 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hnat
    have h2 : ε * (Real.log (X₁ : ℝ) + Real.log (X₂ : ℝ)) ≤ ε * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_sum hε.le
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  exact le_trans (by exact_mod_cast hα_le) hk_le

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14
