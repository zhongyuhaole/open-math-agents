import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H1_R1
import Mathlib

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2.H3.R4.H1.R1.H2
-- Proves all remaining elementary properties of `hm` for all `m ≥ 4`:
--   1. Entry positivity `0 < hm b i j` (grounded/contracted Laplacian `PosDef`) and
--      upper bound `hm b i j ≤ (m + 3)^(m + 3)` (Hadamard inequality for PSD matrices).
--   2. Mean log-growth `(1/2)*(m+1)*log(m+1) ≤ (1/2^m) ∑ b, log(hm b 0 0)` via:
--      - `hm(snoc b true) 0 0 = 2*hm(b) 0 0 + hm(b) 1 0 ≥ 2*hm(b) 0 0`
--      - `hm(snoc b false) 0 0 ≥ (3/2)*(m+2)*hm(b) 0 0` via Schur complement, explicit
--        rank-1 PSD decomposition of `E = diag(v) - (1/(m+2)) v vᵀ`, Sylvester's determinant
--        identity, and Loewner order inversion against `(m + 3) I`.
--      - Base case `m = 4`: `89 ≤ hm b 0 0` for all `b : Fin 4 → Bool`, and `5^5 ≤ 89^2`.
--   3. Non-commutativity `hm(mkVec m []) * hm(mkVec m [false, false]) ≠ ...` via `(BMat^(m+1)) 0 1 > 0`.

section R4H1R1H2Helpers

open Finset Real Matrix

open Finset

private def hmDef {m : ℕ} (b : Fin m → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  let adj (i j : Fin (m + 3)) : Bool :=
    if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
    if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
    if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)
  let L : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
    if i = j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
  let dl {k} (f : Fin k → Fin (m + 3)) := (L.submatrix f f).det
  let s (i : Fin m) : Finset (Fin (m + 3)) :=
    if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
  ![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
    ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]

private def BMat : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 1]]
private def BiMat : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -1], ![-1, 2]]
private def inv2 (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]

private lemma mat2_eq {A C : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = C 0 0) (h01 : A 0 1 = C 0 1) (h10 : A 1 0 = C 1 0) (h11 : A 1 1 = C 1 1) :
    A = C := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mat2_mul_apply (A C : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (A * C) i j = A i 0 * C 0 j + A i 1 * C 1 j := by
  change ∑ k : Fin 2, A i k * C k j = _
  rw [Fin.sum_univ_two]

private lemma mat2_mul_eq (A C : Matrix (Fin 2) (Fin 2) ℤ) :
    A * C = ![![A 0 0 * C 0 0 + A 0 1 * C 1 0, A 0 0 * C 0 1 + A 0 1 * C 1 1],
              ![A 1 0 * C 0 0 + A 1 1 * C 1 0, A 1 0 * C 0 1 + A 1 1 * C 1 1]] := by
  apply mat2_eq <;> rw [mat2_mul_apply] <;> rfl

private lemma BMat_mul_BiMat : BMat * BiMat = 1 := by
  rw [mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat]

private lemma BiMat_mul_BMat : BiMat * BMat = 1 := by
  rw [mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat]

private lemma BMat_pow_mul_BiMat_pow (k : ℕ) : BMat ^ k * BiMat ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc BMat BiMat, BMat_mul_BiMat,
      Matrix.one_mul, ih]

private lemma inv2_mul_right {A : Matrix (Fin 2) (Fin 2) ℤ} (hd : A.det = 1) :
    inv2 A * A = 1 := by
  rw [Matrix.det_fin_two] at hd
  rw [mat2_mul_eq]
  apply mat2_eq <;> simp [inv2] <;> linarith

private lemma inv2_BMat_pow (k : ℕ) : inv2 (BMat ^ k) = BiMat ^ k := by
  have h1 : (BMat ^ k).det = 1 := by
    rw [Matrix.det_pow, show BMat.det = 1 by rw [Matrix.det_fin_two]; norm_num [BMat], one_pow]
  have hL : inv2 (BMat ^ k) * BMat ^ k = 1 := inv2_mul_right h1
  calc inv2 (BMat ^ k) = inv2 (BMat ^ k) * (BMat ^ k * BiMat ^ k) := by
          rw [BMat_pow_mul_BiMat_pow, Matrix.mul_one]
    _ = (inv2 (BMat ^ k) * BMat ^ k) * BiMat ^ k := (Matrix.mul_assoc _ _ _).symm
    _ = BiMat ^ k := by rw [hL, Matrix.one_mul]

/-- For a matrix `A` on `Fin (n + 1)` whose rows and columns both sum to `0`,
the principal minors omitting `0` and omitting `last n` are equal. -/
private lemma det_submatrix_succ_eq_castSucc {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0) :
    (A.submatrix Fin.succ Fin.succ).det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  cases n with
  | zero => simp
  | succ k =>
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      .of fun i j => if j = 0 then -1 else if i = j then 1 else 0
    have hE_det : E.det = -1 := by
      have htri : E.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i.1 < j.1 := hij
        simp only [E, Matrix.of_apply]
        have hj0 : j ≠ 0 := fun h => by subst h; simp at hlt
        have hij' : i ≠ j := fun h => by subst h; omega
        simp [hj0, hij']
      rw [Matrix.det_of_lowerTriangular E htri]
      rw [← Finset.mul_prod_erase univ (fun i => E i i) (Finset.mem_univ (0 : Fin (k + 1)))]
      have h1 : E 0 0 = -1 := by simp [E]
      have h2 : ∏ i ∈ univ.erase (0 : Fin (k + 1)), E i i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [E, Finset.ne_of_mem_erase hi]
      rw [h1, h2, mul_one]
    let σfun : Fin (k + 1) → Fin (k + 1) :=
      fun i => if _ : i.1 = k then 0 else ⟨i.1 + 1, by omega⟩
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective σfun
      (Finite.injective_iff_bijective.mp fun i j hij => by
        dsimp only [σfun] at hij
        by_cases hi : i.1 = k <;> by_cases hj : j.1 = k
        · exact Fin.ext (by omega)
        · rw [dif_pos hi, dif_neg hj] at hij
          have := congrArg Fin.val hij; simp at this
        · rw [dif_neg hi, dif_pos hj] at hij
          have := congrArg Fin.val hij; simp at this
        · rw [dif_neg hi, dif_neg hj] at hij
          have := congrArg Fin.val hij; simp at this; exact Fin.ext (by omega))
    have hσ_map : ∀ i : Fin (k + 1),
        (if σ i = 0 then Fin.last (k + 1) else Fin.castSucc (σ i)) = Fin.succ i := by
      intro i
      have hval : σ i = σfun i := rfl
      by_cases hi : i.1 = k
      · have h0 : σ i = 0 := by rw [hval]; dsimp [σfun]; rw [dif_pos hi]
        simp only [h0, ↓reduceIte]; exact Fin.ext (by simp [Fin.val_last, Fin.val_succ, hi])
      · have hne : σ i ≠ 0 := by
          rw [hval]; dsimp [σfun]; rw [dif_neg hi]
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne, ↓reduceIte]
        apply Fin.ext
        rw [Fin.val_castSucc, hval]; dsimp [σfun]; rw [dif_neg hi]
    have hcol_E : ∀ r c : Fin (k + 1),
        ∑ t : Fin (k + 1), A (Fin.castSucc r) (Fin.castSucc t) * E t c =
        if c = 0 then A (Fin.castSucc r) (Fin.last (k + 1)) else A (Fin.castSucc r) (Fin.castSucc c) := by
      intro r c
      by_cases hc : c = 0
      · subst hc
        simp only [E, Matrix.of_apply, ↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib]
        have hr := hrow (Fin.castSucc r)
        rw [Fin.sum_univ_castSucc] at hr; linarith
      · simp only [E, Matrix.of_apply, hc, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp
        · intro t _ htc; simp [htc]
        · intro h; exact absurd (Finset.mem_univ c) h
    have hrow_E : ∀ (c : Fin (k + 1)) (col : Fin (k + 2)),
        ∑ t : Fin (k + 1), E t c * A (Fin.castSucc t) col =
        if c = 0 then A (Fin.last (k + 1)) col else A (Fin.castSucc c) col := by
      intro c col
      by_cases hc : c = 0
      · subst hc
        simp only [E, Matrix.of_apply, ↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib]
        have hcc := hcol col
        rw [Fin.sum_univ_castSucc] at hcc; linarith
      · simp only [E, Matrix.of_apply, hc, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp
        · intro t _ htc; simp [htc]
        · intro h; exact absurd (Finset.mem_univ c) h
    have hmat : (E.transpose * A.submatrix Fin.castSucc Fin.castSucc * E).submatrix σ σ =
        A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ r : Fin (k + 1), (∑ t : Fin (k + 1), E t (σ i) * A (Fin.castSucc t) (Fin.castSucc r)) * E r (σ j)
          = ∑ t : Fin (k + 1), E t (σ i) *
              (∑ r : Fin (k + 1), A (Fin.castSucc t) (Fin.castSucc r) * E r (σ j)) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
        _ = ∑ t : Fin (k + 1), E t (σ i) *
              A (Fin.castSucc t) (if σ j = 0 then Fin.last (k + 1) else Fin.castSucc (σ j)) :=
            Finset.sum_congr rfl fun t _ => by rw [hcol_E t (σ j)]; split_ifs <;> rfl
        _ = ∑ t : Fin (k + 1), E t (σ i) * A (Fin.castSucc t) (Fin.succ j) := by rw [hσ_map j]
        _ = (if σ i = 0 then A (Fin.last (k + 1)) (Fin.succ j) else A (Fin.castSucc (σ i)) (Fin.succ j)) :=
            hrow_E (σ i) (Fin.succ j)
        _ = A (if σ i = 0 then Fin.last (k + 1) else Fin.castSucc (σ i)) (Fin.succ j) := by split_ifs <;> rfl
        _ = A (Fin.succ i) (Fin.succ j) := by rw [hσ_map i]
    rw [← hmat, show (E.transpose * A.submatrix Fin.castSucc Fin.castSucc * E).submatrix σ σ =
        Matrix.reindex σ.symm σ.symm (E.transpose * A.submatrix Fin.castSucc Fin.castSucc * E) from rfl,
      Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det]
    ring

/-- Expanding a `(k + 2) × (k + 2)` matrix whose last row and column are `(0, …, 0, -1, 2)`. -/
private lemma det_border_two {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (hdiag : A (Fin.last (k + 1)) (Fin.last (k + 1)) = 2)
    (hoff_r : ∀ j : Fin (k + 1), A (Fin.last (k + 1)) (Fin.castSucc j) = if j = Fin.last k then -1 else 0)
    (hoff_c : ∀ i : Fin (k + 1), A (Fin.castSucc i) (Fin.last (k + 1)) = if i = Fin.last k then -1 else 0) :
    A.det = 2 * (A.submatrix Fin.castSucc Fin.castSucc).det -
      (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
  rw [Matrix.det_succ_row A (Fin.last (k + 1)), Fin.sum_univ_castSucc]
  have hlast : (-1 : ℤ) ^ ((Fin.last (k + 1)).val + (Fin.last (k + 1)).val) *
      A (Fin.last (k + 1)) (Fin.last (k + 1)) *
      (A.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove).det =
      2 * (A.submatrix Fin.castSucc Fin.castSucc).det := by
    have hsign : (-1 : ℤ) ^ ((Fin.last (k + 1)).val + (Fin.last (k + 1)).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul, hdiag]
    congr 1; congr 1; ext i j; simp [Fin.succAbove_last]
  have hprev : ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((Fin.last (k + 1)).val + (Fin.castSucc j).val) *
      A (Fin.last (k + 1)) (Fin.castSucc j) *
      (A.submatrix (Fin.last (k + 1)).succAbove (Fin.castSucc j).succAbove).det =
      -(A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
    rw [Finset.sum_eq_single (Fin.last k)]
    · have hsign : (-1 : ℤ) ^ ((Fin.last (k + 1)).val + (Fin.castSucc (Fin.last k)).val) = -1 := by
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
      have hval : A (Fin.last (k + 1)) (Fin.castSucc (Fin.last k)) = -1 := by simp [hoff_r]
      rw [hsign, hval, show (-1 : ℤ) * (-1) = 1 by norm_num, one_mul]
      let M' := A.submatrix (Fin.last (k + 1)).succAbove (Fin.castSucc (Fin.last k)).succAbove
      change M'.det = -(A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det
      rw [Matrix.det_succ_column M' (Fin.last k)]
      rw [Finset.sum_eq_single (Fin.last k)]
      · have hsign2 : (-1 : ℤ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have hval2 : M' (Fin.last k) (Fin.last k) = -1 := by
          simp only [M', Matrix.submatrix_apply, Fin.succAbove_last]
          have hsc : (Fin.castSucc (Fin.last k)).succAbove (Fin.last k) = Fin.last (k + 1) := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hsc, hoff_c]; simp
        rw [hsign2, one_mul, hval2, neg_one_mul]
        congr 1; congr 1; ext i j
        simp only [M', Matrix.submatrix_apply, Function.comp_apply, Fin.succAbove_last]
        have h2 : (Fin.castSucc (Fin.last k)).succAbove (Fin.castSucc j) = Fin.castSucc (Fin.castSucc j) := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          rw [if_pos j.2]
        rw [h2]
      · intro i _ hi
        have hval2 : M' i (Fin.last k) = 0 := by
          simp only [M', Matrix.submatrix_apply, Fin.succAbove_last]
          have hsc : (Fin.castSucc (Fin.last k)).succAbove (Fin.last k) = Fin.last (k + 1) := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hsc, hoff_c, if_neg hi]
        simp [hval2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [hoff_r j, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprev, hlast]; ring

/-- Adding `1` to the `(last, last)` entry adds the top-left `k × k` minor. -/
private lemma det_add_last_diag {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (Matrix.of fun i j : Fin (k + 1) =>
      A i j + if i = Fin.last k ∧ j = Fin.last k then 1 else 0).det =
    A.det + (A.submatrix Fin.castSucc Fin.castSucc).det := by
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := .of fun i j =>
    A i j + if i = Fin.last k ∧ j = Fin.last k then 1 else 0
  change M'.det = _
  rw [Matrix.det_succ_row M' (Fin.last k), Matrix.det_succ_row A (Fin.last k)]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hpref : ∑ j : Fin k, (-1 : ℤ) ^ ((Fin.last k).val + (Fin.castSucc j).val) *
      M' (Fin.last k) (Fin.castSucc j) *
      (M'.submatrix (Fin.last k).succAbove (Fin.castSucc j).succAbove).det =
      ∑ j : Fin k, (-1 : ℤ) ^ ((Fin.last k).val + (Fin.castSucc j).val) *
      A (Fin.last k) (Fin.castSucc j) *
      (A.submatrix (Fin.last k).succAbove (Fin.castSucc j).succAbove).det := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : Fin.castSucc j ≠ Fin.last k := Fin.castSucc_ne_last j
    have h1 : M' (Fin.last k) (Fin.castSucc j) = A (Fin.last k) (Fin.castSucc j) := by
      simp [M', hj]
    have h2 : M'.submatrix (Fin.last k).succAbove (Fin.castSucc j).succAbove =
        A.submatrix (Fin.last k).succAbove (Fin.castSucc j).succAbove := by
      ext r c; have hr : (Fin.last k).succAbove r ≠ Fin.last k := Fin.succAbove_ne _ _
      simp [M', hr]
    rw [h1, h2]
  have hlast_sub : M'.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
      A.submatrix Fin.castSucc Fin.castSucc := by
    ext r c; have hr : (Fin.last k).succAbove r ≠ Fin.last k := Fin.succAbove_ne _ _
    simp [M', hr, Fin.succAbove_last]
  have hlast_subA : A.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
      A.submatrix Fin.castSucc Fin.castSucc := by
    ext r c; simp [Fin.succAbove_last]
  have hsign : (-1 : ℤ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [hpref, hlast_sub, hlast_subA, hsign, one_mul, one_mul]
  simp only [M', Matrix.of_apply, and_self, ↓reduceIte]
  ring

private lemma hm_snoc_true (m : ℕ) (hm : 2 ≤ m) (b : Fin m → Bool) :
    hmDef (Fin.snoc b true) = BMat * hmDef b := by
  let adj₁ (i j : Fin (m + 3)) : Bool :=
    if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
    if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
    if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)
  let adj₂ (i j : Fin (m + 4)) : Bool :=
    if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
    if hc : c = m + 3 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
    if (Fin.snoc b true : Fin (m + 1) → Bool) ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
    then decide (a = w) else decide (a ≠ w)
  let L₁ : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
    if i = j then #(univ.filter (adj₁ i ·)) else if adj₁ i j then -1 else 0
  let L₂ : Matrix (Fin (m + 4)) (Fin (m + 4)) ℤ := .of fun i j =>
    if i = j then #(univ.filter (adj₂ i ·)) else if adj₂ i j then -1 else 0
  have hadj₁_symm : ∀ i j, adj₁ i j = adj₁ j i := fun i j => by
    dsimp [adj₁]
    by_cases hij : i = j
    · subst hij; simp
    · rw [dif_neg hij, dif_neg (Ne.symm hij)]
      simp only [min_comm i.1 j.1, max_comm i.1 j.1]
  have hadj₂_symm : ∀ i j, adj₂ i j = adj₂ j i := fun i j => by
    dsimp [adj₂]
    by_cases hij : i = j
    · subst hij; simp
    · rw [dif_neg hij, dif_neg (Ne.symm hij)]
      simp only [min_comm i.1 j.1, max_comm i.1 j.1]
  have hadj_embed : ∀ i j : Fin (m + 2),
      adj₂ (Fin.castSucc (Fin.castSucc i)) (Fin.castSucc (Fin.castSucc j)) =
      adj₁ (Fin.castSucc i) (Fin.castSucc j) := by
    intro i j
    dsimp [adj₁, adj₂]
    by_cases hij : i = j
    · subst hij; simp
    · have hne1 : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective _ h)
      have hne2 : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.castSucc j) :=
        fun h => hne1 (Fin.castSucc_injective _ h)
      rw [dif_neg hne2, dif_neg hne1]
      have hc1 : max i.1 j.1 ≠ m + 3 := by omega
      have hc2 : max i.1 j.1 ≠ m + 2 := by omega
      simp only [Fin.val_castSucc, hc1, hc2, ↓reduceDIte]
      by_cases hc3 : max i.1 j.1 = 1
      · simp [hc3]
      · simp only [hc3, ↓reduceDIte]
        have hlt : max i.1 j.1 - 2 < m := by omega
        have hsnoc : (Fin.snoc b true : Fin (m + 1) → Bool) ⟨max i.1 j.1 - 2, by omega⟩ =
            b ⟨max i.1 j.1 - 2, hlt⟩ := by
          have : (⟨max i.1 j.1 - 2, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨max i.1 j.1 - 2, hlt⟩ := rfl
          rw [this, Fin.snoc_castSucc]
        simp only [hsnoc]
  have hadj₂_m2 : ∀ i : Fin (m + 4),
      adj₂ ⟨m + 2, by omega⟩ i = decide (i.1 = m + 1 ∨ i.1 = m + 3) := by
    intro i
    dsimp [adj₂]
    by_cases hi : (⟨m + 2, by omega⟩ : Fin (m + 4)) = i
    · rw [dif_pos hi]; have hval : i.1 = m + 2 := (congrArg Fin.val hi).symm; simp [hval]
    · rw [dif_neg hi]
      have hne : i.1 ≠ m + 2 := fun h => hi (Fin.ext h.symm)
      by_cases hi3 : i.1 = m + 3
      · have hmax : max (m + 2) i.1 = m + 3 := by omega
        simp [hmax, hi3]
      · have hlt : i.1 < m + 2 := by omega
        have hmax : max (m + 2) i.1 = m + 2 := max_eq_left hlt.le
        have hmin : min (m + 2) i.1 = i.1 := min_eq_right hlt.le
        have hc1 : m + 2 ≠ m + 3 := by omega
        have hc2 : m + 2 ≠ 1 := by omega
        have hw : (if m + 2 = 2 then 0 else m + 2 - 1) = m + 1 := by rw [if_neg (by omega)]; omega
        have hsnoc : (Fin.snoc b true : Fin (m + 1) → Bool) ⟨m + 2 - 2, by omega⟩ = true := by
          have : (⟨m + 2 - 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.val_last])
          rw [this, Fin.snoc_last]
        simp only [hmax, hmin, hc1, hc2, ↓reduceDIte, hw, hi3, or_false]
        rw [if_pos hsnoc]
  have hadj₂_last : ∀ i : Fin (m + 3), adj₂ (Fin.castSucc i) (Fin.last (m + 3)) = true := by
    intro i; dsimp [adj₂]
    rw [dif_neg (Fin.castSucc_ne_last i)]
    have hmax : max i.1 (m + 3) = m + 3 := max_eq_right (by omega)
    simp [Fin.val_last, hmax]
  have hadj₁_last : ∀ i : Fin (m + 2), adj₁ (Fin.castSucc i) (Fin.last (m + 2)) = true := by
    intro i; dsimp [adj₁]
    rw [dif_neg (Fin.castSucc_ne_last i)]
    have hmax : max i.1 (m + 2) = m + 2 := max_eq_right (by omega)
    simp [Fin.val_last, hmax]
  have hL_embed : ∀ i j : Fin (m + 2),
      L₂ (Fin.castSucc (Fin.castSucc i)) (Fin.castSucc (Fin.castSucc j)) =
      L₁ (Fin.castSucc i) (Fin.castSucc j) + if i = Fin.last (m + 1) ∧ j = Fin.last (m + 1) then 1 else 0 := by
    intro i j
    simp only [L₁, L₂, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, and_self]
      have hdeg₂ : #(univ.filter (fun x => adj₂ (Fin.castSucc (Fin.castSucc i)) x = true)) =
          #(univ.filter (fun t : Fin (m + 2) => adj₁ (Fin.castSucc i) (Fin.castSucc t) = true)) +
          (if adj₂ (Fin.castSucc (Fin.castSucc i)) ⟨m + 2, by omega⟩ then 1 else 0) + 1 := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.card_filter]
        have hlast : adj₂ (Fin.castSucc (Fin.castSucc i)) (Fin.last (m + 3)) = true :=
          hadj₂_last (Fin.castSucc i)
        simp only [hlast, ↓reduceIte, hadj_embed i]
        rfl
      have hdeg₁ : #(univ.filter (fun x => adj₁ (Fin.castSucc i) x = true)) =
          #(univ.filter (fun t : Fin (m + 2) => adj₁ (Fin.castSucc i) (Fin.castSucc t) = true)) + 1 := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp [hadj₁_last i]
      have hmid : adj₂ (Fin.castSucc (Fin.castSucc i)) ⟨m + 2, by omega⟩ =
          decide (i = Fin.last (m + 1)) := by
        rw [hadj₂_symm, hadj₂_m2]
        simp only [Fin.val_castSucc, Fin.ext_iff, Fin.val_last]
        have : i.1 ≠ m + 3 := by omega
        simp [this]
      rw [hdeg₂, hdeg₁, hmid]
      by_cases hi : i = Fin.last (m + 1) <;> simp [hi] <;> ring
    · have hne1 : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective _ h)
      have hne2 : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.castSucc j) :=
        fun h => hne1 (Fin.castSucc_injective _ h)
      have hnot : ¬ (i = Fin.last (m + 1) ∧ j = Fin.last (m + 1)) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hne1, hne2, hnot, hadj_embed i j]
  have hL₂_m2_diag : L₂ ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = 2 := by
    simp only [L₂, Matrix.of_apply, ↓reduceIte]
    have : (univ.filter (fun x => adj₂ ⟨m + 2, by omega⟩ x = true)) = {⟨m + 1, by omega⟩, ⟨m + 3, by omega⟩} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj₂_m2, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rw [this, Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this)]
    norm_num
  have hL₂_m2_off : ∀ j : Fin (m + 2),
      L₂ ⟨m + 2, by omega⟩ (Fin.castSucc (Fin.castSucc j)) = if j = Fin.last (m + 1) then -1 else 0 := by
    intro j
    have hne : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ Fin.castSucc (Fin.castSucc j) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [L₂, Matrix.of_apply, hne, ↓reduceIte, hadj₂_m2, Fin.val_castSucc]
    by_cases hj : j = Fin.last (m + 1)
    · subst hj; simp [Fin.val_last]
    · have h1 : j.1 ≠ m + 1 := fun h => hj (Fin.ext (by simp [Fin.val_last, h]))
      have h2 : j.1 ≠ m + 3 := by omega
      simp [hj, h1, h2]
  have hL₁_symm : ∀ i j, L₁ i j = L₁ j i := fun i j => by
    simp only [L₁, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, hadj₁_symm i j]
  have hL₂_symm : ∀ i j, L₂ i j = L₂ j i := fun i j => by
    simp only [L₂, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, hadj₂_symm i j]
  have hL_row_aux : ∀ {n : ℕ} (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) →
      ∀ i, ∑ j, (if i = j then (#(univ.filter (fun x => adj i x = true)) : ℤ) else if adj i j then -1 else 0) = 0 := by
    intro n adj hself i
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i), if_pos rfl]
    have hsum : ∑ j ∈ univ.erase i, (if i = j then (#(univ.filter (fun x => adj i x = true)) : ℤ) else if adj i j then -1 else 0) =
        -(#(univ.filter (fun x => adj i x = true)) : ℤ) := by
      calc ∑ j ∈ univ.erase i, _
          = ∑ j ∈ univ.erase i, (if adj i j then (-1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
        _ = ∑ j : Fin n, (if adj i j then (-1 : ℤ) else 0) := by
            rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]; simp [hself i]
        _ = -(#(univ.filter (fun x => adj i x = true)) : ℤ) := by
            rw [Finset.card_filter]; push_cast
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by cases adj i j <;> simp
    rw [hsum]; ring
  have hL₁_row : ∀ i, ∑ j, L₁ i j = 0 := hL_row_aux adj₁ (fun i => by simp [adj₁])
  have hL₂_row : ∀ i, ∑ j, L₂ i j = 0 := hL_row_aux adj₂ (fun i => by simp [adj₂])
  have hL₁_col : ∀ j, ∑ i, L₁ i j = 0 := fun j => by simp_rw [hL₁_symm _ j]; exact hL₁_row j
  have hL₂_col : ∀ j, ∑ i, L₂ i j = 0 := fun j => by simp_rw [hL₂_symm _ j]; exact hL₂_row j
  let a00 := (L₁.submatrix (fun i : Fin (m + 1) => (⟨i.1 + 2, by omega⟩ : Fin (m + 3)))
      (fun i : Fin (m + 1) => (⟨i.1 + 2, by omega⟩ : Fin (m + 3)))).det
  let a01 := (L₁.submatrix (fun i : Fin (m + 2) => (⟨i.1 + 1, by omega⟩ : Fin (m + 3)))
      (fun i : Fin (m + 2) => (⟨i.1 + 1, by omega⟩ : Fin (m + 3)))).det
  let s₁ (i : Fin m) : Finset (Fin (m + 3)) :=
    if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
  let a10 := (Matrix.of fun i j : Fin m => ∑ r ∈ s₁ i, ∑ t ∈ s₁ j, L₁ r t).det
  let a11 := (L₁.submatrix (fun i : Fin (m + 1) => (⟨i.1, by omega⟩ : Fin (m + 3)))
      (fun i : Fin (m + 1) => (⟨i.1, by omega⟩ : Fin (m + 3)))).det
  have h01_old : (L₁.submatrix Fin.castSucc Fin.castSucc).det = a01 := by
    rw [← det_submatrix_succ_eq_castSucc L₁ hL₁_row hL₁_col]; rfl
  have h11_new : (L₂.submatrix (fun i : Fin (m + 2) => (⟨i.1, by omega⟩ : Fin (m + 4)))
      (fun i : Fin (m + 2) => (⟨i.1, by omega⟩ : Fin (m + 4)))).det = a01 + a11 := by
    have hmat : L₂.submatrix (fun i : Fin (m + 2) => (⟨i.1, by omega⟩ : Fin (m + 4)))
        (fun i : Fin (m + 2) => (⟨i.1, by omega⟩ : Fin (m + 4))) =
        .of fun i j : Fin (m + 2) => L₁.submatrix Fin.castSucc Fin.castSucc i j +
          if i = Fin.last (m + 1) ∧ j = Fin.last (m + 1) then 1 else 0 := by
      ext i j; exact hL_embed i j
    rw [hmat, det_add_last_diag (L₁.submatrix Fin.castSucc Fin.castSucc), h01_old]; rfl
  have h01_new : (L₂.submatrix (fun i : Fin (m + 3) => (⟨i.1 + 1, by omega⟩ : Fin (m + 4)))
      (fun i : Fin (m + 3) => (⟨i.1 + 1, by omega⟩ : Fin (m + 4)))).det = 2 * a01 + a11 := by
    have hcof := det_submatrix_succ_eq_castSucc L₂ hL₂_row hL₂_col
    have hsub : L₂.submatrix (fun i : Fin (m + 3) => (⟨i.1 + 1, by omega⟩ : Fin (m + 4)))
        (fun i : Fin (m + 3) => (⟨i.1 + 1, by omega⟩ : Fin (m + 4))) = L₂.submatrix Fin.succ Fin.succ := rfl
    rw [hsub, hcof]
    have hlast_eq : (Fin.castSucc (Fin.last (m + 2)) : Fin (m + 4)) = ⟨m + 2, by omega⟩ := rfl
    have hbd := det_border_two (L₂.submatrix Fin.castSucc Fin.castSucc)
      (by simp only [Matrix.submatrix_apply, hlast_eq]; exact hL₂_m2_diag)
      (fun j => by simp only [Matrix.submatrix_apply, hlast_eq]; exact hL₂_m2_off j)
      (fun i => by simp only [Matrix.submatrix_apply, hlast_eq]; rw [hL₂_symm]; exact hL₂_m2_off i)
    rw [hbd]
    have hA : ((L₂.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det = a01 + a11 := by
      rw [← h11_new]; congr 1
    have hB : ((L₂.submatrix Fin.castSucc Fin.castSucc).submatrix
        (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det = a11 := by
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      have h := hL_embed (Fin.castSucc i) (Fin.castSucc j)
      have hne : Fin.castSucc i ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
      simp only [hne, false_and, ↓reduceIte, add_zero] at h
      exact h
    rw [hA, hB]; ring
  -- Contracted Laplacians K₁ (Fin (m+2)) and K₂ (Fin (m+3))
  let s₁f (i : Fin (m + 2)) : Finset (Fin (m + 3)) :=
    if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
  let s₂f (i : Fin (m + 3)) : Finset (Fin (m + 4)) :=
    if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
  let K₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j => ∑ r ∈ s₁f i, ∑ t ∈ s₁f j, L₁ r t
  let K₂ : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j => ∑ r ∈ s₂f i, ∑ t ∈ s₂f j, L₂ r t
  have hs₁_part : ∀ f : Fin (m + 3) → ℤ, ∑ i : Fin (m + 2), ∑ r ∈ s₁f i, f r = ∑ r : Fin (m + 3), f r := by
    intro f
    rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m + 2), Fin.sum_univ_succ (n := m + 1)]
    have h0 : ∑ r ∈ s₁f 0, f r = f 0 + f 1 := by
      dsimp [s₁f]
      exact Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)
    have hrest : ∑ i : Fin (m + 1), ∑ r ∈ s₁f i.succ, f r = ∑ i : Fin (m + 1), f i.succ.succ :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [s₁f]
        exact Finset.sum_singleton _ _
    rw [h0, hrest, Fin.succ_zero_eq_one]; ring
  have hs₂_part : ∀ f : Fin (m + 4) → ℤ, ∑ i : Fin (m + 3), ∑ r ∈ s₂f i, f r = ∑ r : Fin (m + 4), f r := by
    intro f
    rw [Fin.sum_univ_succ (n := m + 2), Fin.sum_univ_succ (n := m + 3), Fin.sum_univ_succ (n := m + 2)]
    have h0 : ∑ r ∈ s₂f 0, f r = f 0 + f 1 := by
      dsimp [s₂f]
      exact Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)
    have hrest : ∑ i : Fin (m + 2), ∑ r ∈ s₂f i.succ, f r = ∑ i : Fin (m + 2), f i.succ.succ :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [s₂f]
        exact Finset.sum_singleton _ _
    rw [h0, hrest, Fin.succ_zero_eq_one]; ring
  have hK₁_row : ∀ i, ∑ j, K₁ i j = 0 := fun i => by
    simp only [K₁, Matrix.of_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_; rw [hs₁_part]; exact hL₁_row r
  have hK₂_row : ∀ i, ∑ j, K₂ i j = 0 := fun i => by
    simp only [K₂, Matrix.of_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_; rw [hs₂_part]; exact hL₂_row r
  have hK₁_symm : ∀ i j, K₁ i j = K₁ j i := fun i j => by
    simp only [K₁, Matrix.of_apply]
    exact (Finset.sum_comm (s := s₁f i) (t := s₁f j) (f := fun r t => L₁ r t)).trans
      (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => hL₁_symm r t)
  have hK₂_symm : ∀ i j, K₂ i j = K₂ j i := fun i j => by
    simp only [K₂, Matrix.of_apply]
    exact (Finset.sum_comm (s := s₂f i) (t := s₂f j) (f := fun r t => L₂ r t)).trans
      (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => hL₂_symm r t)
  have hK₁_col : ∀ j, ∑ i, K₁ i j = 0 := fun j => by simp_rw [hK₁_symm _ j]; exact hK₁_row j
  have hK₂_col : ∀ j, ∑ i, K₂ i j = 0 := fun j => by simp_rw [hK₂_symm _ j]; exact hK₂_row j
  have hL_emb0 : ∀ (a b : Fin (m + 2)), a ≠ Fin.last (m + 1) →
      L₂ (Fin.castSucc (Fin.castSucc a)) (Fin.castSucc (Fin.castSucc b)) = L₁ (Fin.castSucc a) (Fin.castSucc b) := by
    intro a b ha; have h := hL_embed a b; simp only [ha, false_and, ↓reduceIte, add_zero] at h; exact h
  have hL_emb0' : ∀ (a b : Fin (m + 2)), b ≠ Fin.last (m + 1) →
      L₂ (Fin.castSucc (Fin.castSucc a)) (Fin.castSucc (Fin.castSucc b)) = L₁ (Fin.castSucc a) (Fin.castSucc b) := by
    intro a b hb; have h := hL_embed a b; simp only [hb, and_false, ↓reduceIte, add_zero] at h; exact h
  have hK_embed : ∀ i j : Fin (m + 1),
      K₂ (Fin.castSucc (Fin.castSucc i)) (Fin.castSucc (Fin.castSucc j)) =
      K₁ (Fin.castSucc i) (Fin.castSucc j) + if i = Fin.last m ∧ j = Fin.last m then 1 else 0 := by
    intro i j
    simp only [K₁, K₂, Matrix.of_apply]
    have hpair_ne1 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hpair_ne2 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have ha : ∀ a : Fin 2, (⟨a.1, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
      intro a h; have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · have hnil : i ≠ Fin.last m := fun h => by subst h; simp [Fin.val_last] at hi0; omega
        simp only [s₁f, s₂f, Fin.val_castSucc, hi0, hj0, ↓reduceIte, hnil, false_and, add_zero]
        rw [Finset.sum_pair hpair_ne2, Finset.sum_pair hpair_ne1]
        simp_rw [Finset.sum_pair hpair_ne2, Finset.sum_pair hpair_ne1]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (hL_emb0 ⟨0, by omega⟩ ⟨0, by omega⟩ (ha 0)) (hL_emb0 ⟨0, by omega⟩ ⟨1, by omega⟩ (ha 0)))
          (congrArg₂ (· + ·) (hL_emb0 ⟨1, by omega⟩ ⟨0, by omega⟩ (ha 1)) (hL_emb0 ⟨1, by omega⟩ ⟨1, by omega⟩ (ha 1)))
      · have hnil : i ≠ Fin.last m := fun h => by subst h; simp [Fin.val_last] at hi0; omega
        simp only [s₁f, s₂f, Fin.val_castSucc, hi0, hj0, ↓reduceIte, hnil, false_and, add_zero, Finset.sum_singleton]
        rw [Finset.sum_pair hpair_ne2, Finset.sum_pair hpair_ne1]
        exact congrArg₂ (· + ·)
          (hL_emb0 ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ (ha 0))
          (hL_emb0 ⟨1, by omega⟩ ⟨j.1 + 1, by omega⟩ (ha 1))
    · by_cases hj0 : j.1 = 0
      · have hnjl : j ≠ Fin.last m := fun h => by subst h; simp [Fin.val_last] at hj0; omega
        simp only [s₁f, s₂f, Fin.val_castSucc, hi0, hj0, ↓reduceIte, hnjl, and_false, add_zero, Finset.sum_singleton]
        rw [Finset.sum_pair hpair_ne2, Finset.sum_pair hpair_ne1]
        exact congrArg₂ (· + ·)
          (hL_emb0' ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ (ha 0))
          (hL_emb0' ⟨i.1 + 1, by omega⟩ ⟨1, by omega⟩ (ha 1))
      · simp only [s₁f, s₂f, Fin.val_castSucc, hi0, hj0, ↓reduceIte, Finset.sum_singleton]
        have he := hL_embed ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        have hiff : ((⟨i.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) ∧
            (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1)) ↔ (i = Fin.last m ∧ j = Fin.last m) := by
          simp only [Fin.ext_iff, Fin.val_last]; omega
        rw [if_congr hiff rfl rfl] at he
        exact he
  have hK₂_m2_diag : K₂ (Fin.castSucc (Fin.last (m + 1))) (Fin.castSucc (Fin.last (m + 1))) = 2 := by
    simp only [K₂, Matrix.of_apply, s₂f, Fin.val_castSucc, Fin.val_last, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Finset.sum_singleton]
    exact hL₂_m2_diag
  have hK₂_m2_off : ∀ j : Fin (m + 1),
      K₂ (Fin.castSucc (Fin.last (m + 1))) (Fin.castSucc (Fin.castSucc j)) = if j = Fin.last m then -1 else 0 := by
    intro j
    simp only [K₂, Matrix.of_apply, s₂f, Fin.val_castSucc, Fin.val_last, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Finset.sum_singleton]
    have hpair_ne2 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    by_cases hj0 : j.1 = 0
    · have hnj : j ≠ Fin.last m := fun h => by subst h; simp [Fin.val_last] at hj0; omega
      simp only [hj0, ↓reduceIte, hnj]
      rw [Finset.sum_pair hpair_ne2]
      have h0 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by intro h; have := congrArg Fin.val h; simp [Fin.val_last] at this
      have h1 : (⟨1, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by intro h; have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
      have e0 := hL₂_m2_off ⟨0, by omega⟩; rw [if_neg h0] at e0
      have e1 := hL₂_m2_off ⟨1, by omega⟩; rw [if_neg h1] at e1
      exact (congrArg₂ (· + ·) e0 e1).trans rfl
    · simp only [hj0, ↓reduceIte, Finset.sum_singleton]
      have e := hL₂_m2_off ⟨j.1 + 1, by omega⟩
      have hiff : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) ↔ j = Fin.last m := by
        simp only [Fin.ext_iff, Fin.val_last]; omega
      rw [if_congr hiff rfl rfl] at e
      exact e
  have h00_old : (K₁.submatrix Fin.castSucc Fin.castSucc).det = a00 := by
    rw [← det_submatrix_succ_eq_castSucc K₁ hK₁_row hK₁_col]
    congr 1; ext i j
    have hsi : s₁f i.succ = {⟨i.1 + 2, by omega⟩} := by
      dsimp [s₁f]
    have hsj : s₁f j.succ = {⟨j.1 + 2, by omega⟩} := by
      dsimp [s₁f]
    simp only [Matrix.submatrix_apply, K₁, Matrix.of_apply, hsi, hsj, Finset.sum_singleton]
  have h10_new : (Matrix.of fun i j : Fin (m + 1) =>
      ∑ r ∈ (if i.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 4))) else {⟨i.1 + 1, by omega⟩}),
      ∑ t ∈ (if j.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 4))) else {⟨j.1 + 1, by omega⟩}),
      L₂ r t).det = a00 + a10 := by
    have hmat : (Matrix.of fun i j : Fin (m + 1) =>
      ∑ r ∈ (if i.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 4))) else {⟨i.1 + 1, by omega⟩}),
      ∑ t ∈ (if j.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 4))) else {⟨j.1 + 1, by omega⟩}),
      L₂ r t) = .of fun i j : Fin (m + 1) => K₁.submatrix Fin.castSucc Fin.castSucc i j +
        if i = Fin.last m ∧ j = Fin.last m then 1 else 0 := by
      ext i j; exact hK_embed i j
    rw [hmat, det_add_last_diag (K₁.submatrix Fin.castSucc Fin.castSucc), h00_old]; rfl
  have h00_new : (L₂.submatrix (fun i : Fin (m + 2) => (⟨i.1 + 2, by omega⟩ : Fin (m + 4)))
      (fun i : Fin (m + 2) => (⟨i.1 + 2, by omega⟩ : Fin (m + 4)))).det = 2 * a00 + a10 := by
    have hsub : L₂.submatrix (fun i : Fin (m + 2) => (⟨i.1 + 2, by omega⟩ : Fin (m + 4)))
        (fun i : Fin (m + 2) => (⟨i.1 + 2, by omega⟩ : Fin (m + 4))) = K₂.submatrix Fin.succ Fin.succ := by
      ext i j
      have hsi : s₂f i.succ = {⟨i.1 + 2, by omega⟩} := by
        dsimp [s₂f]
      have hsj : s₂f j.succ = {⟨j.1 + 2, by omega⟩} := by
        dsimp [s₂f]
      simp only [Matrix.submatrix_apply, K₂, Matrix.of_apply, hsi, hsj, Finset.sum_singleton]
    rw [hsub, det_submatrix_succ_eq_castSucc K₂ hK₂_row hK₂_col]
    have hbd := det_border_two (K₂.submatrix Fin.castSucc Fin.castSucc)
      hK₂_m2_diag hK₂_m2_off
      (fun i => by simp only [Matrix.submatrix_apply]; rw [hK₂_symm]; exact hK₂_m2_off i)
    rw [hbd]
    have hA : ((K₂.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det = a00 + a10 := by
      rw [← h10_new]; congr 1
    have hB : ((K₂.submatrix Fin.castSucc Fin.castSucc).submatrix
        (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det = a10 := by
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      have h := hK_embed (Fin.castSucc i) (Fin.castSucc j)
      have hne : Fin.castSucc i ≠ Fin.last m := Fin.castSucc_ne_last i
      simp only [hne, false_and, ↓reduceIte, add_zero] at h
      exact h
    rw [hA, hB]; ring
  have hhm00 : hmDef b 0 0 = a00 := rfl
  have hhm01 : hmDef b 0 1 = a01 := rfl
  have hhm10 : hmDef b 1 0 = a10 := rfl
  have hhm11 : hmDef b 1 1 = a11 := rfl
  have hB00 : BMat 0 0 = 2 := rfl
  have hB01 : BMat 0 1 = 1 := rfl
  have hB10 : BMat 1 0 = 1 := rfl
  have hB11 : BMat 1 1 = 1 := rfl
  rw [mat2_mul_eq]
  apply mat2_eq
  · exact h00_new.trans (by change 2 * a00 + a10 = BMat 0 0 * hmDef b 0 0 + BMat 0 1 * hmDef b 1 0; rw [hB00, hB01, hhm00, hhm10]; ring)
  · exact h01_new.trans (by change 2 * a01 + a11 = BMat 0 0 * hmDef b 0 1 + BMat 0 1 * hmDef b 1 1; rw [hB00, hB01, hhm01, hhm11]; ring)
  · exact h10_new.trans (by change a00 + a10 = BMat 1 0 * hmDef b 0 0 + BMat 1 1 * hmDef b 1 0; rw [hB10, hB11, hhm00, hhm10]; ring)
  · exact h11_new.trans (by change a01 + a11 = BMat 1 0 * hmDef b 0 1 + BMat 1 1 * hmDef b 1 1; rw [hB10, hB11, hhm01, hhm11]; ring)

private def mkVec (m : ℕ) (pre : List Bool) : Fin m → Bool :=
  fun i => pre.getD i.1 true

private lemma mkVec_snoc_true (m : ℕ) (pre : List Bool) (hlen : pre.length ≤ m) :
    Fin.snoc (mkVec m pre) true = mkVec (m + 1) pre := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]; dsimp only [mkVec]
    rw [Fin.val_last, List.getD_eq_default pre true hlen]
  · intro j; rw [Fin.snoc_castSucc]; rfl

private lemma hm_mkVec_eq (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (pre : List Bool) (hlen : pre.length ≤ k) :
    hmDef (mkVec m pre) = BMat ^ (m - k) * hmDef (mkVec k pre) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [← mkVec_snoc_true n pre (le_trans hlen hkn), hm_snoc_true n (le_trans hk hkn), ih]
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ', Matrix.mul_assoc]

-- Fast pure-List computable determinant for concrete small integer matrices (m = 2, 3, 4)
private def detC : ∀ {n : ℕ}, (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | _ + 1, A => ∑ j : Fin (_ + 1), (-1 : ℤ) ^ j.1 * A 0 j * detC (fun i k => A i.succ (j.succAbove k))

private lemma det_eq_detC : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.det = detC A
  | 0, A => by simp [detC]
  | n + 1, A => by
    rw [Matrix.det_succ_row_zero]
    change ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * A 0 j * (A.submatrix Fin.succ j.succAbove).det =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * A 0 j * detC (fun i k => A i.succ (j.succAbove k))
    exact Finset.sum_congr rfl fun j _ => by
      congr 1; exact det_eq_detC (A.submatrix Fin.succ j.succAbove)

-- Pure computable version of hmDef using explicit List-based adjacency (zero Classical)
private def hmComp (m : ℕ) (b : Fin m → Bool) : (ℤ × ℤ × ℤ × ℤ) :=
  let adj (i j : Fin (m + 3)) : Bool :=
    if h : i.1 = j.1 then false else
    let a := min i.1 j.1; let c := max i.1 j.1
    if hc : c = m + 2 then true else if hc1 : c = 1 then false else
    let w := if c = 2 then 0 else c - 1
    if b ⟨c - 2, by omega⟩ then decide (a = w) else decide (a ≠ w)
  let L (i j : Fin (m + 3)) : ℤ :=
    if i.1 = j.1 then ((List.finRange (m + 3)).countP (adj i ·) : ℤ) else if adj i j then -1 else 0
  let s (i : Fin m) : List (Fin (m + 3)) :=
    if i.1 = 0 then [⟨0, by omega⟩, ⟨1, by omega⟩] else [⟨i.1 + 1, by omega⟩]
  (detC (fun i j : Fin (m + 1) => L ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩),
   detC (fun i j : Fin (m + 2) => L ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩),
   detC (fun i j : Fin m => ((s i).map fun r => ((s j).map fun t => L r t).sum).sum),
   detC (fun i j : Fin (m + 1) => L ⟨i.1, by omega⟩ ⟨j.1, by omega⟩))

private lemma hmDef_eq_hmComp (m : ℕ) (b : Fin m → Bool) :
    hmDef b = let p := hmComp m b; ![![p.1, p.2.1], ![p.2.2.1, p.2.2.2]] := by
  have hcount : ∀ (f : Fin (m + 3) → Bool), #(univ.filter (fun x => f x = true)) = (List.finRange (m + 3)).countP f := by
    intro f
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.finRange (m + 3)).filter f).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp [List.mem_filter, List.mem_finRange]
  have hsum_L : ∀ (a c : Fin (m + 3)) (g : Fin (m + 3) → ℤ),
      a ≠ c → ∑ x ∈ ({a, c} : Finset (Fin (m + 3))), g x = ([a, c].map g).sum := by
    intro a c g hne; rw [Finset.sum_pair hne]; simp
  have hL_eq : ∀ i j : Fin (m + 3),
      (if i = j then (#(univ.filter (fun x =>
        (if hij : i = x then false else let a := min i.1 x.1; let c := max i.1 x.1
         if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
         if b ⟨c - 2, by have : i.1 ≠ x.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)) = true)) : ℤ)
       else if (if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
         if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
         if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)) = true
       then -1 else 0) =
      (let adj (u v : Fin (m + 3)) : Bool :=
        if h : u.1 = v.1 then false else let a := min u.1 v.1; let c := max u.1 v.1
        if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
        if b ⟨c - 2, by omega⟩ then decide (a = w) else decide (a ≠ w)
       if i.1 = j.1 then ((List.finRange (m + 3)).countP (adj i ·) : ℤ) else if adj i j then -1 else 0) := by
    intro i j
    have hadj_eq : ∀ u v : Fin (m + 3),
        (if huv : u = v then false else let a := min u.1 v.1; let c := max u.1 v.1
         if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
         if b ⟨c - 2, by have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)) =
        (if h : u.1 = v.1 then false else let a := min u.1 v.1; let c := max u.1 v.1
         if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
         if b ⟨c - 2, by omega⟩ then decide (a = w) else decide (a ≠ w)) := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      · have hv : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        simp only [huv, hv, ↓reduceDIte]
    simp_rw [hadj_eq, hcount]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.1 ≠ j.1 := fun hh => h (Fin.ext hh); simp [h, hv]
  apply mat2_eq <;> (dsimp only [hmDef, hmComp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rw [det_eq_detC]; congr 1; funext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply])
  · exact hL_eq _ _
  · exact hL_eq _ _
  · rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => hL_eq r t]
    have hne01 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simp only [hi, hj, ↓reduceIte]
      rw [Finset.sum_pair hne01]
      simp_rw [Finset.sum_pair hne01]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · simp only [hi, hj, ↓reduceIte, Finset.sum_singleton]
      rw [Finset.sum_pair hne01]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · simp only [hi, hj, ↓reduceIte, Finset.sum_singleton]
      rw [Finset.sum_pair hne01]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · simp only [hi, hj, ↓reduceIte, Finset.sum_singleton,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · exact hL_eq _ _

private def mk2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := ![![a, b], ![c, d]]

private lemma hm_M11 : hmDef (mkVec 2 []) = BMat ^ 3 := by
  rw [hmDef_eq_hmComp, show hmComp 2 (mkVec 2 []) = (13, 8, 8, 5) by decide]
  have hB3 : BMat ^ 3 = mk2 13 8 8 5 := by
    rw [pow_succ BMat 2, pow_succ BMat 1, pow_one, mat2_mul_eq, mat2_mul_eq]
    apply mat2_eq <;> norm_num [BMat, mk2]
  rw [hB3]; rfl

private lemma hm_M20 : hmDef (mkVec 2 [false, false]) = mk2 19 21 9 10 := by
  rw [hmDef_eq_hmComp, show hmComp 2 (mkVec 2 [false, false]) = (19, 21, 9, 10) by decide]; rfl


private lemma sum_elim_dotProduct {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (x₁ x₂ : α → R) (y₁ y₂ : β → R) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fin_sum_succ_split {s : ℕ} (hs : 1 ≤ s) (f : Fin s → ℝ) :
    ∑ u : Fin s, f u = f ⟨0, by omega⟩ + ∑ h : Fin (s - 1), f ⟨h.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Fin.sum_univ_succ]; rfl

/-- Elementary Hadamard inequality for real positive semidefinite matrices. -/
private lemma posSemidef_det_le_prod_diag : ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ),
    Q.PosSemidef → Q.det ≤ ∏ i : Fin n, Q i i
  | 0, Q, _ => by simp
  | n + 1, Q, hQ => by
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl ()) Sum.inr
        left_inv := fun x => by cases x with | inl u => cases u; rfl | inr i => simp
        right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
    have hQe : (Q.submatrix e e).PosSemidef := hQ.submatrix e
    have hQ_dp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2
    have hQe_dp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQe).2
    have hdet_eq : (Q.submatrix e e).det = Q.det := Matrix.det_reindex_self e.symm Q
    have hQ00_nn : 0 ≤ Q 0 0 := by
      have := hQ_dp (Pi.single 0 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    have hdiag_nn : ∀ i : Fin (n + 1), 0 ≤ Q i i := fun i => by
      have := hQ_dp (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    by_cases h0 : Q 0 0 = 0
    · have hrow0 : ∀ j : Fin (n + 1), Q 0 j = 0 := by
        intro j
        by_contra hj
        have hsym : Q j 0 = Q 0 j := by
          have := congr_fun (congr_fun hQ.1 0) j
          simpa using this
        have hpos : ∀ t : ℝ, 0 ≤ 2 * Q 0 j * t + Q j j := by
          intro t
          let v : Fin (n + 1) → ℝ := t • Pi.single 0 1 + Pi.single j 1
          have hv := hQ_dp v
          have heval : star v ⬝ᵥ Q.mulVec v =
              t ^ 2 * Q 0 0 + t * (Q 0 j + Q j 0) + Q j j := by
            simp only [v, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
              add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              single_dotProduct, dotProduct_single, mul_one, Matrix.mulVec_single_one,
              Matrix.col_apply]
            ring
          rw [heval, h0, hsym] at hv; linarith
        let t0 : ℝ := -(Q j j + 1) / (2 * Q 0 j)
        have := hpos t0
        have heq : 2 * Q 0 j * t0 + Q j j = -1 := by
          simp only [t0]; field_simp [hj]; ring
        linarith
      have hdet0 : Q.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      rw [hdet0]
      exact prod_nonneg fun i _ => hdiag_nn i
    · have hQ00_pos : 0 < Q 0 0 := lt_of_le_of_ne hQ00_nn (Ne.symm h0)
      let A : Matrix Unit Unit ℝ := (Q.submatrix e e).toBlocks₁₁
      let B : Matrix Unit (Fin n) ℝ := (Q.submatrix e e).toBlocks₁₂
      let C : Matrix (Fin n) Unit ℝ := (Q.submatrix e e).toBlocks₂₁
      let D : Matrix (Fin n) (Fin n) ℝ := (Q.submatrix e e).toBlocks₂₂
      have hblk : Q.submatrix e e = Matrix.fromBlocks A B C D :=
        (Matrix.fromBlocks_toBlocks (Q.submatrix e e)).symm
      have hCB : C = Bᵀ := by
        ext i u; cases u
        have := congr_fun (congr_fun hQe.1 (Sum.inl ())) (Sum.inr i)
        simpa [C, B, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
      have hA_val : ∀ u v : Unit, A u v = Q 0 0 := fun u v => by cases u; cases v; rfl
      have hA_inv : A⁻¹ = Matrix.of (fun _ _ : Unit => (Q 0 0)⁻¹) := by
        have hmul : A * Matrix.of (fun _ _ : Unit => (Q 0 0)⁻¹) = 1 := by
          ext u v; cases u; cases v
          simp [Matrix.mul_apply, hA_val, hQ00_pos.ne']
        exact Matrix.inv_eq_right_inv hmul
      letI : Invertible A := ⟨A⁻¹, by
        ext u v; cases u; cases v
        simp [hA_inv, Matrix.mul_apply, hA_val, hQ00_pos.ne'], by
        ext u v; cases u; cases v
        simp [hA_inv, Matrix.mul_apply, hA_val, hQ00_pos.ne']⟩
      let S : Matrix (Fin n) (Fin n) ℝ := D - C * A⁻¹ * B
      have hdet_blk : Q.det = Q 0 0 * S.det := by
        rw [← hdet_eq, hblk, Matrix.det_fromBlocks₁₁]
        have hdetA : A.det = Q 0 0 := by simp [Matrix.det_unique, hA_val]
        rw [hdetA]; rfl
      have hS_sym : S.IsHermitian := by
        ext i j
        have hD : D j i = D i j := by
          have := congr_fun (congr_fun hQe.1 (Sum.inr i)) (Sum.inr j)
          simpa [D, Matrix.toBlocks₂₂] using this
        have hM : (C * A⁻¹ * B) j i = (C * A⁻¹ * B) i j := by
          rw [hCB, hA_inv]
          simp [Matrix.mul_apply, mul_comm, mul_left_comm]
        simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, hD, hM]
      have hS_psd : S.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hS_sym, fun y => ?_⟩
        let x : Unit → ℝ := -(A⁻¹.mulVec (B.mulVec y))
        have hpos := hQe_dp (Sum.elim x y)
        rw [hblk] at hpos
        have hAAinv : A * A⁻¹ = 1 := by
          ext u v; cases u; cases v
          simp [hA_inv, Matrix.mul_apply, hA_val, hQ00_pos.ne']
        have heval : star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A B C D).mulVec (Sum.elim x y) =
            star y ⬝ᵥ S.mulVec y := by
          simp only [star_trivial, Matrix.fromBlocks_mulVec, sum_elim_dotProduct,
            Sum.elim_comp_inl, Sum.elim_comp_inr,
            S, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          have hAx : A.mulVec x = -(B.mulVec y) := by
            simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
          rw [hAx, neg_add_cancel, dotProduct_zero, zero_add]
          simp only [x, Matrix.mulVec_neg, add_comm]
          rw [dotProduct_add, dotProduct_neg, sub_eq_add_neg]
          simp only [Matrix.mulVec_mulVec]
        rwa [heval] at hpos
      have hS_diag_le : ∀ i : Fin n, S i i ≤ Q i.succ i.succ := by
        intro i
        have hDii : D i i = Q i.succ i.succ := rfl
        have hMii : (C * A⁻¹ * B) i i = (Q 0 0)⁻¹ * (B () i) ^ 2 := by
          rw [hCB, hA_inv]
          simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply, Matrix.of_apply]
          ring
        have hnn : 0 ≤ (Q 0 0)⁻¹ * (B () i) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hQ00_pos.le) (sq_nonneg _)
        change D i i - (C * A⁻¹ * B) i i ≤ Q i.succ i.succ
        linarith [hDii, hMii, hnn]
      have hS_diag_nn : ∀ i : Fin n, 0 ≤ S i i := fun i => by
        have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_psd).2 (Pi.single i 1)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
      have hih : S.det ≤ ∏ i : Fin n, Q i.succ i.succ :=
        le_trans (posSemidef_det_le_prod_diag S hS_psd)
          (prod_le_prod (fun i _ => hS_diag_nn i) (fun i _ => hS_diag_le i))
      rw [hdet_blk, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left hih hQ00_pos.le



/-! ### Section A: Real Laplacian quadratic form, `PosDef`, and entry bounds -/

private def adjDef (m : ℕ) (b : Fin m → Bool) (i j : Fin (m + 3)) : Bool :=
  if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
  if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
  if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)

private def lapInt (m : ℕ) (b : Fin m → Bool) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ :=
  .of fun i j => if i = j then #(univ.filter (adjDef m b i ·)) else if adjDef m b i j then -1 else 0

private def lapReal (m : ℕ) (b : Fin m → Bool) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  (lapInt m b).map (Int.cast : ℤ → ℝ)

private lemma adjDef_symm (m : ℕ) (b : Fin m → Bool) (i j : Fin (m + 3)) :
    adjDef m b i j = adjDef m b j i := by
  dsimp [adjDef]
  by_cases hij : i = j
  · subst hij; simp
  · rw [dif_neg hij, dif_neg (Ne.symm hij)]
    simp only [min_comm i.1 j.1, max_comm i.1 j.1]

private lemma adjDef_self (m : ℕ) (b : Fin m → Bool) (i : Fin (m + 3)) :
    adjDef m b i i = false := by
  simp [adjDef]

private lemma adjDef_apex (m : ℕ) (b : Fin m → Bool) (i : Fin (m + 3)) (hi : i.1 ≠ m + 2) :
    adjDef m b i ⟨m + 2, by omega⟩ = true := by
  dsimp [adjDef]
  have hne : i ≠ ⟨m + 2, by omega⟩ := fun h => hi (congrArg Fin.val h)
  rw [dif_neg hne]
  have hmax : max i.1 (m + 2) = m + 2 := max_eq_right (by omega)
  simp [hmax]

private lemma adjDef_zero_one (m : ℕ) (b : Fin m → Bool) :
    adjDef m b ⟨0, by omega⟩ ⟨1, by omega⟩ = false := by
  unfold adjDef
  have hne : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  rw [dif_neg hne]
  have hmax : max 0 1 = 1 := by decide
  have hne2 : (1 : ℕ) ≠ m + 2 := by omega
  simp [hmax, hne2]

private lemma lapReal_symm (m : ℕ) (b : Fin m → Bool) (i j : Fin (m + 3)) :
    lapReal m b i j = lapReal m b j i := by
  simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, adjDef_symm m b i j]

private lemma lapReal_quad (m : ℕ) (b : Fin m → Bool) (x : Fin (m + 3) → ℝ) :
    x ⬝ᵥ (lapReal m b).mulVec x =
      (1 / 2 : ℝ) * ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
        if adjDef m b u v then (x u - x v) ^ 2 else 0 := by
  have hsum_deg : ∀ u : Fin (m + 3),
      (#(univ.filter (fun v => adjDef m b u v = true)) : ℝ) =
        ∑ v : Fin (m + 3), if adjDef m b u v then (1 : ℝ) else 0 := by
    intro u
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun v _ => by cases adjDef m b u v <;> simp
  have hlhs : x ⬝ᵥ (lapReal m b).mulVec x =
      ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
        if adjDef m b u v then x u * (x u - x v) else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hdiag : x u * lapReal m b u u * x u =
        ∑ v : Fin (m + 3), if adjDef m b u v then x u * x u else 0 := by
      simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
      rw [hsum_deg u, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by cases adjDef m b u v <;> simp
    have hoff : ∑ v ∈ univ.erase u, x u * (lapReal m b u v * x v) =
        ∑ v : Fin (m + 3), if adjDef m b u v then -(x u * x v) else 0 := by
      have hself : (if adjDef m b u u then -(x u * x u) else (0 : ℝ)) = 0 := by
        simp [adjDef_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hself, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, if_neg hne]
      cases adjDef m b u v <;> simp <;> ring
    have hmul_assoc : x u * (lapReal m b u u * x u) = x u * lapReal m b u u * x u := by ring
    rw [hmul_assoc, hdiag, hoff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by cases adjDef m b u v <;> simp <;> ring
  have hswap : (∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
      if adjDef m b u v then x u * (x u - x v) else 0) =
      ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
        if adjDef m b u v then x v * (x v - x u) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [adjDef_symm m b v u]
  have h2 : 2 * (x ⬝ᵥ (lapReal m b).mulVec x) =
      ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
        if adjDef m b u v then (x u - x v) ^ 2 else 0 := by
    rw [two_mul]
    conv_lhs => rw [hlhs]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases adjDef m b u v <;> simp <;> ring
  linarith

private lemma lapReal_quad_nonneg (m : ℕ) (b : Fin m → Bool) (x : Fin (m + 3) → ℝ) :
    0 ≤ x ⬝ᵥ (lapReal m b).mulVec x := by
  rw [lapReal_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity)

private lemma lapReal_quad_zero_iff (m : ℕ) (b : Fin m → Bool) (x : Fin (m + 3) → ℝ) :
    x ⬝ᵥ (lapReal m b).mulVec x = 0 ↔ ∀ u v : Fin (m + 3), adjDef m b u v = true → x u = x v := by
  rw [lapReal_quad]
  constructor
  · intro h u v huv
    have hsum0 : ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
        (if adjDef m b i j then (x i - x j) ^ 2 else (0 : ℝ)) = 0 := by linarith
    have hi0 : ∑ j : Fin (m + 3), (if adjDef m b u j then (x u - x j) ^ 2 else (0 : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by split_ifs <;> positivity).mp hsum0 u (Finset.mem_univ u)
    have hj0 : (if adjDef m b u v then (x u - x v) ^ 2 else (0 : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> positivity).mp hi0 v (Finset.mem_univ v)
    rw [if_pos huv] at hj0
    have := sq_eq_zero_iff.mp hj0
    linarith
  · intro h
    have hsum0 : ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
        (if adjDef m b u v then (x u - x v) ^ 2 else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      split_ifs with huv
      · rw [h u v huv]; ring
      · rfl
    rw [hsum0, mul_zero]

private lemma lapReal_quad_eq_zero_const (m : ℕ) (b : Fin m → Bool) (x : Fin (m + 3) → ℝ)
    (hx : x ⬝ᵥ (lapReal m b).mulVec x = 0) :
    ∀ u : Fin (m + 3), x u = x ⟨m + 2, by omega⟩ := by
  have h := (lapReal_quad_zero_iff m b x).mp hx
  intro u
  by_cases hu : u.1 = m + 2
  · exact congrArg x (Fin.ext hu)
  · exact h u ⟨m + 2, by omega⟩ (adjDef_apex m b u hu)

private lemma lapReal_quad_le_complete (m : ℕ) (b : Fin m → Bool) (x : Fin (m + 3) → ℝ) :
    x ⬝ᵥ (lapReal m b).mulVec x ≤ (m + 3 : ℝ) * ∑ u : Fin (m + 3), (x u) ^ 2 := by
  rw [lapReal_quad]
  have h1 : (∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
      if adjDef m b u v then (x u - x v) ^ 2 else (0 : ℝ)) ≤
      ∑ u : Fin (m + 3), ∑ v : Fin (m + 3), (x u - x v) ^ 2 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs
      · exact le_refl _
      · exact sq_nonneg _
  have h2 : ∑ u : Fin (m + 3), ∑ v : Fin (m + 3), (x u - x v) ^ 2 =
      2 * (m + 3 : ℝ) * (∑ u : Fin (m + 3), (x u) ^ 2) - 2 * (∑ u : Fin (m + 3), x u) ^ 2 := by
    have hexp : ∀ u v : Fin (m + 3), (x u - x v) ^ 2 = (x u) ^ 2 + (x v) ^ 2 - 2 * (x u * x v) :=
      fun u v => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast; ring
  have hsq : 0 ≤ (∑ u : Fin (m + 3), x u) ^ 2 := sq_nonneg _
  linarith

private lemma lapReal_submatrix_posDef {m k : ℕ} (b : Fin m → Bool) (f : Fin k → Fin (m + 3))
    (hf_inj : Function.Injective f) (u₀ : Fin (m + 3)) (hu₀ : ∀ i, f i ≠ u₀) :
    ((lapReal m b).submatrix f f).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial]
    exact lapReal_symm m b (f j) (f i)
  · let y : Fin (m + 3) → ℝ := fun u =>
      if h : ∃ i : Fin k, f i = u then x h.choose else 0
    have hy_f : ∀ i : Fin k, y (f i) = x i := fun i => by
      have hex : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
      simp only [y, dif_pos hex]
      exact congrArg x (hf_inj hex.choose_spec)
    have hy_u0 : y u₀ = 0 := by
      have hne : ¬∃ j : Fin k, f j = u₀ := fun ⟨j, hj⟩ => hu₀ j hj
      simp [y, hne]
    have hquad : star x ⬝ᵥ ((lapReal m b).submatrix f f).mulVec x = y ⬝ᵥ (lapReal m b).mulVec y := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      have hinner : ∀ u : Fin (m + 3),
          ∑ v : Fin (m + 3), lapReal m b u v * y v = ∑ j : Fin k, lapReal m b u (f j) * x j := by
        intro u
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f univ))]
        · rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
          exact Finset.sum_congr rfl fun j _ => by rw [hy_f j]
        · intro v _ hv
          have hne : ¬∃ j : Fin k, f j = v := fun ⟨j, hj⟩ => hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp [y, hne]
      simp_rw [hinner]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f univ))]
      · rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
        exact Finset.sum_congr rfl fun i _ => by rw [hy_f i]
      · intro u _ hu
        have hne : ¬∃ j : Fin k, f j = u := fun ⟨j, hj⟩ => hu (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [y, hne]
    rw [hquad]
    have hnn := lapReal_quad_nonneg m b y
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have hconst := lapReal_quad_eq_zero_const m b y hzero.symm
      have hapex : y ⟨m + 2, by omega⟩ = 0 := by
        have := hconst u₀; linarith
      apply hx
      funext i
      simp [← hy_f i, hconst (f i), hapex]

private lemma lapReal_contract_posDef (m : ℕ) (hm : 2 ≤ m) (b : Fin m → Bool) :
    let s (i : Fin m) : Finset (Fin (m + 3)) :=
      if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
    (Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, lapReal m b r t).PosDef := by
  intro s
  let C : Matrix (Fin m) (Fin m) ℝ := .of fun i j => ∑ r ∈ s i, ∑ t ∈ s j, lapReal m b r t
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    change ∑ r ∈ s j, ∑ t ∈ s i, lapReal m b r t = ∑ r ∈ s i, ∑ t ∈ s j, lapReal m b r t
    exact (Finset.sum_comm (s := s j) (t := s i) (f := fun r t => lapReal m b r t)).trans
      (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => lapReal_symm m b r t)
  · let y : Fin (m + 3) → ℝ := fun u =>
      if h0 : u.1 = 0 ∨ u.1 = 1 then x ⟨0, by omega⟩
      else if h1 : u.1 ≤ m then x ⟨u.1 - 1, by omega⟩
      else 0
    have hy_s : ∀ (i : Fin m) (r : Fin (m + 3)), r ∈ s i → y r = x i := by
      intro i r hr
      dsimp only [s] at hr
      by_cases hi : i.1 = 0
      · rw [if_pos hi] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · simp only [y, true_or, ↓reduceDIte]; exact congrArg x (Fin.ext hi.symm)
        · simp only [y, or_true, ↓reduceDIte]; exact congrArg x (Fin.ext hi.symm)
      · rw [if_neg hi, Finset.mem_singleton] at hr
        subst hr
        have hnot : ¬(i.1 + 1 = 0 ∨ i.1 + 1 = 1) := by omega
        have hle : i.1 + 1 ≤ m := by omega
        simp only [y, dif_neg hnot, dif_pos hle]
        exact congrArg x (Fin.ext (by simp))
    have hsum_y : ∀ f : Fin (m + 3) → ℝ,
        ∑ u : Fin (m + 3), y u * f u = ∑ i : Fin m, x i * ∑ r ∈ s i, f r := by
      intro f
      have hne01 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      -- Split Fin (m + 3) into {0, 1}, {2..m}, and {m+1, m+2}
      have htot : ∑ u : Fin (m + 3), y u * f u =
          y ⟨0, by omega⟩ * f ⟨0, by omega⟩ + y ⟨1, by omega⟩ * f ⟨1, by omega⟩ +
          ∑ i : Fin (m - 1), y ⟨i.1 + 2, by omega⟩ * f ⟨i.1 + 2, by omega⟩ +
          y ⟨m + 1, by omega⟩ * f ⟨m + 1, by omega⟩ + y ⟨m + 2, by omega⟩ * f ⟨m + 2, by omega⟩ := by
        let e4 : Fin ((m - 1) + 4) ≃ Fin (m + 3) := finCongr (by omega)
        have hstep : ∀ g : Fin (m + 3) → ℝ,
            ∑ u : Fin (m + 3), g u =
              g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
              (∑ i : Fin (m - 1), g ⟨i.1 + 2, by omega⟩) +
              g ⟨m + 1, by omega⟩ + g ⟨m + 2, by omega⟩ := by
          intro g
          rw [← Fintype.sum_equiv e4 (fun u => g (e4 u)) g (fun _ => rfl)]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0 : g (e4 (Fin.castSucc (Fin.castSucc 0))) = g ⟨0, by omega⟩ :=
            congrArg g (Fin.ext (by simp [e4]))
          have h1 : g (e4 (Fin.castSucc (Fin.castSucc (Fin.succ 0)))) = g ⟨1, by omega⟩ :=
            congrArg g (Fin.ext (by simp [e4]))
          have hmid : (∑ i : Fin (m - 1), g (e4 (Fin.castSucc (Fin.castSucc (Fin.succ (Fin.succ i)))))) =
              ∑ i : Fin (m - 1), g ⟨i.1 + 2, by omega⟩ :=
            Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (by simp [e4]))
          have hm1 : g (e4 (Fin.castSucc (Fin.last ((m - 1) + 2)))) = g ⟨m + 1, by omega⟩ :=
            congrArg g (Fin.ext (by simp [e4]))
          have hm2 : g (e4 (Fin.last ((m - 1) + 3))) = g ⟨m + 2, by omega⟩ :=
            congrArg g (Fin.ext (by simp [e4]))
          rw [h0, h1, hmid, hm1, hm2]; ring
        exact hstep (fun u => y u * f u)
      have h0 : y ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by simp [y]
      have h1 : y ⟨1, by omega⟩ = x ⟨0, by omega⟩ := by simp [y]
      have hm1 : y ⟨m + 1, by omega⟩ = 0 := by
        have h1 : ¬((⟨m + 1, by omega⟩ : Fin (m + 3)).1 = 0 ∨ (⟨m + 1, by omega⟩ : Fin (m + 3)).1 = 1) := by simp; omega
        have h2 : ¬((⟨m + 1, by omega⟩ : Fin (m + 3)).1 ≤ m) := by simp
        simp only [y, dif_neg h1, dif_neg h2]
      have hm2 : y ⟨m + 2, by omega⟩ = 0 := by
        have h1 : ¬((⟨m + 2, by omega⟩ : Fin (m + 3)).1 = 0 ∨ (⟨m + 2, by omega⟩ : Fin (m + 3)).1 = 1) := by simp
        have h2 : ¬((⟨m + 2, by omega⟩ : Fin (m + 3)).1 ≤ m) := by simp
        simp only [y, dif_neg h1, dif_neg h2]
      have hmid_y : ∀ i : Fin (m - 1), y ⟨i.1 + 2, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := fun i => by
        have hnot : ¬(i.1 + 2 = 0 ∨ i.1 + 2 = 1) := by omega
        have hle : i.1 + 2 ≤ m := by omega
        simp only [y, dif_neg hnot, dif_pos hle]
        exact congrArg x (Fin.ext (by simp))
      rw [htot, h0, h1, hm1, hm2, zero_mul, zero_mul, add_zero, add_zero]
      -- Now match RHS: ∑ i : Fin m, x i * ∑ r ∈ s i, f r
      have hrhs : ∑ i : Fin m, x i * ∑ r ∈ s i, f r =
          x ⟨0, by omega⟩ * (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) +
          ∑ i : Fin (m - 1), x ⟨i.1 + 1, by omega⟩ * f ⟨i.1 + 2, by omega⟩ := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsplit : ∀ g : Fin m → ℝ,
            ∑ i : Fin m, g i = g ⟨0, by omega⟩ + ∑ i : Fin (m - 1), g ⟨i.1 + 1, by omega⟩ := by
          intro g
          let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
          rw [← Fintype.sum_equiv e (fun i => g (e i)) g (fun _ => rfl), Fin.sum_univ_succ]
          exact congrArg₂ (· + ·) (congrArg g (Fin.ext rfl))
            (Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext rfl))
        rw [hsplit]
        congr 1
        · dsimp only [s]; rw [if_pos rfl, Finset.sum_pair hne01]
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [s]
          rw [if_neg (by simp), Finset.sum_singleton]
      rw [hrhs]
      simp_rw [hmid_y]
      ring
    have hquad : star x ⬝ᵥ C.mulVec x = y ⬝ᵥ (lapReal m b).mulVec y := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, C, Matrix.of_apply]
      rw [hsum_y]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hinner : ∀ r : Fin (m + 3),
          ∑ t : Fin (m + 3), lapReal m b r t * y t =
            ∑ j : Fin m, (∑ t ∈ s j, lapReal m b r t) * x j := by
        intro r
        have hcomm : ∑ t : Fin (m + 3), lapReal m b r t * y t =
            ∑ t : Fin (m + 3), y t * lapReal m b r t :=
          Finset.sum_congr rfl fun t _ => mul_comm _ _
        rw [hcomm, hsum_y]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [hinner]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
    rw [hquad]
    have hnn := lapReal_quad_nonneg m b y
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have hconst := lapReal_quad_eq_zero_const m b y hzero.symm
      have hapex : y ⟨m + 2, by omega⟩ = 0 := by
        have h1 : ¬((⟨m + 2, by omega⟩ : Fin (m + 3)).1 = 0 ∨ (⟨m + 2, by omega⟩ : Fin (m + 3)).1 = 1) := by simp
        have h2 : ¬((⟨m + 2, by omega⟩ : Fin (m + 3)).1 ≤ m) := by simp
        simp only [y, dif_neg h1, dif_neg h2]
      apply hx
      funext i
      by_cases hi : i.1 = 0
      · have h0 := hconst ⟨0, by omega⟩
        rw [hapex] at h0
        have hy0 : y ⟨0, by omega⟩ = x i := by simp only [y, true_or, ↓reduceDIte]; exact congrArg x (Fin.ext hi.symm)
        exact hy0.symm.trans h0
      · have h1 := hconst ⟨i.1 + 1, by omega⟩
        rw [hapex] at h1
        have hy1 : y ⟨i.1 + 1, by omega⟩ = x i := by
          have hnot : ¬(i.1 + 1 = 0 ∨ i.1 + 1 = 1) := by omega
          have hle : i.1 + 1 ≤ m := by omega
          simp only [y, dif_neg hnot, dif_pos hle]
          exact congrArg x (Fin.ext (by simp))
        exact hy1.symm.trans h1

private lemma hmDef_pos_and_le (m : ℕ) (hm : 2 ≤ m) (b : Fin m → Bool) (i j : Fin 2) :
    0 < hmDef b i j ∧ hmDef b i j ≤ ((m + 3 : ℕ) : ℤ) ^ (m + 3) := by
  have hcast_det : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ),
      ((A.det : ℤ) : ℝ) = (A.map (Int.cast : ℤ → ℝ)).det := fun A =>
    (Int.castRingHom ℝ).map_det A
  have hdeg_le : ∀ u : Fin (m + 3), (#(univ.filter (adjDef m b u ·)) : ℝ) ≤ (m + 3 : ℝ) := fun u => by
    have h1 : #(univ.filter (adjDef m b u ·)) ≤ m + 3 := by
      calc #(univ.filter (adjDef m b u ·)) ≤ (univ : Finset (Fin (m + 3))).card := card_filter_le _ _
        _ = m + 3 := by simp
    exact_mod_cast h1
  have hsub_bd : ∀ {k : ℕ} (hk : k ≤ m + 3) (f : Fin k → Fin (m + 3))
      (hf_inj : Function.Injective f) (u₀ : Fin (m + 3)) (hu₀ : ∀ t, f t ≠ u₀),
      0 < ((lapInt m b).submatrix f f).det ∧
        ((lapInt m b).submatrix f f).det ≤ ((m + 3 : ℕ) : ℤ) ^ (m + 3) := by
    intro k hk f hf_inj u₀ hu₀
    have hpd : ((lapReal m b).submatrix f f).PosDef :=
      lapReal_submatrix_posDef b f hf_inj u₀ hu₀
    have hdet_eq : ((((lapInt m b).submatrix f f).det : ℤ) : ℝ) =
        ((lapReal m b).submatrix f f).det := by
      rw [hcast_det]; rfl
    have hpos : (0 : ℝ) < ((((lapInt m b).submatrix f f).det : ℤ) : ℝ) := by
      rw [hdet_eq]; exact hpd.det_pos
    have hle : ((((lapInt m b).submatrix f f).det : ℤ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by
      rw [hdet_eq]
      calc ((lapReal m b).submatrix f f).det
          ≤ ∏ t : Fin k, ((lapReal m b).submatrix f f) t t :=
            posSemidef_det_le_prod_diag _ hpd.posSemidef
        _ ≤ ∏ _t : Fin k, (m + 3 : ℝ) := by
            refine prod_le_prod (fun t _ => ?_) (fun t _ => ?_)
            · simp only [Matrix.submatrix_apply, lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte]
              positivity
            · simp only [Matrix.submatrix_apply, lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
              exact hdeg_le (f t)
        _ = (m + 3 : ℝ) ^ k := by simp
        _ ≤ (m + 3 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by linarith) hk
        _ = ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by push_cast; rfl
    exact ⟨by exact_mod_cast hpos, by exact_mod_cast hle⟩
  fin_cases i <;> fin_cases j
  · exact hsub_bd (by omega) (fun t : Fin (m + 1) => ⟨t.1 + 2, by omega⟩)
      (fun a c h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      ⟨0, by omega⟩ (fun t h => by have := congrArg Fin.val h; simp at this)
  · exact hsub_bd (by omega) (fun t : Fin (m + 2) => ⟨t.1 + 1, by omega⟩)
      (fun a c h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      ⟨0, by omega⟩ (fun t h => by have := congrArg Fin.val h; simp at this)
  · -- Entry (1, 0): contracted Laplacian
    let s (t : Fin m) : Finset (Fin (m + 3)) :=
      if t.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨t.1 + 1, by omega⟩}
    let Cℤ : Matrix (Fin m) (Fin m) ℤ := .of fun a c => ∑ r ∈ s a, ∑ t ∈ s c, lapInt m b r t
    let Cℝ : Matrix (Fin m) (Fin m) ℝ := .of fun a c => ∑ r ∈ s a, ∑ t ∈ s c, lapReal m b r t
    have hCmap : Cℤ.map (Int.cast : ℤ → ℝ) = Cℝ := by
      ext a c; simp [Cℤ, Cℝ, lapReal]
    have hpd : Cℝ.PosDef := lapReal_contract_posDef m hm b
    have hdet_eq : ((Cℤ.det : ℤ) : ℝ) = Cℝ.det := by rw [hcast_det, hCmap]
    have hpos : (0 : ℝ) < ((Cℤ.det : ℤ) : ℝ) := by rw [hdet_eq]; exact hpd.det_pos
    have hdiag0 : Cℝ ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ (m + 3 : ℝ) ^ 2 := by
      have hne01 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      have h01 : lapReal m b ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, if_neg hne01,
          adjDef_zero_one, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
      have h10 : lapReal m b ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
        rw [lapReal_symm]; exact h01
      simp only [Cℝ, Matrix.of_apply, s, ↓reduceIte]
      rw [Finset.sum_pair hne01, Finset.sum_pair hne01, Finset.sum_pair hne01, h01, h10, add_zero, zero_add]
      have d0 : lapReal m b ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ m + 3 := by
        simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
        exact hdeg_le _
      have d1 : lapReal m b ⟨1, by omega⟩ ⟨1, by omega⟩ ≤ m + 3 := by
        simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
        exact hdeg_le _
      nlinarith
    have hdiag_pos : ∀ t : Fin m, 0 ≤ Cℝ t t := fun t => by
      have hne_vec : (Pi.single t (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h => by
        have := congrFun h t; simp at this
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne_vec
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this.le
    have hdiag_succ : ∀ t : Fin m, t.1 ≠ 0 → Cℝ t t ≤ (m + 3 : ℝ) := fun t ht => by
      simp only [Cℝ, Matrix.of_apply, s, if_neg ht, Finset.sum_singleton,
        lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
      exact hdeg_le _
    have hle : ((Cℤ.det : ℤ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by
      rw [hdet_eq]
      have hhad := posSemidef_det_le_prod_diag Cℝ hpd.posSemidef
      have hprod : ∏ t : Fin m, Cℝ t t ≤ (m + 3 : ℝ) ^ (m + 1) := by
        rw [← Finset.mul_prod_erase univ (fun t => Cℝ t t) (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
        have hrest : ∏ t ∈ univ.erase (⟨0, by omega⟩ : Fin m), Cℝ t t ≤ (m + 3 : ℝ) ^ (m - 1) := by
          calc ∏ t ∈ univ.erase (⟨0, by omega⟩ : Fin m), Cℝ t t
              ≤ ∏ _t ∈ univ.erase (⟨0, by omega⟩ : Fin m), (m + 3 : ℝ) :=
                prod_le_prod (fun t _ => hdiag_pos t) (fun t ht =>
                  hdiag_succ t (fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)))
            _ = (m + 3 : ℝ) ^ (m - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        calc Cℝ ⟨0, by omega⟩ ⟨0, by omega⟩ * ∏ t ∈ univ.erase (⟨0, by omega⟩ : Fin m), Cℝ t t
            ≤ (m + 3 : ℝ) ^ 2 * (m + 3 : ℝ) ^ (m - 1) :=
              mul_le_mul hdiag0 hrest (prod_nonneg fun t _ => hdiag_pos t) (by positivity)
          _ = (m + 3 : ℝ) ^ (2 + (m - 1)) := (pow_add _ _ _).symm
          _ = (m + 3 : ℝ) ^ (m + 1) := by congr 1; omega
      calc Cℝ.det ≤ ∏ t : Fin m, Cℝ t t := hhad
        _ ≤ (m + 3 : ℝ) ^ (m + 1) := hprod
        _ ≤ (m + 3 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by push_cast; rfl
    exact ⟨by exact_mod_cast hpos, by exact_mod_cast hle⟩
  · exact hsub_bd (by omega) (fun t : Fin (m + 1) => ⟨t.1, by omega⟩)
      (fun a c h => Fin.ext (by have := congrArg Fin.val h; exact this))
      ⟨m + 2, by omega⟩ (fun t h => by have := congrArg Fin.val h; simp at this; omega)

/-! ### Section B: Non-commutativity of `hmDef` for all `m ≥ 4` -/

private lemma BMat_pow_symm_pos : ∀ k : ℕ, 1 ≤ k →
    (BMat ^ k) 0 1 = (BMat ^ k) 1 0 ∧ 0 < (BMat ^ k) 0 1 ∧ 0 < (BMat ^ k) 1 1
  | 0, hk => by omega
  | 1, _ => by rw [pow_one]; decide
  | k + 2, _ => by
    have ih := BMat_pow_symm_pos (k + 1) (by omega)
    rw [pow_succ']
    have h01 : (BMat * BMat ^ (k + 1)) 0 1 = 2 * (BMat ^ (k + 1)) 0 1 + (BMat ^ (k + 1)) 1 1 := by
      rw [mat2_mul_apply]; norm_num [BMat]
    have h10 : (BMat * BMat ^ (k + 1)) 1 0 = (BMat ^ (k + 1)) 0 0 + (BMat ^ (k + 1)) 1 0 := by
      rw [mat2_mul_apply]; norm_num [BMat]
    have h11 : (BMat * BMat ^ (k + 1)) 1 1 = (BMat ^ (k + 1)) 0 1 + (BMat ^ (k + 1)) 1 1 := by
      rw [mat2_mul_apply]; norm_num [BMat]
    -- Also show BMat^(k+1) is symmetric directly via transpose
    have hsym : ∀ n : ℕ, (BMat ^ n)ᵀ = BMat ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, Matrix.transpose_mul, ihn, show BMatᵀ = BMat by ext i j; fin_cases i <;> fin_cases j <;> rfl]
        exact (Commute.pow_self BMat n).eq.symm
    have hsym_k : (BMat * BMat ^ (k + 1)) 0 1 = (BMat * BMat ^ (k + 1)) 1 0 := by
      have h := congrFun (congrFun (hsym (k + 2)) 1) 0
      simpa [pow_succ'] using h
    exact ⟨hsym_k, by linarith, by linarith⟩

private lemma hmDef_noncomm (m : ℕ) (hm : 4 ≤ m) :
    ∃ b₁ b₂ : Fin m → Bool, hmDef b₁ * hmDef b₂ ≠ hmDef b₂ * hmDef b₁ := by
  let b₁ : Fin m → Bool := mkVec m []
  let b₂ : Fin m → Bool := mkVec m [false, false]
  refine ⟨b₁, b₂, fun heq => ?_⟩
  have hb₁ : hmDef b₁ = BMat ^ (m + 1) := by
    rw [hm_mkVec_eq 2 m (by decide) (by omega) [] (by decide), hm_M11, ← pow_add]
    congr 1; omega
  have hb₂ : hmDef b₂ = BMat ^ (m - 2) * mk2 19 21 9 10 := by
    rw [hm_mkVec_eq 2 m (by decide) (by omega) [false, false] (by decide), hm_M20]
  rw [hb₁, hb₂] at heq
  have hcomm_B : BMat ^ (m + 1) * BMat ^ (m - 2) = BMat ^ (m - 2) * BMat ^ (m + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hmul : BiMat ^ (m - 2) * (BMat ^ (m - 2) * (BMat ^ (m + 1) * mk2 19 21 9 10)) =
      BiMat ^ (m - 2) * (BMat ^ (m - 2) * (mk2 19 21 9 10 * BMat ^ (m + 1))) := by
    have hL : BMat ^ (m - 2) * (BMat ^ (m + 1) * mk2 19 21 9 10) =
        BMat ^ (m + 1) * (BMat ^ (m - 2) * mk2 19 21 9 10) := by
      rw [← Matrix.mul_assoc, ← hcomm_B, Matrix.mul_assoc]
    rw [hL, heq, Matrix.mul_assoc]
  have hBi : BiMat ^ (m - 2) * BMat ^ (m - 2) = 1 := by
    have h1 : ∀ k, BiMat ^ k * BMat ^ k = 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc BiMat BMat,
          BiMat_mul_BMat, Matrix.one_mul, ih]
    exact h1 (m - 2)
  rw [← Matrix.mul_assoc, hBi, Matrix.one_mul, ← Matrix.mul_assoc, hBi, Matrix.one_mul] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  rw [mat2_mul_apply, mat2_mul_apply] at h00
  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00
  have ⟨hsym, hqpos, _⟩ := BMat_pow_symm_pos (m + 1) (by omega)
  linarith

/-! ### Section C: Sylvester's determinant identity, Loewner inversion, and rank-1 ratio monotonicity -/

private lemma det_one_add_vecMulVec {n : ℕ} (x y : Fin n → ℝ) :
    (1 + Matrix.vecMulVec x y).det = 1 + y ⬝ᵥ x := by
  let A : Matrix Unit Unit ℝ := 1
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ j => y j
  let C : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => -x i
  let D : Matrix (Fin n) (Fin n) ℝ := 1
  let M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.fromBlocks A B C D
  letI : Invertible A := invertibleOne
  letI : Invertible D := invertibleOne
  have h1 : M.det = (1 + Matrix.vecMulVec x y).det := by
    rw [Matrix.det_fromBlocks₁₁]
    simp only [A, D, Matrix.det_one, one_mul, invOf_one, Matrix.mul_one]
    congr 1; ext i j
    simp [B, C, Matrix.vecMulVec, Matrix.mul_apply, sub_eq_add_neg]
  have h2 : M.det = 1 + y ⬝ᵥ x := by
    rw [Matrix.det_fromBlocks₂₂]
    simp only [A, D, Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, B, C, Matrix.of_apply,
      dotProduct, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  linarith

private lemma det_add_smul_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : ℝ) (u : Fin n → ℝ) :
    (A + c • Matrix.vecMulVec u u).det = A.det * (1 + c * (u ⬝ᵥ A⁻¹.mulVec u)) := by
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hfac : A + c • Matrix.vecMulVec u u = A * (1 + Matrix.vecMulVec (c • A⁻¹.mulVec u) u) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, smul_eq_mul,
      Pi.smul_apply]
    have hmul : ∑ k : Fin n, A i k * (c * (A⁻¹.mulVec u k) * u j) =
        c * (A.mulVec (A⁻¹.mulVec u) i) * u j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hmul, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
    ring
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]
  congr 1; simp [dotProduct_smul, smul_eq_mul]

private lemma quad_inv_le_of_loewner {n : ℕ} (M C : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hC : C.PosDef) (hMC : (C - M).PosSemidef) (u : Fin n → ℝ) :
    u ⬝ᵥ C⁻¹.mulVec u ≤ u ⬝ᵥ M⁻¹.mulVec u := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  let x : Fin n → ℝ := C⁻¹.mulVec u
  let y : Fin n → ℝ := M⁻¹.mulVec u
  have hMx : M.mulVec y = u := by simp [y, Matrix.mulVec_mulVec, hMinv]
  have hCx : C.mulVec x = u := by simp [x, Matrix.mulVec_mulVec, hCinv]
  have hnn : 0 ≤ (y - x) ⬝ᵥ M.mulVec (y - x) := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.posSemidef).2 (y - x)
    simpa [star_trivial] using this
  have hle_MC : x ⬝ᵥ M.mulVec x ≤ x ⬝ᵥ C.mulVec x := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMC).2 x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at this
    exact this
  have hsym : x ⬝ᵥ M.mulVec y = y ⬝ᵥ M.mulVec x := by
    have hM_sym : ∀ i j : Fin n, M j i = M i j := fun i j => by
      have := congrFun (congrFun hM.1 i) j; simpa using this
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM_sym i j]; ring
  have hexp : (y - x) ⬝ᵥ M.mulVec (y - x) =
      y ⬝ᵥ M.mulVec y - 2 * (x ⬝ᵥ M.mulVec y) + x ⬝ᵥ M.mulVec x := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
  have hyMy : y ⬝ᵥ M.mulVec y = u ⬝ᵥ M⁻¹.mulVec u := by
    rw [hMx, dotProduct_comm]
  have hxMy : x ⬝ᵥ M.mulVec y = u ⬝ᵥ C⁻¹.mulVec u := by
    rw [hMx, dotProduct_comm]
  have hxCx : x ⬝ᵥ C.mulVec x = u ⬝ᵥ C⁻¹.mulVec u := by
    rw [hCx, dotProduct_comm]
  linarith

private lemma smul_vecMulVec_posSemidef {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin n → ℝ) :
    (c • Matrix.vecMulVec u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have heval : star x ⬝ᵥ (c • Matrix.vecMulVec u u).mulVec x = c * (u ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      calc ∑ i : Fin n, x i * ∑ j : Fin n, c * (u i * u j) * x j
          = c * ∑ i : Fin n, (u i * x i) * ∑ j : Fin n, (u j * x j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = c * (∑ i : Fin n, u i * x i) ^ 2 := by
            rw [← Finset.sum_mul, sq]
    rw [heval]; positivity

private lemma det_add_rank1_list_ratio_ge {n : ℕ} :
    ∀ (L : List (ℝ × (Fin n → ℝ))), (∀ p ∈ L, 0 ≤ p.1) →
      ∀ (M C : Matrix (Fin n) (Fin n) ℝ),
        M.PosDef → C.PosDef → (C - M).PosSemidef →
        let E := (L.map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum
        M.det * (C + E).det ≤ C.det * (M + E).det
  | [], _, M, C, _, _, _ => by simp [mul_comm]
  | (c, u) :: L, hL, M, C, hM, hC, hMC => by
    have hc : 0 ≤ c := hL (c, u) (by simp)
    have hL' : ∀ p ∈ L, 0 ≤ p.1 := fun p hp => hL p (by simp [hp])
    let R : Matrix (Fin n) (Fin n) ℝ := c • Matrix.vecMulVec u u
    have hR : R.PosSemidef := smul_vecMulVec_posSemidef hc u
    have hM' : (M + R).PosDef := hM.add_posSemidef hR
    have hC' : (C + R).PosDef := hC.add_posSemidef hR
    have hMC' : ((C + R) - (M + R)).PosSemidef := by
      have : (C + R) - (M + R) = C - M := by abel
      rw [this]; exact hMC
    have hstep1 : M.det * (C + R).det ≤ C.det * (M + R).det := by
      rw [det_add_smul_vecMulVec C hC c u, det_add_smul_vecMulVec M hM c u]
      have hq := quad_inv_le_of_loewner M C hM hC hMC u
      have hMC_pos : 0 < M.det * C.det := mul_pos hM.det_pos hC.det_pos
      have hdiff : 0 ≤ M.det * C.det * (c * (u ⬝ᵥ M⁻¹.mulVec u - u ⬝ᵥ C⁻¹.mulVec u)) :=
        mul_nonneg hMC_pos.le (mul_nonneg hc (sub_nonneg.mpr hq))
      linarith
    have hih := det_add_rank1_list_ratio_ge L hL' (M + R) (C + R) hM' hC' hMC'
    set E' := (L.map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum
    have hE_eq : (((c, u) :: L).map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum = R + E' := by
      simp [R, E']
    change M.det * (C + (((c, u) :: L).map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum).det ≤
      C.det * (M + (((c, u) :: L).map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum).det
    rw [hE_eq, ← add_assoc, ← add_assoc]
    have hC'pos : 0 < (C + R).det := hC'.det_pos
    have hM'pos : 0 < (M + R).det := hM'.det_pos
    have hlist_psd : ∀ (xs : List (ℝ × (Fin n → ℝ))), (∀ p ∈ xs, 0 ≤ p.1) →
        (xs.map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum.PosSemidef := by
      intro xs
      induction xs with
      | nil => intro _; exact Matrix.PosSemidef.zero
      | cons p ps ihp =>
        intro hxs
        simp only [List.map_cons, List.sum_cons]
        exact (smul_vecMulVec_posSemidef (hxs p (by simp)) p.2).add
          (ihp fun q hq => hxs q (by simp [hq]))
    have hE'_psd : E'.PosSemidef := hlist_psd L hL'
    have hmul : (M.det * (C + R).det) * ((M + R).det * (C + R + E').det) ≤
        (C.det * (M + R).det) * ((C + R).det * (M + R + E').det) :=
      mul_le_mul hstep1 hih (mul_nonneg hM'pos.le (hC'.add_posSemidef hE'_psd).det_pos.le)
        (mul_nonneg hC.det_pos.le hM'pos.le)
    nlinarith [mul_pos hC'pos hM'pos]

/-! ### Section D: `snoc false` step inequality and mean log-growth -/

private lemma hmDef_snoc_false_ge (m : ℕ) (hm : 4 ≤ m) (b : Fin m → Bool) :
    (3 / 2 : ℝ) * (m + 2 : ℝ) * (hmDef b 0 0 : ℝ) ≤ (hmDef (Fin.snoc b false) 0 0 : ℝ) := by
  let b' : Fin (m + 1) → Bool := Fin.snoc b false
  let f₁ : Fin (m + 1) → Fin (m + 3) := fun i => ⟨i.1 + 2, by omega⟩
  let f₂ : Fin (m + 2) → Fin (m + 4) := fun i => ⟨i.1 + 2, by omega⟩
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (lapReal m b).submatrix f₁ f₁
  let M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := (lapReal (m + 1) b').submatrix f₂ f₂
  have hM_det : (hmDef b 0 0 : ℝ) = M.det := by
    change (Int.castRingHom ℝ) (((lapInt m b).submatrix f₁ f₁).det) = M.det
    rw [RingHom.map_det]; rfl
  have hM₂_det : (hmDef b' 0 0 : ℝ) = M₂.det := by
    change (Int.castRingHom ℝ) (((lapInt (m + 1) b').submatrix f₂ f₂).det) = M₂.det
    rw [RingHom.map_det]; rfl
  rw [hM_det, hM₂_det]
  have hM_pd : M.PosDef := lapReal_submatrix_posDef b f₁
    (fun a c h => Fin.ext (by have := congrArg Fin.val h; simp [f₁] at this; omega))
    ⟨0, by omega⟩ (fun t h => by have := congrArg Fin.val h; simp [f₁] at this)
  -- Reindex Fin (m + 2) as Unit ⊕ Fin (m + 1):
  --   inl () -> ⟨m, _⟩ (vertex m+2 in Fin (m+4))
  --   inr i (i < m) -> ⟨i.1, _⟩ (vertex i+2 in Fin (m+4))
  --   inr ⟨m, _⟩ -> ⟨m+1, _⟩ (apex m+3 in Fin (m+4))
  let eFun : Unit ⊕ Fin (m + 1) → Fin (m + 2)
    | Sum.inl () => ⟨m, by omega⟩
    | Sum.inr i => if h : i.1 < m then ⟨i.1, by omega⟩ else ⟨m + 1, by omega⟩
  let eInv : Fin (m + 2) → Unit ⊕ Fin (m + 1) := fun j =>
    if h1 : j.1 < m then Sum.inr ⟨j.1, by omega⟩
    else if h2 : j.1 = m then Sum.inl ()
    else Sum.inr ⟨m, by omega⟩
  let e : Unit ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
    { toFun := eFun
      invFun := eInv
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp [eFun, eInv]
        | inr i =>
          by_cases hi : i.1 < m
          · simp [eFun, eInv, hi]
          · have him : i.1 = m := by omega
            simp only [eFun, eInv, dif_neg hi, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega,
              ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext him.symm)
      right_inv := fun j => by
        by_cases h1 : j.1 < m
        · simp [eFun, eInv, h1]
        · by_cases h2 : j.1 = m
          · simp only [eInv, dif_neg h1, dif_pos h2, eFun]
            exact Fin.ext h2.symm
          · have hjm : j.1 = m + 1 := by omega
            simp only [eInv, dif_neg h1, dif_neg h2, eFun, show ¬(m < m) by omega, ↓reduceDIte]
            exact Fin.ext hjm.symm }
  -- Indicator vector v on Fin (m + 1): 0 at i.1 = m - 1 (vertex m+1), 1 elsewhere
  let v : Fin (m + 1) → ℝ := fun i => if i.1 = m - 1 then 0 else 1
  -- Adjacency comparison between G_{m+1}(b') and G_m(b)
  have hadj_m2 : ∀ u : Fin (m + 4),
      adjDef (m + 1) b' ⟨m + 2, by omega⟩ u =
        decide (u.1 ≠ m + 2 ∧ u.1 ≠ m + 1) := by
    intro u
    dsimp [adjDef]
    by_cases hu : (⟨m + 2, by omega⟩ : Fin (m + 4)) = u
    · rw [dif_pos hu]; have hval : u.1 = m + 2 := (congrArg Fin.val hu).symm; simp [hval]
    · rw [dif_neg hu]
      have hne : u.1 ≠ m + 2 := fun h => hu (Fin.ext h.symm)
      by_cases hu3 : u.1 = m + 3
      · have hmax : max (m + 2) u.1 = m + 3 := by omega
        simp [hmax, hu3, hne, show m + 3 ≠ m + 1 by omega]
      · have hlt : u.1 < m + 2 := by omega
        have hmax : max (m + 2) u.1 = m + 2 := max_eq_left hlt.le
        have hmin : min (m + 2) u.1 = u.1 := min_eq_right hlt.le
        have hc1 : m + 2 ≠ m + 3 := by omega
        have hc2 : m + 2 ≠ 1 := by omega
        have hw : (if m + 2 = 2 then 0 else m + 2 - 1) = m + 1 := by rw [if_neg (by omega)]; omega
        have hsnoc : b' ⟨m + 2 - 2, by omega⟩ = false := by
          have : (⟨m + 2 - 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.val_last])
          rw [this]; simp [b']
        simp only [hmax, hmin, hc1, hc2, ↓reduceDIte, hw, hne, true_and]
        rw [hsnoc]; simp
  have hadj_emb : ∀ i j : Fin (m + 1),
      adjDef (m + 1) b' (f₂ (e (Sum.inr i))) (f₂ (e (Sum.inr j))) = adjDef m b (f₁ i) (f₁ j) := by
    intro i j
    -- Note f₂ (e (Sum.inr i)) is ⟨i.1 + 2⟩ if i < m, else ⟨m + 3⟩ (apex)
    -- and f₁ i is ⟨i.1 + 2⟩ (apex when i = m)
    by_cases hij : i = j
    · subst hij; simp [adjDef_self]
    · have hne : f₂ (e (Sum.inr i)) ≠ f₂ (e (Sum.inr j)) := fun h => hij (by
        have he := congrArg Fin.val h
        have h1 : e (Sum.inr i) = e (Sum.inr j) := Fin.ext (by simp [f₂] at he; omega)
        exact Sum.inr.inj (e.injective h1))
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have hfi : (f₂ (e (Sum.inr i))).1 = i.1 + 2 := by simp [e, eFun, f₂, hi]
        have hfj : (f₂ (e (Sum.inr j))).1 = j.1 + 2 := by simp [e, eFun, f₂, hj]
        have hne1 : f₁ i ≠ f₁ j := fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp [f₁] at this; omega))
        dsimp [adjDef]
        rw [dif_neg hne, dif_neg hne1]
        simp only [hfi, hfj, f₁]
        have hmax1 : max (i.1 + 2) (j.1 + 2) ≠ m + 3 := by omega
        have hmax2 : max (i.1 + 2) (j.1 + 2) ≠ m + 2 := by omega
        have hmax3 : max (i.1 + 2) (j.1 + 2) ≠ 1 := by omega
        simp only [hmax1, hmax2, hmax3, ↓reduceDIte]
        have hlt : max (i.1 + 2) (j.1 + 2) - 2 < m := by omega
        have hsn : b' ⟨max (i.1 + 2) (j.1 + 2) - 2, by omega⟩ = b ⟨max (i.1 + 2) (j.1 + 2) - 2, hlt⟩ := by
          have : (⟨max (i.1 + 2) (j.1 + 2) - 2, by omega⟩ : Fin (m + 1)) =
              Fin.castSucc ⟨max (i.1 + 2) (j.1 + 2) - 2, hlt⟩ := rfl
          dsimp only [b']; rw [this, Fin.snoc_castSucc]
        rw [hsn]
      · have hjm : j.1 = m := by omega
        have hfi : (f₂ (e (Sum.inr i))).1 = i.1 + 2 := by simp [e, eFun, f₂, hi]
        have hfj : f₂ (e (Sum.inr j)) = ⟨m + 3, by omega⟩ := Fin.ext (by simp [e, eFun, f₂, hj])
        have hfj1 : f₁ j = ⟨m + 2, by omega⟩ := Fin.ext (by simp [f₁, hjm])
        rw [hfj, hfj1, adjDef_apex (m + 1) b' _ (by rw [hfi]; omega), adjDef_apex m b _ (by simp [f₁]; omega)]
      · have him : i.1 = m := by omega
        have hfi : f₂ (e (Sum.inr i)) = ⟨m + 3, by omega⟩ := Fin.ext (by simp [e, eFun, f₂, hi])
        have hfi1 : f₁ i = ⟨m + 2, by omega⟩ := Fin.ext (by simp [f₁, him])
        have hfj : (f₂ (e (Sum.inr j))).1 = j.1 + 2 := by simp [e, eFun, f₂, hj]
        rw [hfi, hfi1, adjDef_symm (m + 1), adjDef_symm m,
          adjDef_apex (m + 1) b' _ (by rw [hfj]; omega), adjDef_apex m b _ (by simp [f₁]; omega)]
      · exfalso; apply hij; exact Fin.ext (by omega)
  have hdeg_m2 : lapReal (m + 1) b' ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = (m + 2 : ℝ) := by
    simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Int.cast_natCast]
    have hflt : (univ.filter (fun u : Fin (m + 4) => adjDef (m + 1) b' ⟨m + 2, by omega⟩ u = true)) =
        (univ.erase ⟨m + 2, by omega⟩).erase ⟨m + 1, by omega⟩ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_m2, decide_eq_true_eq,
        Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
      tauto
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    push_cast; ring
  -- Express M₂.submatrix e e as a block matrix
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (m + 2 : ℝ)
  let B : Matrix Unit (Fin (m + 1)) ℝ := Matrix.of fun _ j => -v j
  let C : Matrix (Fin (m + 1)) Unit ℝ := Matrix.of fun i _ => -v i
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M + Matrix.diagonal v
  have hblk : M₂.submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y
    cases x with
    | inl ux =>
      cases ux
      cases y with
      | inl uy =>
        cases uy
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply, M₂, e, eFun, f₂]
        exact hdeg_m2
      | inr j =>
        change lapReal (m + 1) b' ⟨m + 2, by omega⟩ (f₂ (e (Sum.inr j))) = -v j
        dsimp only [f₂, e, Equiv.coe_fn_mk, eFun]
        by_cases hlt : j.1 < m
        · simp only [dif_pos hlt]
          change lapReal (m + 1) b' ⟨m + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ = -v j
          have hne : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨j.1 + 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, if_neg hne, hadj_m2]
          by_cases hj : j.1 = m - 1
          · simp [v, hj]; omega
          · simp [v, hj]; omega
        · simp only [dif_neg hlt]
          change lapReal (m + 1) b' ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ = -v j
          have hne : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨m + 3, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this
          have hj : j.1 ≠ m - 1 := by omega
          simp [lapReal, lapInt, hadj_m2, v, hj]
    | inr i =>
      cases y with
      | inl uy =>
        cases uy
        change lapReal (m + 1) b' (f₂ (e (Sum.inr i))) ⟨m + 2, by omega⟩ = -v i
        rw [lapReal_symm]
        dsimp only [f₂, e, Equiv.coe_fn_mk, eFun]
        by_cases hlt : i.1 < m
        · simp only [dif_pos hlt]
          change lapReal (m + 1) b' ⟨m + 2, by omega⟩ ⟨i.1 + 2, by omega⟩ = -v i
          have hne : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨i.1 + 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, if_neg hne, hadj_m2]
          by_cases hi : i.1 = m - 1
          · simp [v, hi]; omega
          · simp [v, hi]; omega
        · simp only [dif_neg hlt]
          change lapReal (m + 1) b' ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ = -v i
          have hne : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨m + 3, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this
          have hi : i.1 ≠ m - 1 := by omega
          simp [lapReal, lapInt, hadj_m2, v, hi]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, D, Matrix.add_apply,
          Matrix.diagonal_apply, M₂, M]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, lapReal, lapInt, Matrix.map_apply, Matrix.of_apply, Int.cast_natCast]
          -- Degree of f₂(e(inr i)) in G_{m+1}(b') equals degree of f₁ i in G_m(b) + v i
          have hdeg_eq : (#(univ.filter (fun u : Fin (m + 4) => adjDef (m + 1) b' (f₂ (e (Sum.inr i))) u = true)) : ℝ) =
              (#(univ.filter (fun u : Fin (m + 3) => adjDef m b (f₁ i) u = true)) : ℝ) + v i := by
            -- Split Fin (m + 4) by extracting vertex m + 2
            let emb : Fin (m + 3) → Fin (m + 4) := fun u =>
              if h : u.1 < m + 2 then ⟨u.1, by omega⟩ else ⟨m + 3, by omega⟩
            have hemb_inj : Function.Injective emb := fun a c h => by
              dsimp [emb] at h
              split_ifs at h with ha hc hc <;>
                (have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega))
            have hbi : ∀ u : Fin (m + 3),
                adjDef (m + 1) b' (f₂ (e (Sum.inr i))) (emb u) = adjDef m b (f₁ i) u := by
              intro u
              by_cases hu : 2 ≤ u.1
              · have h1 : u = f₁ ⟨u.1 - 2, by omega⟩ := Fin.ext (by simp [f₁]; omega)
                have h2 : emb u = f₂ (e (Sum.inr ⟨u.1 - 2, by omega⟩)) := by
                  apply Fin.ext
                  dsimp [emb, f₂, e, eFun]
                  by_cases hlt : u.1 < m + 2
                  · have hlt' : u.1 - 2 < m := by omega
                    simp [hlt, hlt']; omega
                  · have hlt' : ¬(u.1 - 2 < m) := by omega
                    simp [hlt, hlt']
                rw [h2]; conv_rhs => rw [h1]
                exact hadj_emb i ⟨u.1 - 2, by omega⟩
              · -- u ∈ {0, 1}
                have hu2 : u.1 < m + 2 := by omega
                have hemb_u : (emb u).1 = u.1 := by simp [emb, hu2]
                by_cases hi : i.1 < m
                · have hfi : (f₂ (e (Sum.inr i))).1 = i.1 + 2 := by simp [e, eFun, f₂, hi]
                  have hne1 : f₂ (e (Sum.inr i)) ≠ emb u := fun h => by
                    have := congrArg Fin.val h; omega
                  have hne2 : f₁ i ≠ u := fun h => by
                    have := congrArg Fin.val h; simp [f₁] at this; omega
                  dsimp [adjDef]
                  rw [dif_neg hne1, dif_neg hne2]
                  simp only [hfi, hemb_u, f₁]
                  have hmax1 : max (i.1 + 2) u.1 = i.1 + 2 := max_eq_left (by omega)
                  have hmin1 : min (i.1 + 2) u.1 = u.1 := min_eq_right (by omega)
                  have hne_a : i.1 + 2 ≠ m + 3 := by omega
                  have hne_b : i.1 + 2 ≠ m + 2 := by omega
                  have hne_c : i.1 + 2 ≠ 1 := by omega
                  simp only [hmax1, hmin1, hne_a, hne_b, hne_c, ↓reduceDIte]
                  have hsn : b' ⟨i.1 + 2 - 2, by omega⟩ = b ⟨i.1 + 2 - 2, by omega⟩ := by
                    have : (⟨i.1 + 2 - 2, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1, hi⟩ :=
                      Fin.ext (by simp)
                    dsimp only [b']; rw [this, Fin.snoc_castSucc]
                    exact congrArg b (Fin.ext (by simp))
                  rw [hsn]
                · have him : i.1 = m := by omega
                  have hfi : f₂ (e (Sum.inr i)) = ⟨m + 3, by omega⟩ := Fin.ext (by simp [e, eFun, f₂, hi])
                  have hfi1 : f₁ i = ⟨m + 2, by omega⟩ := Fin.ext (by simp [f₁, him])
                  rw [hfi, hfi1, adjDef_symm (m + 1), adjDef_symm m,
                    adjDef_apex (m + 1) b' _ (by rw [hemb_u]; omega), adjDef_apex m b _ (by omega)]
            have hpart : (univ : Finset (Fin (m + 4))) = insert ⟨m + 2, by omega⟩ (univ.image emb) := by
              ext u
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
              by_cases hu : u.1 = m + 2
              · left; exact Fin.ext hu
              · right
                by_cases hlt : u.1 < m + 2
                · exact ⟨⟨u.1, by omega⟩, Fin.ext (by simp [emb, hlt])⟩
                · have hu3 : u.1 = m + 3 := by omega
                  exact ⟨⟨m + 2, by omega⟩, Fin.ext (by simp [emb, hu3])⟩
            have hnotmem : (⟨m + 2, by omega⟩ : Fin (m + 4)) ∉ univ.image emb := by
              intro h
              obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
              have hv := congrArg Fin.val hu
              dsimp [emb] at hv
              by_cases hlt : u.1 < m + 2
              · simp [hlt] at hv; omega
              · simp [hlt] at hv
            rw [Finset.card_filter, Finset.card_filter, hpart, Finset.sum_insert hnotmem,
              Finset.sum_image (fun a _ c _ h => hemb_inj h)]
            simp_rw [hbi]
            push_cast
            have htop : (if adjDef (m + 1) b' (f₂ (e (Sum.inr i))) ⟨m + 2, by omega⟩ = true then (1 : ℝ) else 0) = v i := by
              rw [adjDef_symm, hadj_m2]
              dsimp only [f₂, e, Equiv.coe_fn_mk, eFun, v]
              by_cases hi : i.1 = m - 1
              · have hilt : i.1 < m := by omega
                simp only [dif_pos hilt]
                simp [hi]; omega
              · by_cases hilt : i.1 < m
                · simp only [dif_pos hilt]
                  simp [hi]; omega
                · simp only [dif_neg hilt]
                  simp [hi]
            rw [htop]; ring
          exact hdeg_eq
        · have hne : f₂ (e (Sum.inr i)) ≠ f₂ (e (Sum.inr j)) := fun h => hij (by
            have he := congrArg Fin.val h
            have h1 : e (Sum.inr i) = e (Sum.inr j) := Fin.ext (by simp [f₂] at he; omega)
            exact Sum.inr.inj (e.injective h1))
          have hne1 : f₁ i ≠ f₁ j := fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; simp [f₁] at this; omega))
          simp only [if_neg hij, add_zero, lapReal, lapInt, Matrix.map_apply, Matrix.of_apply,
            if_neg hne, if_neg hne1, hadj_emb i j]
  -- Schur complement via det_fromBlocks₁₁
  have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  let Ainv : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (m + 2 : ℝ)⁻¹
  letI : Invertible A := ⟨Ainv, by
    ext u w; cases u; cases w; simp [A, Ainv, Matrix.mul_apply, hm2_pos.ne'], by
    ext u w; cases u; cases w; simp [A, Ainv, Matrix.mul_apply, hm2_pos.ne']⟩
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal v - (1 / (m + 2 : ℝ)) • Matrix.vecMulVec v v
  have hM₂_schur : M₂.det = (m + 2 : ℝ) * (M + E).det := by
    have hre : (M₂.submatrix e e).det = M₂.det := Matrix.det_reindex_self e.symm M₂
    rw [← hre, hblk, Matrix.det_fromBlocks₁₁]
    have hdetA : A.det = (m + 2 : ℝ) := by simp [A, Matrix.det_unique]
    rw [hdetA]
    congr 1; congr 1
    ext i j
    simp only [D, E, B, C, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.of_apply, smul_eq_mul]
    have hinv_val : (⅟ A) () () = (m + 2 : ℝ)⁻¹ := rfl
    rw [hinv_val]; ring
  rw [hM₂_schur]
  -- Express E explicitly as a finite list of nonnegative rank-1 PSD matrices
  let S : Finset (Fin (m + 1)) := univ.filter fun i : Fin (m + 1) => i.1 ≠ m - 1
  have hS_card : S.card = m := by
    have hS_eq : S = univ.erase ⟨m - 1, by omega⟩ := by
      ext i; simp [S, Fin.ext_iff]
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  let L_E : List (ℝ × (Fin (m + 1) → ℝ)) :=
    (S.toList.map fun i => (2 / (m + 2 : ℝ), Pi.single i (1 : ℝ))) ++
    ((S ×ˢ S).toList.map fun p => (1 / (2 * (m + 2 : ℝ)), Pi.single p.1 (1 : ℝ) - Pi.single p.2 (1 : ℝ)))
  have hL_E_nn : ∀ p ∈ L_E, 0 ≤ p.1 := by
    intro p hp
    simp only [L_E, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> positivity
  have hL_E_sum : (L_E.map fun p => p.1 • Matrix.vecMulVec p.2 p.2).sum = E := by
    simp only [L_E, List.map_append, List.sum_append, List.map_map]
    -- Convert list sums to finset sums entrywise
    ext a c
    have hsum_apply : ∀ (l : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)),
        l.sum a c = (l.map fun X => X a c).sum := by
      intro l; induction l with
      | nil => simp
      | cons X Xs ih => simp [ih]
    rw [Matrix.add_apply, hsum_apply, hsum_apply, List.map_map, List.map_map]
    have hmap_sum : ∀ {α : Type} (s : Finset α) (f : α → ℝ), (s.toList.map f).sum = ∑ x ∈ s, f x := fun s f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap_sum S, hmap_sum (S ×ˢ S)]
    simp only [Function.comp_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.sub_apply, E, Matrix.sub_apply, Matrix.diagonal_apply, v]
    have hterm1 : (∑ i ∈ S, 2 / (m + 2 : ℝ) * ((Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) a *
          (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) c)) =
        if a = c ∧ a ∈ S then 2 / (m + 2 : ℝ) else 0 := by
      by_cases hac : a = c
      · subst hac
        by_cases ha : a ∈ S
        · rw [if_pos ⟨rfl, ha⟩, Finset.sum_eq_single a]
          · simp
          · intro i _ hia; simp [Pi.single_apply, hia.symm]
          · intro h; exact absurd ha h
        · rw [if_neg (by tauto)]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hia : a ≠ i := fun h => ha (h ▸ hi)
          simp [Pi.single_apply, hia]
      · rw [if_neg (by tauto)]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases ha : a = i
        · subst ha; simp [Pi.single_apply, Ne.symm hac]
        · simp [Pi.single_apply, ha]
    have hterm2 : (∑ p ∈ S ×ˢ S,
        1 / (2 * (m + 2 : ℝ)) * (((Pi.single p.1 (1 : ℝ) : Fin (m + 1) → ℝ) a - (Pi.single p.2 (1 : ℝ) : Fin (m + 1) → ℝ) a) *
          ((Pi.single p.1 (1 : ℝ) : Fin (m + 1) → ℝ) c - (Pi.single p.2 (1 : ℝ) : Fin (m + 1) → ℝ) c))) =
        if a ∈ S ∧ c ∈ S then (if a = c then ((m : ℝ) - 1) / (m + 2 : ℝ) else -1 / (m + 2 : ℝ)) else 0 := by
      rw [← Finset.mul_sum, Finset.sum_product]
      by_cases ha : a ∈ S
      · by_cases hc : c ∈ S
        · rw [if_pos ⟨ha, hc⟩]
          have hinner : ∀ x ∈ S, ∑ y ∈ S,
              ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a) *
              ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c) =
              (if a = x then (1 : ℝ) else 0) * (if c = x then (m : ℝ) else 0) -
              (if a = x then (1 : ℝ) else 0) - (if c = x then (1 : ℝ) else 0) +
              (if a = c then (1 : ℝ) else 0) := by
            intro x _
            have hexp : ∀ y : Fin (m + 1),
                ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a) *
                ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c) =
                (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c -
                (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c -
                (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c +
                (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c := fun y => by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              hS_card, nsmul_eq_mul]
            have hs1 : ∑ y ∈ S, (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c = if a = x then 1 else 0 := by
              rw [← Finset.mul_sum, Finset.sum_eq_single c]
              · simp [Pi.single_apply]
              · intro y _ hyc; simp [Pi.single_apply, Ne.symm hyc]
              · intro h; exact absurd hc h
            have hs2 : ∑ y ∈ S, (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c = if c = x then 1 else 0 := by
              rw [← Finset.sum_mul, Finset.sum_eq_single a]
              · simp [Pi.single_apply]
              · intro y _ hya; simp [Pi.single_apply, Ne.symm hya]
              · intro h; exact absurd ha h
            have hs3 : ∑ y ∈ S, (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a * (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c = if a = c then 1 else 0 := by
              by_cases hac : a = c
              · subst hac; rw [if_pos rfl, Finset.sum_eq_single a]
                · simp
                · intro y _ hya; simp [Pi.single_apply, Ne.symm hya]
                · intro h; exact absurd ha h
              · rw [if_neg hac]; refine Finset.sum_eq_zero fun y _ => ?_
                by_cases hya : a = y
                · subst hya; simp [Pi.single_apply, Ne.symm hac]
                · simp [Pi.single_apply, hya]
            rw [hs1, hs2, hs3]
            simp only [Pi.single_apply]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hinner]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            hS_card, nsmul_eq_mul]
          have hxa : ∑ x ∈ S, (if a = x then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a] <;> simp [ha]
            intro x _ hxa; simp [Ne.symm hxa]
          have hxc : ∑ x ∈ S, (if c = x then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single c] <;> simp [hc]
            intro x _ hxc; simp [Ne.symm hxc]
          have hxac : ∑ x ∈ S, (if a = x then (1 : ℝ) else 0) * (if c = x then (m : ℝ) else 0) =
              if a = c then (m : ℝ) else 0 := by
            by_cases hac : a = c
            · subst hac; rw [if_pos rfl, Finset.sum_eq_single a]
              · simp
              · intro x _ hxa; simp [Ne.symm hxa]
              · intro h; exact absurd ha h
            · rw [if_neg hac]; refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxa : a = x
              · subst hxa; simp [Ne.symm hac]
              · simp [hxa]
          rw [hxa, hxc, hxac]
          by_cases hac : a = c <;> simp [hac] <;> field_simp [hm2_pos.ne'] <;> ring
        · rw [if_neg (by tauto)]
          have hz : ∑ x ∈ S, ∑ y ∈ S,
              ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a) *
              ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c) = 0 := by
            refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
            have hcx : c ≠ x := fun h => hc (h ▸ hx)
            have hcy : c ≠ y := fun h => hc (h ▸ hy)
            simp [Pi.single_apply, hcx, hcy]
          rw [hz, mul_zero]
      · rw [if_neg (by tauto)]
        have hz : ∑ x ∈ S, ∑ y ∈ S,
            ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) a - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) a) *
            ((Pi.single x (1 : ℝ) : Fin (m + 1) → ℝ) c - (Pi.single y (1 : ℝ) : Fin (m + 1) → ℝ) c) = 0 := by
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
          have hax : a ≠ x := fun h => ha (h ▸ hx)
          have hay : a ≠ y := fun h => ha (h ▸ hy)
          simp [Pi.single_apply, hax, hay]
        rw [hz, mul_zero]
    rw [hterm1, hterm2]
    have ha_mem : a ∈ S ↔ a.1 ≠ m - 1 := by simp [S]
    have hc_mem : c ∈ S ↔ c.1 ≠ m - 1 := by simp [S]
    by_cases ha : a.1 = m - 1 <;> by_cases hc : c.1 = m - 1 <;> by_cases hac : a = c <;>
      simp [ha, hc, hac, ha_mem, hc_mem] <;> field_simp [hm2_pos.ne'] <;> ring
  -- Apply rank-1 ratio monotonicity with C := (m + 3) • 1
  let Cmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (m + 3 : ℝ) • 1
  have hm3_pos : (0 : ℝ) < (m + 3 : ℝ) := by positivity
  have hCmat_pd : Cmat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp [Cmat, Matrix.one_apply, eq_comm]
    · have heval : star x ⬝ᵥ Cmat.mulVec x = (m + 3 : ℝ) * ∑ i : Fin (m + 1), (x i) ^ 2 := by
        simp only [star_trivial, Cmat, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sq]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heval]
      apply mul_pos hm3_pos
      have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hCmat_ge_M : (Cmat - M).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial, Cmat, M,
        Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply, eq_comm]
      rw [lapReal_symm]
    · let y : Fin (m + 3) → ℝ := fun u =>
        if h : 2 ≤ u.1 then x ⟨u.1 - 2, by omega⟩ else 0
      have hMx : x ⬝ᵥ M.mulVec x = y ⬝ᵥ (lapReal m b).mulVec y := by
        simp only [dotProduct, Matrix.mulVec, M, Matrix.submatrix_apply]
        have hsum_y : ∀ g : Fin (m + 3) → ℝ,
            ∑ u : Fin (m + 3), y u * g u = ∑ i : Fin (m + 1), x i * g (f₁ i) := by
          intro g
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0 : y 0 = 0 := by simp [y]
          have h1 : y (Fin.succ 0) = 0 := by simp [y]
          rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add]
          exact Finset.sum_congr rfl fun i _ => by
            have hge : 2 ≤ (Fin.succ (Fin.succ i)).1 := by simp
            simp only [y, dif_pos hge, Fin.val_succ, f₁]
            exact congrArg₂ (· * ·) (congrArg x (Fin.ext (by simp))) (congrArg g (Fin.ext (by simp)))
        rw [hsum_y]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hcomm : ∑ v : Fin (m + 3), lapReal m b (f₁ i) v * y v =
            ∑ v : Fin (m + 3), y v * lapReal m b (f₁ i) v :=
          Finset.sum_congr rfl fun v _ => mul_comm _ _
        rw [hcomm, hsum_y]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hsum_sq : ∑ u : Fin (m + 3), (y u) ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : y 0 = 0 := by simp [y]
        have h1 : y (Fin.succ 0) = 0 := by simp [y]
        rw [h0, h1]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact Finset.sum_congr rfl fun i _ => by
          have hge : 2 ≤ (Fin.succ (Fin.succ i)).1 := by simp
          simp only [y, dif_pos hge, Fin.val_succ]
          exact congrArg (fun t => (x t) ^ 2) (Fin.ext (by simp))
      have hCx : x ⬝ᵥ Cmat.mulVec x = (m + 3 : ℝ) * ∑ i : Fin (m + 1), (x i) ^ 2 := by
        simp only [Cmat, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sq]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      rw [hCx, hMx, ← hsum_sq]
      exact lapReal_quad_le_complete m b y
  have hratio := det_add_rank1_list_ratio_ge L_E hL_E_nn M Cmat hM_pd hCmat_pd hCmat_ge_M
  rw [hL_E_sum] at hratio
  -- Exact evaluation of (Cmat + E).det and Cmat.det
  have hCmat_det : Cmat.det = (m + 3 : ℝ) ^ (m + 1) := by
    simp [Cmat, Matrix.det_smul]
  let Ddiag : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal fun i => (m + 3 : ℝ) + v i
  have hDdiag_pd : Ddiag.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; by_cases h : i = j <;> simp [Ddiag, Matrix.diagonal_apply, h, Ne.symm]
    · have heval : star x ⬝ᵥ Ddiag.mulVec x = ∑ i : Fin (m + 1), ((m + 3 : ℝ) + v i) * (x i) ^ 2 := by
        simp only [star_trivial, dotProduct, Ddiag, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heval]
      have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      have hv_nn : ∀ j, 0 ≤ v j := fun j => by dsimp [v]; split_ifs <;> norm_num
      exact Finset.sum_pos' (fun j _ => mul_nonneg (by linarith [hv_nn j]) (sq_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos (by linarith [hv_nn i]) (sq_pos_of_ne_zero hi)⟩
  have hCE_eq : Cmat + E = Ddiag + (-(1 / (m + 2 : ℝ))) • Matrix.vecMulVec v v := by
    ext i j
    simp only [Cmat, E, Ddiag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hDdiag_det : Ddiag.det = (m + 4 : ℝ) ^ m * (m + 3 : ℝ) := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase univ (fun i : Fin (m + 1) => (m + 3 : ℝ) + v i)
      (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin (m + 1)))]
    have h0 : (m + 3 : ℝ) + v ⟨m - 1, by omega⟩ = m + 3 := by simp [v]
    have hrest : ∏ i ∈ univ.erase (⟨m - 1, by omega⟩ : Fin (m + 1)), ((m + 3 : ℝ) + v i) =
        (m + 4 : ℝ) ^ m := by
      have hcon : ∀ i ∈ univ.erase (⟨m - 1, by omega⟩ : Fin (m + 1)), (m + 3 : ℝ) + v i = m + 4 := by
        intro i hi
        have hne : i.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [v, hne]; ring
      rw [Finset.prod_congr rfl hcon, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      simp
    rw [h0, hrest]; ring
  have hDdiag_inv : Ddiag⁻¹ = Matrix.diagonal fun i => ((m + 3 : ℝ) + v i)⁻¹ := by
    have hmul : Ddiag * Matrix.diagonal (fun i => ((m + 3 : ℝ) + v i)⁻¹) = 1 := by
      ext i j
      simp only [Ddiag, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hv_nn : 0 ≤ v i := by dsimp [v]; split_ifs <;> norm_num
        have hpos : (m + 3 : ℝ) + v i ≠ 0 := by linarith
        simp [hpos]
      · simp [hij]
    exact Matrix.inv_eq_right_inv hmul
  have hvDv : v ⬝ᵥ Ddiag⁻¹.mulVec v = (m : ℝ) / (m + 4 : ℝ) := by
    rw [hDdiag_inv]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin (m + 1)))]
    have h0 : v ⟨m - 1, by omega⟩ = 0 := by simp [v]
    rw [h0, zero_mul, zero_add]
    have hcon : ∀ i ∈ univ.erase (⟨m - 1, by omega⟩ : Fin (m + 1)),
        v i * (((m + 3 : ℝ) + v i)⁻¹ * v i) = 1 / (m + 4 : ℝ) := by
      intro i hi
      have hne : i.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [v, if_neg hne, one_mul, mul_one, one_div]
      congr 1; ring
    rw [Finset.sum_congr rfl hcon, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
    simp [div_eq_mul_inv]
  have hCE_det : (Cmat + E).det =
      (m + 4 : ℝ) ^ m * (m + 3 : ℝ) * (1 - (m : ℝ) / ((m + 2 : ℝ) * (m + 4 : ℝ))) := by
    rw [hCE_eq, det_add_smul_vecMulVec Ddiag hDdiag_pd _ v, hDdiag_det, hvDv]
    congr 1
    have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
    have hm4 : (m + 4 : ℝ) ≠ 0 := by positivity
    field_simp [hm2, hm4]; ring
  -- Show (3 / 2) * Cmat.det ≤ (Cmat + E).det for all m ≥ 4
  have h32 : (3 / 2 : ℝ) * Cmat.det ≤ (Cmat + E).det := by
    rw [hCmat_det, hCE_det]
    have hrew : (m + 4 : ℝ) ^ m * (m + 3 : ℝ) * (1 - (m : ℝ) / ((m + 2 : ℝ) * (m + 4 : ℝ))) =
        (m + 3 : ℝ) ^ (m + 1) * (((m + 4 : ℝ) / (m + 3 : ℝ)) ^ (m - 1) *
          (((m : ℝ) ^ 2 + 5 * m + 8) / ((m + 2 : ℝ) * (m + 3 : ℝ)))) := by
      have hpow_split : (m + 4 : ℝ) ^ m = (m + 4 : ℝ) ^ (m - 1) * (m + 4 : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      have hpow3_split : (m + 3 : ℝ) ^ (m + 1) = (m + 3 : ℝ) ^ (m - 1) * (m + 3 : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split, hpow3_split, div_pow]
      have hm4 : (m + 4 : ℝ) ≠ 0 := by positivity
      have hm3 : (m + 3 : ℝ) ≠ 0 := by positivity
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hm4, hm3, hm2]; ring
    rw [hrew]
    have hCpos : (0 : ℝ) < (m + 3 : ℝ) ^ (m + 1) := by positivity
    rw [mul_comm ((3 / 2 : ℝ)) _]
    refine mul_le_mul_of_nonneg_left ?_ hCpos.le
    by_cases hm4 : m = 4
    · subst hm4; norm_num
    · have hm5 : 5 ≤ m := by omega
      have hbern : 1 + ((m - 1 : ℕ) : ℝ) * (1 / (m + 3 : ℝ)) ≤
          ((m + 4 : ℝ) / (m + 3 : ℝ)) ^ (m - 1) := by
        have heq : (m + 4 : ℝ) / (m + 3 : ℝ) = 1 + 1 / (m + 3 : ℝ) := by
          field_simp [hm3_pos.ne']; ring
        rw [heq]
        have hnn : (0 : ℝ) ≤ 1 / (m + 3 : ℝ) := by positivity
        exact one_add_mul_le_pow (by linarith) (m - 1)
      have hge32 : (3 / 2 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * (1 / (m + 3 : ℝ)) := by
        have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hsub, ← sub_nonneg]
        have : 1 + ((m : ℝ) - 1) * (1 / (m + 3 : ℝ)) - 3 / 2 =
            ((m : ℝ) - 5) / (2 * (m + 3 : ℝ)) := by field_simp [hm3_pos.ne']; ring
        rw [this]
        exact div_nonneg (by linarith) (by positivity)
      have hfrac_ge1 : (1 : ℝ) ≤ ((m : ℝ) ^ 2 + 5 * m + 8) / ((m + 2 : ℝ) * (m + 3 : ℝ)) := by
        rw [one_le_div (by positivity)]
        nlinarith
      calc (3 / 2 : ℝ) = (3 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((m + 4 : ℝ) / (m + 3 : ℝ)) ^ (m - 1) *
            (((m : ℝ) ^ 2 + 5 * m + 8) / ((m + 2 : ℝ) * (m + 3 : ℝ))) :=
          mul_le_mul (le_trans hge32 hbern) hfrac_ge1 (by norm_num) (by positivity)
  have hCpos : 0 < Cmat.det := hCmat_pd.det_pos
  have hME : (3 / 2 : ℝ) * M.det ≤ (M + E).det := by
    have h1 : (3 / 2 : ℝ) * M.det * Cmat.det ≤ M.det * (Cmat + E).det := by
      have := mul_le_mul_of_nonneg_left h32 hM_pd.det_pos.le
      linarith
    have h2 : (3 / 2 : ℝ) * M.det * Cmat.det ≤ Cmat.det * (M + E).det := le_trans h1 hratio
    nlinarith
  nlinarith

private lemma hmComp4_ge_89 : ∀ b : Fin 4 → Bool, 89 ≤ (hmComp 4 b).1 := by
  decide

private lemma hmDef_mean_log (m : ℕ) (hm : 4 ≤ m) :
    (1 / 2 : ℝ) * (m + 1 : ℝ) * Real.log (m + 1 : ℝ) ≤
      (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, Real.log (hmDef b 0 0 : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hcard : (univ : Finset (Fin 4 → Bool)).card = 16 := by decide
    have hterm : ∀ b : Fin 4 → Bool, (1 / 2 : ℝ) * (4 + 1 : ℝ) * Real.log (4 + 1 : ℝ) ≤
        Real.log (hmDef b 0 0 : ℝ) := by
      intro b
      have h89_int : (89 : ℤ) ≤ hmDef b 0 0 := by
        rw [hmDef_eq_hmComp]; exact hmComp4_ge_89 b
      have h89 : (89 : ℝ) ≤ (hmDef b 0 0 : ℝ) := by exact_mod_cast h89_int
      have hlog89 : (1 / 2 : ℝ) * 5 * Real.log 5 ≤ Real.log 89 := by
        have hpow : (5 : ℝ) ^ 5 ≤ (89 : ℝ) ^ 2 := by norm_num
        have h1 := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at h1
        push_cast at h1; linarith
      have h2 : Real.log 89 ≤ Real.log (hmDef b 0 0 : ℝ) := Real.log_le_log (by norm_num) h89
      norm_num at hlog89 ⊢; linarith
    calc (1 / 2 : ℝ) * ((4 : ℕ) + 1 : ℝ) * Real.log ((4 : ℕ) + 1 : ℝ)
        = (1 / (2 : ℝ) ^ 4) * ∑ _b : Fin 4 → Bool, (1 / 2 : ℝ) * (4 + 1 : ℝ) * Real.log (4 + 1 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ (1 / (2 : ℝ) ^ 4) * ∑ b : Fin 4 → Bool, Real.log (hmDef b 0 0 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hterm b) (by positivity)
  | succ k hk ih =>
    -- Split sum over Fin (k + 1) → Bool using Fin.snocEquiv
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun b => (b (Fin.last k), Fin.init b)
        left_inv := fun p => Prod.ext (by simp) (by simp [Fin.init_snoc])
        right_inv := fun b => Fin.snoc_init_self b }
    have hsplit : ∑ b' : Fin (k + 1) → Bool, Real.log (hmDef b' 0 0 : ℝ) =
        ∑ b : Fin k → Bool, (Real.log (hmDef (Fin.snoc b true) 0 0 : ℝ) +
          Real.log (hmDef (Fin.snoc b false) 0 0 : ℝ)) := by
      rw [← Fintype.sum_equiv e (fun p => Real.log (hmDef (e p) 0 0 : ℝ)) _ (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      rfl
    have hpair : ∀ b : Fin k → Bool,
        2 * Real.log (hmDef b 0 0 : ℝ) + Real.log 3 + Real.log (k + 2 : ℝ) ≤
          Real.log (hmDef (Fin.snoc b true) 0 0 : ℝ) + Real.log (hmDef (Fin.snoc b false) 0 0 : ℝ) := by
      intro b
      have hpos00 : (0 : ℝ) < (hmDef b 0 0 : ℝ) := by
        exact_mod_cast (hmDef_pos_and_le k (by omega) b 0 0).1
      have hpos10 : (0 : ℝ) < (hmDef b 1 0 : ℝ) := by
        exact_mod_cast (hmDef_pos_and_le k (by omega) b 1 0).1
      have ht_ge : 2 * (hmDef b 0 0 : ℝ) ≤ (hmDef (Fin.snoc b true) 0 0 : ℝ) := by
        have hsn := congrFun (congrFun (hm_snoc_true k (by omega) b) 0) 0
        rw [mat2_mul_apply] at hsn
        have hB00 : BMat 0 0 = 2 := rfl
        have hB01 : BMat 0 1 = 1 := rfl
        rw [hB00, hB01, one_mul] at hsn
        have hcast : (hmDef (Fin.snoc b true) 0 0 : ℝ) = 2 * (hmDef b 0 0 : ℝ) + (hmDef b 1 0 : ℝ) := by
          exact_mod_cast hsn
        linarith
      have hf_ge : (3 / 2 : ℝ) * (k + 2 : ℝ) * (hmDef b 0 0 : ℝ) ≤ (hmDef (Fin.snoc b false) 0 0 : ℝ) :=
        hmDef_snoc_false_ge k hk b
      have hlt : Real.log (2 * (hmDef b 0 0 : ℝ)) ≤ Real.log (hmDef (Fin.snoc b true) 0 0 : ℝ) :=
        Real.log_le_log (by positivity) ht_ge
      have hlf : Real.log ((3 / 2 : ℝ) * (k + 2 : ℝ) * (hmDef b 0 0 : ℝ)) ≤
          Real.log (hmDef (Fin.snoc b false) 0 0 : ℝ) :=
        Real.log_le_log (by positivity) hf_ge
      rw [Real.log_mul (by norm_num) hpos00.ne'] at hlt
      rw [Real.log_mul (by positivity) hpos00.ne', Real.log_mul (by norm_num) (by positivity)] at hlf
      have hlog3 : Real.log 2 + Real.log (3 / 2 : ℝ) = Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have hcard_k : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have havg_step : (1 / (2 : ℝ) ^ k) * (∑ b : Fin k → Bool, Real.log (hmDef b 0 0 : ℝ)) +
        (1 / 2 : ℝ) * (Real.log 3 + Real.log (k + 2 : ℝ)) ≤
        (1 / (2 : ℝ) ^ (k + 1)) * ∑ b' : Fin (k + 1) → Bool, Real.log (hmDef b' 0 0 : ℝ) := by
      rw [hsplit]
      have hsum_ge := Finset.sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin k → Bool))) => hpair b
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_k, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hsum_ge
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1) by positivity)
      have hsimp : (1 / (2 : ℝ) ^ (k + 1)) * (2 * ∑ b : Fin k → Bool, Real.log (hmDef b 0 0 : ℝ) +
          (2 : ℝ) ^ k * Real.log 3 + (2 : ℝ) ^ k * Real.log (k + 2 : ℝ)) =
          (1 / (2 : ℝ) ^ k) * (∑ b : Fin k → Bool, Real.log (hmDef b 0 0 : ℝ)) +
          (1 / 2 : ℝ) * (Real.log 3 + Real.log (k + 2 : ℝ)) := by
        rw [pow_succ]; field_simp [h2k.ne']; ring
      rw [Finset.sum_add_distrib]
      linarith
    -- Show (k + 1) * log((k + 2) / (k + 1)) ≤ 1 ≤ log 3
    have hlog_inc : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) by positivity)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring
      rw [hsub] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      have hcan : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by
        field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
      linarith
    have hone_le_log3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
    have hlog_div : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) = Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) :=
      Real.log_div (by positivity) (by positivity)
    rw [hlog_div] at hlog_inc
    have hcast_k1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast_k1]
    linarith

end R4H1R1H2Helpers

open Classical in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H1_R1.H2 := by
  intro m hm
  change (∀ b : Fin m → Bool, ∀ i j : Fin 2, 0 < hmDef b i j ∧ hmDef b i j ≤ ((m + 3 : ℕ) : ℤ) ^ (m + 3)) ∧
    (1 / 2 : ℝ) * (m + 1 : ℝ) * Real.log (m + 1 : ℝ) ≤
      (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, Real.log (hmDef b 0 0 : ℝ) ∧
    (∃ b₁ b₂ : Fin m → Bool, hmDef b₁ * hmDef b₂ ≠ hmDef b₂ * hmDef b₁)
  exact ⟨fun b i j => hmDef_pos_and_le m (by omega) b i j, hmDef_mean_log m hm, hmDef_noncomm m hm⟩
