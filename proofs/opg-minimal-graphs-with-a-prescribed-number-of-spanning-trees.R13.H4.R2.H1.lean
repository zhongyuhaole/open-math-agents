import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2

-- Proof of R13.H4.R2.H1:
--   1. Exact left-multiplication recursion hm(snoc b true) = B * hm(b) (B = [[2,1],[1,1]])
--      via symmetric zero-row-sum cofactor equality + degree-2/rank-1 determinant expansion.
--   2. Explicit m-independent B^(m-4)-conjugated core {r₂, r₃, r₄, r₅} ⊆ ⟨S_m⟩ for all m ≥ 4.
--   3. Exact determinants (= 1) and Dickson invariants (Borel gcd = 1, dihedral gcd = 36).

section R13H4R2H1Helpers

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
private def r₂Mat : Matrix (Fin 2) (Fin 2) ℤ := ![![-3277, 5305], ![-2015, 3262]]
private def r₃Mat : Matrix (Fin 2) (Fin 2) ℤ := ![![-6010, 9729], ![-3489, 5648]]
private def r₄Mat : Matrix (Fin 2) (Fin 2) ℤ := ![![-17067, 27623], ![-9890, 16007]]
private def r₅Mat : Matrix (Fin 2) (Fin 2) ℤ := ![![-11267, 18239], ![-3628, 5873]]

private lemma hm_M11 : hmDef (mkVec 2 []) = BMat ^ 3 := by
  rw [hmDef_eq_hmComp, show hmComp 2 (mkVec 2 []) = (13, 8, 8, 5) by decide]
  have hB3 : BMat ^ 3 = mk2 13 8 8 5 := by
    rw [pow_succ BMat 2, pow_succ BMat 1, pow_one, mat2_mul_eq, mat2_mul_eq]
    apply mat2_eq <;> norm_num [BMat, mk2]
  rw [hB3]; rfl

private lemma hm_M20 : hmDef (mkVec 2 [false, false]) = mk2 19 21 9 10 := by
  rw [hmDef_eq_hmComp, show hmComp 2 (mkVec 2 [false, false]) = (19, 21, 9, 10) by decide]; rfl

private lemma hm_M30 : hmDef (mkVec 3 [false, true, false]) = mk2 86 99 33 38 := by
  rw [hmDef_eq_hmComp, show hmComp 3 (mkVec 3 [false, true, false]) = (86, 99, 33, 38) by decide]; rfl

private lemma hm_M300 : hmDef (mkVec 3 [false, false, false]) = mk2 127 209 48 79 := by
  rw [hmDef_eq_hmComp, show hmComp 3 (mkVec 3 [false, false, false]) = (127, 209, 48, 79) by decide]; rfl

private lemma hm_M40 : hmDef (mkVec 4 [false, true, true, false]) = mk2 382 441 123 142 := by
  rw [hmDef_eq_hmComp, show hmComp 4 (mkVec 4 [false, true, true, false]) = (382, 441, 123, 142) by decide]; rfl

-- Computable integer 2x2 tuple helpers for fast Dickson invariant checks
private def cmC (a c : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  let mul (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
    (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
     x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
  let iv (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)
  let q := mul (mul a c) (mul (iv a) (iv c))
  (q.1 + q.2.2.2 - 2).natAbs

private lemma cm_eq_cmC (A C : Matrix (Fin 2) (Fin 2) ℤ) :
    ((A * C * inv2 A * inv2 C).trace - 2).natAbs =
    cmC (A 0 0, A 0 1, A 1 0, A 1 1) (C 0 0, C 0 1, C 1 0, C 1 1) := by
  have htr : (A * C * inv2 A * inv2 C).trace =
      (A * C * inv2 A * inv2 C) 0 0 + (A * C * inv2 A * inv2 C) 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]; rfl
  rw [htr]
  simp only [mat2_mul_apply]
  simp only [inv2, cmC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  congr 1; ring

private lemma mat2_pow_eq (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ∀ k : ℕ, A ^ k = (Nat.iterate (fun x : ℤ × ℤ × ℤ × ℤ =>
      (x.1*A 0 0+x.2.1*A 1 0, x.1*A 0 1+x.2.1*A 1 1,
       x.2.2.1*A 0 0+x.2.2.2*A 1 0, x.2.2.1*A 0 1+x.2.2.2*A 1 1)) k (1, 0, 0, 1) |>
      fun p => mk2 p.1 p.2.1 p.2.2.1 p.2.2.2)
  | 0 => by apply mat2_eq <;> simp [mk2]
  | k + 1 => by
    rw [pow_succ, mat2_pow_eq A k, Function.iterate_succ_apply', mat2_mul_eq]
    apply mat2_eq <;> simp [mk2]

end R13H4R2H1Helpers

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2.H1 := by
  dsimp [OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2.H1]
  change (∀ m, 2 ≤ m → ∀ b : Fin m → Bool, hmDef (Fin.snoc b true) = BMat * hmDef b) ∧
    (∀ m, 4 ≤ m → ∃ b₁ b₂ b₃ b₄ b₅ : Fin m → Bool, hmDef b₁ = BMat ^ (m + 1) ∧
      hmDef b₂ * inv2 (hmDef b₁) = BMat ^ (m - 4) * r₂Mat * BiMat ^ (m - 4) ∧
      hmDef b₃ * inv2 (hmDef b₁) = BMat ^ (m - 4) * r₃Mat * BiMat ^ (m - 4) ∧
      hmDef b₄ * inv2 (hmDef b₁) = BMat ^ (m - 4) * r₄Mat * BiMat ^ (m - 4) ∧
      hmDef b₅ * inv2 (hmDef b₁) = BMat ^ (m - 4) * r₅Mat * BiMat ^ (m - 4)) ∧
    r₂Mat.det = 1 ∧ r₃Mat.det = 1 ∧ r₄Mat.det = 1 ∧ r₅Mat.det = 1 ∧
    Nat.gcd (Nat.gcd (((r₂Mat * r₃Mat * inv2 r₂Mat * inv2 r₃Mat).trace - 2).natAbs)
                     (((r₂Mat * r₄Mat * inv2 r₂Mat * inv2 r₄Mat).trace - 2).natAbs))
            (((r₃Mat * r₅Mat * inv2 r₃Mat * inv2 r₅Mat).trace - 2).natAbs) = 1 ∧
    Nat.gcd (Nat.gcd (((r₂Mat ^ 2 * r₃Mat ^ 2 * inv2 (r₂Mat ^ 2) * inv2 (r₃Mat ^ 2)).trace - 2).natAbs)
                     (((r₂Mat ^ 2 * r₄Mat ^ 2 * inv2 (r₂Mat ^ 2) * inv2 (r₄Mat ^ 2)).trace - 2).natAbs))
            (((r₃Mat ^ 2 * r₅Mat ^ 2 * inv2 (r₃Mat ^ 2) * inv2 (r₅Mat ^ 2)).trace - 2).natAbs) = 36
  refine ⟨hm_snoc_true, ?_,
    by rw [Matrix.det_fin_two]; norm_num [r₂Mat],
    by rw [Matrix.det_fin_two]; norm_num [r₃Mat],
    by rw [Matrix.det_fin_two]; norm_num [r₄Mat],
    by rw [Matrix.det_fin_two]; norm_num [r₅Mat], ?_, ?_⟩
  · intro m hm
    let b₁ : Fin m → Bool := mkVec m []
    let b₂ : Fin m → Bool := mkVec m [false, false]
    let b₃ : Fin m → Bool := mkVec m [false, true, false]
    let b₄ : Fin m → Bool := mkVec m [false, false, false]
    let b₅ : Fin m → Bool := mkVec m [false, true, true, false]
    have hb₁ : hmDef b₁ = BMat ^ (m + 1) := by
      rw [hm_mkVec_eq 2 m (by decide) (by omega) [] (by decide), hm_M11, ← pow_add]
      congr 1; omega
    have hinv₁ : inv2 (hmDef b₁) = BiMat ^ (m + 1) := by rw [hb₁, inv2_BMat_pow]
    have hconj : ∀ (k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (pre : List Bool) (hlen : pre.length ≤ k)
        (M r : Matrix (Fin 2) (Fin 2) ℤ),
        hmDef (mkVec k pre) = M →
        BMat ^ (4 - k) * (M * BiMat ^ (k + 1)) * BiMat ^ (4 - k) = r →
        k ≤ 4 →
        hmDef (mkVec m pre) * inv2 (hmDef b₁) = BMat ^ (m - 4) * r * BiMat ^ (m - 4) := by
      intro k hk hkm pre hlen M r hM hr hk4
      rw [hm_mkVec_eq k m hk hkm pre hlen, hM, hinv₁]
      have hsplitB : BMat ^ (m - k) = BMat ^ (m - 4) * BMat ^ (4 - k) := by
        rw [← pow_add]; congr 1; omega
      have hsplitBi : BiMat ^ (m + 1) = BiMat ^ (k + 1) * BiMat ^ (4 - k) * BiMat ^ (m - 4) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hsplitB, hsplitBi, ← hr]
      simp only [Matrix.mul_assoc]
    refine ⟨b₁, b₂, b₃, b₄, b₅, hb₁, ?_, ?_, ?_, ?_⟩
    · exact hconj 2 (by decide) (by omega) [false, false] (by decide) _ r₂Mat hm_M20
        (by rw [mat2_pow_eq BMat 2, mat2_pow_eq BiMat 3, mat2_pow_eq BiMat 2]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [mat2_mul_eq, mat2_mul_eq, mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat, mk2, r₂Mat]) (by decide)
    · exact hconj 3 (by decide) (by omega) [false, true, false] (by decide) _ r₃Mat hm_M30
        (by rw [mat2_pow_eq BMat 1, mat2_pow_eq BiMat 4, mat2_pow_eq BiMat 1]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [mat2_mul_eq, mat2_mul_eq, mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat, mk2, r₃Mat]) (by decide)
    · exact hconj 3 (by decide) (by omega) [false, false, false] (by decide) _ r₄Mat hm_M300
        (by rw [mat2_pow_eq BMat 1, mat2_pow_eq BiMat 4, mat2_pow_eq BiMat 1]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [mat2_mul_eq, mat2_mul_eq, mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat, mk2, r₄Mat]) (by decide)
    · exact hconj 4 (by decide) (by omega) [false, true, true, false] (by decide) _ r₅Mat hm_M40
        (by rw [mat2_pow_eq BMat 0, mat2_pow_eq BiMat 5, mat2_pow_eq BiMat 0]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [mat2_mul_eq, mat2_mul_eq, mat2_mul_eq]; apply mat2_eq <;> norm_num [BMat, BiMat, mk2, r₅Mat]) (by decide)
  · simp_rw [cm_eq_cmC]; norm_num [cmC, r₂Mat, r₃Mat, r₄Mat, r₅Mat]
  · simp_rw [cm_eq_cmC, sq, mat2_mul_apply]; norm_num [cmC, r₂Mat, r₃Mat, r₄Mat, r₅Mat]
