import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H1.R1.H3
-- Graph-theoretic realization of an H_{m+1}(b)-chain acting on S₁ and R8-glued with S₂.
-- Reuses the weighted Kirchhoff matrix-tree theorem and baseBlock/glueG from R10.H1,
-- replacing the (g₁, g₂) steps with the 2-terminal composition compH via E_all block splitting
-- and a 1-pivot overlap determinant lemma.


-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R10.H1
-- Graph-theoretic realization of E_w(S₁) ∘ S₂ via weighted Kirchhoff matrix-tree theorem,
-- 2-forest deletion-contraction identity, inductive extension by g_S = [[1,0],[1,1]] and
-- g₁ = [[2,1],[1,1]] (with g₂ = g₁ ∘ g_S = [[3,1],[2,1]]), and block-triangular gluing.

namespace OMA.R11H1R1H3Proof

open SimpleGraph Finset Matrix OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section Kirchhoff

private def fullLap (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of (fun i j =>
    if i = j then ∑ k : Fin (n + 1), if k = i then 0 else w s(i, k)
    else - w s(i, j))

private def redLap (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  (fullLap n w).submatrix Fin.castSucc Fin.castSucc

private lemma fullLap_symm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i j : Fin (n + 1)) :
    fullLap n w i j = fullLap n w j i := by
  simp only [fullLap, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), Sym2.eq_swap]

private lemma fullLap_sum_row (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), fullLap n w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : fullLap n w i i = ∑ k ∈ Finset.univ.erase i, w s(i, k) := by
    simp only [fullLap, Matrix.of_apply, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_neg (Finset.mem_erase.mp hk).1]
  have hoff : ∑ j ∈ Finset.univ.erase i, fullLap n w i j =
      - ∑ j ∈ Finset.univ.erase i, w s(i, j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [fullLap, Matrix.of_apply, if_neg hne]
  rw [hdiag, hoff, add_neg_cancel]

private lemma fullLap_sum_col (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), fullLap n w i j = 0 := by
  have h : ∑ i : Fin (n + 1), fullLap n w i j = ∑ i : Fin (n + 1), fullLap n w j i :=
    Finset.sum_congr rfl fun i _ => fullLap_symm n w i j
  rw [h, fullLap_sum_row]

private lemma fullLap_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    fullLap n (fun e => w (Sym2.map σ e)) i j = fullLap n w (σ i) (σ j) := by
  simp only [fullLap, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    by_cases hki : k = i
    · subst hki; simp
    · rw [if_neg hki, if_neg (σ.injective.ne hki)]
      simp [Sym2.map_mk]
  · rw [if_neg hij, if_neg (σ.injective.ne hij)]
    simp [Sym2.map_mk]

private lemma det_redLap_perm_fix_last (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) (hfix : σ (Fin.last n) = Fin.last n) :
    (redLap n (fun e => w (Sym2.map σ e))).det = (redLap n w).det := by
  have hcast : ∀ i : Fin n, (σ i.castSucc).val < n := by
    intro i
    have hne : σ i.castSucc ≠ Fin.last n := by
      rw [← hfix]
      exact σ.injective.ne (Fin.castSucc_ne_last i)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt)
      (fun h => hne (Fin.ext h))
  have hcast_inv : ∀ i : Fin n, (σ.symm i.castSucc).val < n := by
    intro i
    have hfix_inv : σ.symm (Fin.last n) = Fin.last n := by
      simpa using congrArg σ.symm hfix.symm
    have hne : σ.symm i.castSucc ≠ Fin.last n := by
      rw [← hfix_inv]
      exact σ.symm.injective.ne (Fin.castSucc_ne_last i)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm i.castSucc).isLt)
      (fun h => hne (Fin.ext h))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(σ i.castSucc).val, hcast i⟩
      invFun := fun i => ⟨(σ.symm i.castSucc).val, hcast_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(σ i.castSucc).val, hcast i⟩ : Fin n).castSucc = σ i.castSucc := Fin.ext rfl
        simp only [h1, Equiv.symm_apply_apply]
        rfl
      right_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(σ.symm i.castSucc).val, hcast_inv i⟩ : Fin n).castSucc = σ.symm i.castSucc :=
          Fin.ext rfl
        simp only [h1, Equiv.apply_symm_apply]
        rfl }
  have hmat : redLap n (fun e => w (Sym2.map σ e)) = (redLap n w).submatrix τ τ := by
    ext i j
    simp only [redLap, Matrix.submatrix_apply, fullLap_perm]
    have hi : (τ i).castSucc = σ i.castSucc := Fin.ext rfl
    have hj : (τ j).castSucc = σ j.castSucc := Fin.ext rfl
    rw [hi, hj]
  rw [hmat, Matrix.det_submatrix_equiv_self]

private lemma det_redLap_swap_last (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i₀ : Fin n) :
    (redLap n (fun e => w (Sym2.map (Equiv.swap i₀.castSucc (Fin.last n)) e))).det =
      (redLap n w).det := by
  let E : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of (fun i j => if i = i₀ then (-1 : ℚ) else if i = j then 1 else 0)
  have hEE : E * E = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, E, Matrix.of_apply]
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
      have hrest : ∑ x ∈ Finset.univ.erase i, -1 * (if x = i then (-1 : ℚ) else if x = k then 1 else 0) =
          if k = i then 0 else -1 := by
        by_cases hk : k = i
        · rcases hk with rfl
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxne : x ≠ k := (Finset.mem_erase.mp hx).1
          rw [if_neg hxne, if_neg hxne, mul_zero]
        · have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ _ hkmem]
          have hzero : ∑ x ∈ (Finset.univ.erase i).erase k,
              -1 * (if x = i then (-1 : ℚ) else if x = k then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_erase.mp hx1.2
            rw [if_neg hx2.1, if_neg hx1.1, mul_zero]
          rw [hzero, add_zero, if_neg hk, if_pos rfl, mul_one, if_neg hk]
      rw [hrest]
      by_cases hk : k = i
      · subst hk; simp
      · rw [if_neg hk, if_neg (Ne.symm hk)]; ring
    · simp only [if_neg hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul, if_neg hi]
      have hzero : ∑ x ∈ Finset.univ.erase i,
          (if i = x then (1 : ℚ) else 0) * (if x = i₀ then -1 else if x = k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
      rw [hzero, add_zero]
  have hdetE2 : E.det * E.det = 1 := by
    rw [← Matrix.det_mul, hEE, Matrix.det_one]
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
  have hcol_sum : ∀ v : Fin (n + 1),
      ∑ r : Fin n, fullLap n w r.castSucc v = - fullLap n w (Fin.last n) v := by
    intro v
    have h := fullLap_sum_col n w v
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have hrow_sum : ∀ u : Fin (n + 1),
      ∑ c : Fin n, fullLap n w u c.castSucc = - fullLap n w u (Fin.last n) := by
    intro u
    have h := fullLap_sum_row n w u
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have hEM : E * redLap n w =
      Matrix.of (fun i j => fullLap n w (σ i.castSucc) j.castSucc) := by
    ext i j
    simp only [Matrix.mul_apply, redLap, Matrix.submatrix_apply, E, Matrix.of_apply]
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceIte, neg_one_mul, Finset.sum_neg_distrib, hcol_sum, neg_neg]
      have hσ : σ i.castSucc = Fin.last n := Equiv.swap_apply_left _ _
      rw [hσ]
    · simp only [if_neg hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      have hzero : ∑ x ∈ Finset.univ.erase i, (if i = x then (1 : ℚ) else 0) * fullLap n w x.castSucc j.castSucc = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
      rw [hzero, add_zero]
      have hσ : σ i.castSucc = i.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hi (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last i)
      rw [hσ]
  have hEME : E * redLap n w * E.transpose = redLap n (fun e => w (Sym2.map σ e)) := by
    rw [hEM]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, redLap, Matrix.submatrix_apply,
      fullLap_perm, E, Matrix.of_apply]
    by_cases hj : j = i₀
    · rcases hj with rfl
      simp only [↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib, hrow_sum, neg_neg]
      have hσ : σ j.castSucc = Fin.last n := Equiv.swap_apply_left _ _
      rw [hσ]
    · simp only [if_neg hj]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_one]
      have hzero : ∑ x ∈ Finset.univ.erase j,
          fullLap n w (σ i.castSucc) x.castSucc * (if j = x then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, mul_zero]
      rw [hzero, add_zero]
      have hσ : σ j.castSucc = j.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hj (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last j)
      rw [hσ]
  calc (redLap n (fun e => w (Sym2.map σ e))).det
      = (E * redLap n w * E.transpose).det := by rw [hEME]
    _ = E.det * (redLap n w).det * E.det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    _ = (E.det * E.det) * (redLap n w).det := by ring
    _ = (redLap n w).det := by rw [hdetE2, one_mul]

private lemma det_redLap_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (redLap n (fun e => w (Sym2.map σ e))).det = (redLap n w).det := by
  by_cases hfix : σ (Fin.last n) = Fin.last n
  · exact det_redLap_perm_fix_last n w σ hfix
  · have hlt : (σ (Fin.last n)).val < n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.last n)).isLt) (fun h => hfix (Fin.ext h))
    let i₀ : Fin n := ⟨(σ (Fin.last n)).val, hlt⟩
    have hi0 : i₀.castSucc = σ (Fin.last n) := Fin.ext rfl
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
    let σ' : Equiv.Perm (Fin (n + 1)) := sw * σ
    have hfix' : σ' (Fin.last n) = Fin.last n := by
      simp only [σ', Equiv.Perm.mul_apply, ← hi0, sw, Equiv.swap_apply_left]
    have hcomp : ∀ e : Sym2 (Fin (n + 1)), Sym2.map σ e = Sym2.map sw (Sym2.map σ' e) := by
      intro e
      rw [Sym2.map_map]
      have hsw2 : (sw : Fin (n + 1) → Fin (n + 1)) ∘ σ' = σ := by
        ext x
        simp [σ', sw, Equiv.Perm.mul_apply]
      rw [hsw2]
    have h1 : (redLap n (fun e => w (Sym2.map σ e))).det =
        (redLap n (fun e => (fun e' => w (Sym2.map sw e')) (Sym2.map σ' e))).det := by
      congr 1; ext i j; simp [redLap, fullLap, hcomp]
    rw [h1, det_redLap_perm_fix_last n (fun e' => w (Sym2.map sw e')) σ' hfix', det_redLap_swap_last n w i₀]

private def mergeLast (n : ℕ) (x : Fin (n + 2)) : Fin (n + 1) :=
  if hx : x.val < n + 1 then ⟨x.val, hx⟩ else Fin.last n

private lemma mergeLast_castSucc (n : ℕ) (i : Fin (n + 1)) :
    mergeLast n i.castSucc = i := by
  dsimp [mergeLast]
  rw [if_pos i.isLt]

private lemma mergeLast_last (n : ℕ) :
    mergeLast n (Fin.last (n + 1)) = Fin.last n := by
  dsimp [mergeLast]
  rw [dif_neg (Nat.lt_irrefl (n + 1))]

private lemma mergeLast_eq_last_iff (n : ℕ) (x : Fin (n + 2)) :
    mergeLast n x = Fin.last n ↔ x = (Fin.last n).castSucc ∨ x = Fin.last (n + 1) := by
  dsimp [mergeLast]
  split_ifs with hx
  · constructor
    · intro h
      left
      exact Fin.ext (show x.val = n by simpa using congrArg Fin.val h)
    · rintro (rfl | rfl)
      · rfl
      · exact absurd hx (Nat.lt_irrefl _)
  · constructor
    · intro _
      right
      exact Fin.ext (by simp; omega)
    · intro _; rfl

private noncomputable def contractLast (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    Sym2 (Fin (n + 1)) → ℚ := fun e' =>
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = e'),
    w e

private lemma contractLast_castSucc_castSucc (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ)
    (i j : Fin n) (hij : i ≠ j) :
    contractLast n w s(i.castSucc, j.castSucc) = w s(i.castSucc.castSucc, j.castSucc.castSucc) := by
  classical
  dsimp [contractLast]
  have hfilt : Finset.univ.filter
      (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = s(i.castSucc, j.castSucc)) =
      {s(i.castSucc.castSucc, j.castSucc.castSucc)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hlt_eq : ∀ (x : Fin (n + 2)) (y : Fin n), mergeLast n x = y.castSucc → x = y.castSucc.castSucc := by
          intro x y hxy
          have hx : x.val < n + 1 := by
            by_contra hnx
            have hml : mergeLast n x = Fin.last n := by dsimp [mergeLast]; rw [dif_neg hnx]
            exact Fin.castSucc_ne_last y (hxy.symm.trans hml)
          have hval : x.val = y.val := by
            have := congrArg Fin.val hxy
            dsimp [mergeLast] at this
            rw [dif_pos hx] at this
            exact this
          exact Fin.ext hval
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hlt_eq a i ha, hlt_eq b j hb]
        · rw [hlt_eq a j ha, hlt_eq b i hb, Sym2.eq_swap]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp only [Sym2.isDiag_iff_proj_eq]
        exact fun h => hij (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
      · simp [Sym2.map_mk, mergeLast_castSucc]
  rw [hfilt, Finset.sum_singleton]

private lemma contractLast_castSucc_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) (i : Fin n) :
    contractLast n w s(i.castSucc, Fin.last n) =
      w s(i.castSucc.castSucc, (Fin.last n).castSucc) + w s(i.castSucc.castSucc, Fin.last (n + 1)) := by
  classical
  dsimp [contractLast]
  let e1 : Sym2 (Fin (n + 2)) := s(i.castSucc.castSucc, (Fin.last n).castSucc)
  let e2 : Sym2 (Fin (n + 2)) := s(i.castSucc.castSucc, Fin.last (n + 1))
  have hne : e1 ≠ e2 := by
    intro h
    dsimp [e1, e2] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_ne_last _ h2
    · have := congrArg Fin.val h1; simp at this; omega
  have hfilt : Finset.univ.filter
      (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = s(i.castSucc, Fin.last n)) =
      {e1, e2} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hlt_eq : ∀ (x : Fin (n + 2)), mergeLast n x = i.castSucc → x = i.castSucc.castSucc := by
          intro x hx
          have hxlt : x.val < n + 1 := by
            by_contra hnx
            have hml : mergeLast n x = Fin.last n := by dsimp [mergeLast]; rw [dif_neg hnx]
            exact Fin.castSucc_ne_last i (hx.symm.trans hml)
          have hval : x.val = i.val := by
            have := congrArg Fin.val hx; dsimp [mergeLast] at this; rw [dif_pos hxlt] at this; exact this
          exact Fin.ext hval
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hlt_eq a ha]
          rcases (mergeLast_eq_last_iff n b).mp hb with rfl | rfl
          · left; rfl
          · right; rfl
        · rw [hlt_eq b hb]
          rcases (mergeLast_eq_last_iff n a).mp ha with rfl | rfl
          · left; exact Sym2.eq_swap
          · right; exact Sym2.eq_swap
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · simp only [e1, Sym2.isDiag_iff_proj_eq]
          intro h; exact Fin.castSucc_ne_last i (Fin.castSucc_inj.mp h)
        · simp [e1, Sym2.map_mk, mergeLast_castSucc]
      · refine ⟨?_, ?_⟩
        · simp only [e2, Sym2.isDiag_iff_proj_eq]
          intro h; exact Fin.castSucc_ne_last i.castSucc h
        · simp [e2, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]
  rw [hfilt, Finset.sum_pair hne]

private lemma det_redLap_delete_contract_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
    let w₀ := Function.update w e₀ 0
    (redLap (n + 1) w).det = (redLap (n + 1) w₀).det + w e₀ * (redLap n (contractLast n w₀)).det := by
  classical
  intro e₀ w₀
  have hrow : redLap (n + 1) w =
      Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n)
        (redLap (n + 1) w₀ (Fin.last n) + Pi.single (Fin.last n) (w e₀)) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
      by_cases hj : j = Fin.last n
      · subst hj
        simp only [↓reduceIte, Pi.single_eq_same]
        conv_lhs => rw [Fin.sum_univ_castSucc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hne_last : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_ne_last _).symm
        rw [if_neg hne_last, if_neg hne_last]
        have hw0_e0 : w₀ s((Fin.last n).castSucc, Fin.last (n + 1)) = 0 := by
          dsimp [w₀, e₀]; rw [Function.update_self]
        rw [hw0_e0, add_zero]
        have hsum_eq :
            ∑ k : Fin (n + 1), (if k.castSucc = (Fin.last n).castSucc then (0 : ℚ) else w s((Fin.last n).castSucc, k.castSucc)) =
            ∑ k : Fin (n + 1), (if k.castSucc = (Fin.last n).castSucc then (0 : ℚ) else w₀ s((Fin.last n).castSucc, k.castSucc)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.castSucc = (Fin.last n).castSucc
          · rw [if_pos hk, if_pos hk]
          · rw [if_neg hk, if_neg hk]
            have hne_e0 : s((Fin.last n).castSucc, k.castSucc) ≠ e₀ := by
              intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.castSucc_ne_last k h2
              · exact Fin.castSucc_ne_last (Fin.last n) h1
            dsimp [w₀]; rw [Function.update_of_ne hne_e0]
        rw [hsum_eq]
      · have hj' : (Fin.last n).castSucc ≠ j.castSucc := fun h => hj (Fin.castSucc_inj.mp h).symm
        simp only [if_neg hj', Pi.single_eq_of_ne hj, add_zero]
        have hne_e0 : s((Fin.last n).castSucc, j.castSucc) ≠ e₀ := by
          intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.castSucc_ne_last j h2
          · exact Fin.castSucc_ne_last (Fin.last n) h1
        dsimp [w₀]; rw [Function.update_of_ne hne_e0]
    · simp only [Matrix.updateRow_ne hi, redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i.castSucc
        · rw [if_pos hk, if_pos hk]
        · rw [if_neg hk, if_neg hk]
          have hne_e0 : s(i.castSucc, k) ≠ e₀ := by
            intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hi (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last i h1
          dsimp [w₀]; rw [Function.update_of_ne hne_e0]
      · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp only [if_neg hij']
        have hne_e0 : s(i.castSucc, j.castSucc) ≠ e₀ := by
          intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hi (Fin.castSucc_inj.mp h1)
          · exact Fin.castSucc_ne_last i h1
        dsimp [w₀]; rw [Function.update_of_ne hne_e0]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
  have hzero : ∑ j ∈ Finset.univ.erase (Fin.last n),
      (-1 : ℚ) ^ ((Fin.last n : Fin (n + 1)) + j : ℕ) *
        Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀)) (Fin.last n) j *
        ((Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀))).submatrix
          (Fin.last n).succAbove j.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjne : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjne]
  rw [hzero, add_zero]
  have hsign : (-1 : ℚ) ^ ((Fin.last n : Fin (n + 1)) + (Fin.last n : Fin (n + 1)) : ℕ) = 1 := by
    have heven : Even ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) := ⟨n, by simp⟩
    exact heven.neg_one_pow
  rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same]
  congr 1
  have hsub : (Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀))).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove = redLap n (contractLast n w₀) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    simp only [redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hne1 : (Fin.last n).castSucc ≠ i.castSucc.castSucc :=
        fun h => Fin.castSucc_ne_last i (Fin.castSucc_inj.mp h).symm
      have hne2 : Fin.last (n + 1) ≠ i.castSucc.castSucc :=
        fun h => Fin.castSucc_ne_last i.castSucc h.symm
      have hne3 : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      rw [if_neg hne1, if_neg hne2, if_neg hne3, contractLast_castSucc_last]
      rw [add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp
      · have h1 : k.castSucc.castSucc ≠ i.castSucc.castSucc := fun h => hki (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have h2 : k.castSucc ≠ i.castSucc := fun h => hki (Fin.castSucc_inj.mp h)
        rw [if_neg h1, if_neg h2, contractLast_castSucc_castSucc n w₀ i k (Ne.symm hki)]
    · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
      have hij'' : i.castSucc.castSucc ≠ j.castSucc.castSucc := fun h => hij' (Fin.castSucc_inj.mp h)
      rw [if_neg hij'', if_neg hij', contractLast_castSucc_castSucc n w₀ i j hij]
  rw [hsub]

private noncomputable def treeFinsets (m : ℕ) : Finset (Finset (Sym2 (Fin m))) :=
  letI := Classical.decPred (fun T : Finset (Sym2 (Fin m)) =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag)
  Finset.univ.filter (fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag)

private noncomputable def treeSum (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) : ℚ :=
  ∑ T ∈ treeFinsets (n + 1), ∏ e ∈ T, w e

private lemma isTree_fromEdgeSet_image_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Sym2 (Fin m))) :
    (SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsTree ↔
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree := by
  have hiso : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m))) ≃g
      SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) :=
    { toEquiv := σ
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨⟨e, he, heq⟩, hne⟩
          have he' : e = s(a, b) := Sym2.map.injective σ.injective (by simpa [Sym2.map_mk] using heq)
          subst he'
          exact ⟨he, fun h => hne (congrArg σ h)⟩
        · rintro ⟨hab, hne⟩
          exact ⟨⟨s(a, b), hab, rfl⟩, σ.injective.ne hne⟩ }
  constructor
  · intro h
    haveI : Nonempty (Fin m) := h.connected.nonempty
    refine ⟨⟨fun a b => ?_⟩, fun a c hc => h.isAcyclic (c.map hiso.toHom) (hc.map hiso.injective)⟩
    obtain ⟨wk⟩ := h.connected (hiso a) (hiso b)
    simpa using (wk.map hiso.symm.toHom).reachable
  · intro h
    haveI : Nonempty (Fin m) := h.connected.nonempty
    refine ⟨⟨fun a b => ?_⟩, fun a c hc => h.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
    obtain ⟨wk⟩ := h.connected (hiso.symm a) (hiso.symm b)
    simpa using (wk.map hiso.toHom).reachable

private lemma treeSum_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    treeSum n (fun e => w (Sym2.map σ e)) = treeSum n w := by
  classical
  dsimp [treeSum]
  refine Finset.sum_nbij (fun T => T.image (Sym2.map σ)) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    refine ⟨(isTree_fromEdgeSet_image_perm σ T).mpr hT.1, ?_⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hT.2 s(a, b) he'
      simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.injective.ne hab
  · intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext e
    constructor
    · intro h
      have hmem : Sym2.map σ e ∈ T₂.image (Sym2.map σ) := heq ▸ Finset.mem_image_of_mem _ h
      obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hmem
      exact (Sym2.map.injective σ.injective he'eq) ▸ he'
    · intro h
      have hmem : Sym2.map σ e ∈ T₁.image (Sym2.map σ) := heq.symm ▸ Finset.mem_image_of_mem _ h
      obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hmem
      exact (Sym2.map.injective σ.injective he'eq) ▸ he'
  · intro T' hT'
    refine ⟨T'.image (Sym2.map σ.symm), ?_, ?_⟩
    · simp only [Finset.mem_coe, treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
      refine ⟨(isTree_fromEdgeSet_image_perm σ.symm T').mpr hT'.1, ?_⟩
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hT'.2 s(a, b) he'
        simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.symm.injective.ne hab
    · ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        simpa [Sym2.map_map] using he'
      · intro he
        refine ⟨Sym2.map σ.symm e, ⟨e, he, rfl⟩, ?_⟩
        simp [Sym2.map_map]
  · intro T _
    rw [Finset.prod_image]
    intro e₁ _ e₂ _ h
    exact Sym2.map.injective σ.injective h

private lemma walk_map_reachable_k {V W : Type*} {G : SimpleGraph V} {M : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ M.Adj (f a) (f b))
    {x y : V} (wk : G.Walk x y) : M.Reachable (f x) (f y) := by
  induction wk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma fiber_reachable_last (n : ℕ) (F : Finset (Sym2 (Fin (n + 2)))) {a b : Fin (n + 2)}
    (h : mergeLast n a = mergeLast n b) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Reachable a b := by
  by_cases hlast : mergeLast n a = Fin.last n
  · have ha := (mergeLast_eq_last_iff n a).mp hlast
    have hb := (mergeLast_eq_last_iff n b).mp (h.symm.trans hlast)
    have hadj : (SimpleGraph.fromEdgeSet
        ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Adj
        (Fin.last n).castSucc (Fin.last (n + 1)) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Fin.castSucc_ne_last _⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · have ha : a.val < n + 1 := by
      by_contra hna; exact hlast (by dsimp [mergeLast]; rw [dif_neg hna])
    have hb : b.val < n + 1 := by
      by_contra hnb; exact hlast (h.trans (by dsimp [mergeLast]; rw [dif_neg hnb]))
    have heq : a = b := by
      apply Fin.ext
      have := congrArg Fin.val h; dsimp [mergeLast] at this; rw [dif_pos ha, dif_pos hb] at this; exact this
    subst heq
    exact SimpleGraph.Reachable.refl _

private lemma mergeLast_connected_iff (n : ℕ) (F : Finset (Sym2 (Fin (n + 2))))
    (hF_nd : ∀ e ∈ F, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).Connected ↔
    (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).Connected := by
  constructor
  · intro hconn
    haveI : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨wk⟩ := hconn x.castSucc y.castSucc
    have hr := walk_map_reachable_k
      (M := SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset _) : Set _))
      (mergeLast n) (fun a b hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        have hmem := Finset.mem_coe.mp hab.1
        rcases Finset.mem_insert.mp hmem with heq | hFmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by rw [mergeLast_castSucc, mergeLast_last])
          · exact Or.inl (by rw [mergeLast_last, mergeLast_castSucc])
        · by_cases hsame : mergeLast n a = mergeLast n b
          · exact Or.inl hsame
          · right
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hFmem), hsame⟩) wk
    simpa [mergeLast_castSucc] using hr
  · intro hconn
    haveI : Nonempty (Fin (n + 2)) := ⟨Fin.last (n + 1)⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨wk⟩ := hconn (mergeLast n a) (mergeLast n b)
    have hlift : ∀ {x y : Fin (n + 1)},
        (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset _) : Set _)).Walk x y →
        ∀ a' b' : Fin (n + 2), mergeLast n a' = x → mergeLast n b' = y →
          (SimpleGraph.fromEdgeSet
            ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Reachable a' b' := by
      intro x y wk'
      induction wk' with
      | nil =>
        intro a' b' ha' hb'
        exact fiber_reachable_last n F (ha'.trans hb'.symm)
      | @cons x y z hxy _ ih =>
        intro a' b' ha' hb'
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        obtain ⟨e, heF, he_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxy.1)
        induction e using Sym2.ind with
        | _ c d =>
          have hcd_ne : c ≠ d := by simpa [Sym2.isDiag_iff_proj_eq] using hF_nd s(c, d) heF
          have hcd_adj : (SimpleGraph.fromEdgeSet
              ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Adj c d := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem heF), hcd_ne⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact (fiber_reachable_last n F (ha'.trans hc.symm)).trans
              (hcd_adj.reachable.trans (ih d b' hd hb'))
          · exact (fiber_reachable_last n F (ha'.trans hd.symm)).trans
              (hcd_adj.symm.reachable.trans (ih c b' hc hb'))
    exact hlift wk a b rfl rfl

private lemma mergeLast_isTree_iff (n : ℕ) (F : Finset (Sym2 (Fin (n + 2))))
    (hF_nd : ∀ e ∈ F, ¬ e.IsDiag)
    (hnot_e0 : s((Fin.last n).castSucc, Fin.last (n + 1)) ∉ F) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).IsTree ↔
    (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).IsTree ∧
      (∀ e ∈ F, ¬ (Sym2.map (mergeLast n) e).IsDiag) ∧
      (F.image (Sym2.map (mergeLast n))).card = F.card := by
  classical
  haveI : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
  haveI : Nonempty (Fin (n + 2)) := ⟨Fin.last (n + 1)⟩
  let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
  have hno_diag_img : ∀ e ∈ F, ¬ (Sym2.map (mergeLast n) e).IsDiag := by
    intro e he hdiag
    induction e using Sym2.ind with
    | _ a b =>
      have hab_ne : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hF_nd s(a, b) he
      have hab_ml : mergeLast n a = mergeLast n b := by simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using hdiag
      by_cases hlast : mergeLast n a = Fin.last n
      · have ha := (mergeLast_eq_last_iff n a).mp hlast
        have hb := (mergeLast_eq_last_iff n b).mp (hab_ml.symm.trans hlast)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab_ne rfl
        · exact hnot_e0 he
        · exact hnot_e0 (Sym2.eq_swap ▸ he)
        · exact hab_ne rfl
      · have ha : a.val < n + 1 := by by_contra hna; exact hlast (by dsimp [mergeLast]; rw [dif_neg hna])
        have hb : b.val < n + 1 := by by_contra hnb; exact hlast (hab_ml.trans (by dsimp [mergeLast]; rw [dif_neg hnb]))
        apply hab_ne; apply Fin.ext
        have := congrArg Fin.val hab_ml; dsimp [mergeLast] at this; rw [dif_pos ha, dif_pos hb] at this; exact this
  have hedge1 : (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).edgeSet = (insert e₀ F : Finset (Sym2 (Fin (n + 2)))) := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rcases Finset.mem_insert.mp h with rfl | hFmem
    · simp [e₀, Fin.castSucc_ne_last]
    · exact hF_nd e hFmem
  have hedge2 : (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).edgeSet =
      (F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
    exact hno_diag_img e' he'
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card]
  have hc1 : Nat.card (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).edgeSet = F.card + 1 := by
    rw [hedge1, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot_e0]
  have hc2 : Nat.card (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).edgeSet =
      (F.image (Sym2.map (mergeLast n))).card := by
    rw [hedge2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hc1, hc2, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [mergeLast_connected_iff n F hF_nd]
  constructor
  · rintro ⟨hconn, hcard⟩
    have hFcard : F.card = n := by omega
    have himg_le : (F.image (Sym2.map (mergeLast n))).card ≤ F.card := Finset.card_image_le
    -- Connected graph on Fin (n+1) has at least n edges!
    have himg_ge : n ≤ (F.image (Sym2.map (mergeLast n))).card := by
      have hgt := hconn.exists_isTree_le
      obtain ⟨T₀, hT0_le, hT0_tree⟩ := hgt
      have hT0_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT0_tree).2
      rw [Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin] at hT0_card
      have hsub : T₀.edgeSet ⊆ (F.image (Sym2.map (mergeLast n)) : Set _) := by
        rw [← hedge2]
        exact SimpleGraph.edgeSet_mono hT0_le
      have hle : Nat.card T₀.edgeSet ≤ (F.image (Sym2.map (mergeLast n))).card := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    refine ⟨⟨hconn, by omega⟩, hno_diag_img, by omega⟩
  · rintro ⟨⟨hconn, hcard⟩, _, hceq⟩
    exact ⟨hconn, by omega⟩

private lemma treeSum_delete_contract_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
    let w₀ := Function.update w e₀ 0
    treeSum (n + 1) w = treeSum (n + 1) w₀ + w e₀ * treeSum n (contractLast n w₀) := by
  classical
  intro e₀ w₀
  dsimp [treeSum]
  -- Split treeFinsets (n+2) into e₀ ∉ T and e₀ ∈ T
  let S_out := (treeFinsets (n + 2)).filter (fun T => e₀ ∉ T)
  let S_in := (treeFinsets (n + 2)).filter (fun T => e₀ ∈ T)
  have hsplit : ∑ T ∈ treeFinsets (n + 2), ∏ e ∈ T, w e =
      (∑ T ∈ S_out, ∏ e ∈ T, w e) + (∑ T ∈ S_in, ∏ e ∈ T, w e) := by
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 2)) (fun T => e₀ ∉ T)]
    congr 2
    ext T; simp [S_in]
  rw [hsplit]
  have hout : ∑ T ∈ S_out, ∏ e ∈ T, w e = ∑ T ∈ treeFinsets (n + 2), ∏ e ∈ T, w₀ e := by
    have hzero : ∑ T ∈ S_in, ∏ e ∈ T, w₀ e = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have he0 : e₀ ∈ T := (Finset.mem_filter.mp hT).2
      exact Finset.prod_eq_zero he0 (by dsimp [w₀]; rw [Function.update_self])
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 2)) (fun T => e₀ ∉ T)]
    have h2 : (treeFinsets (n + 2)).filter (fun T => ¬ e₀ ∉ T) = S_in := by ext T; simp [S_in]
    rw [h2, hzero, add_zero]
    refine Finset.sum_congr rfl fun T hT => Finset.prod_congr rfl fun e he => ?_
    have hne : e ≠ e₀ := fun h => (Finset.mem_filter.mp hT).2 (h ▸ he)
    dsimp [w₀]; rw [Function.update_of_ne hne]
  rw [hout]
  congr 1
  -- Group S_in by T' = (T.erase e₀).image (Sym2.map (mergeLast n)) ∈ treeFinsets (n + 1)
  have hmap_mem : ∀ T ∈ S_in, (T.erase e₀).image (Sym2.map (mergeLast n)) ∈ treeFinsets (n + 1) := by
    intro T hT
    obtain ⟨hTtree, he0T⟩ := Finset.mem_filter.mp hT
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hTtree ⊢
    have hF_nd : ∀ e ∈ T.erase e₀, ¬ e.IsDiag := fun e he => hTtree.2 e (Finset.mem_of_mem_erase he)
    have hT_eq : insert e₀ (T.erase e₀) = T := Finset.insert_erase he0T
    have htr := (mergeLast_isTree_iff n (T.erase e₀) hF_nd (Finset.notMem_erase e₀ T)).mp (hT_eq.symm ▸ hTtree.1)
    refine ⟨htr.1, fun e' he' => ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    exact htr.2.1 e he
  rw [← Finset.sum_fiberwise_of_maps_to hmap_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' => ?_
  -- Fiber over T' ∈ treeFinsets (n+1) is in bijection with Pi (e' : T') (preimg e')
  let preimg : Sym2 (Fin (n + 1)) → Finset (Sym2 (Fin (n + 2))) := fun e' =>
    Finset.univ.filter (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = e')
  have hprod_expand : ∏ e' ∈ T', contractLast n w₀ e' =
      ∑ g ∈ Fintype.piFinset (fun e' : T' => preimg e'.1), ∏ e' : T', w₀ (g e') := by
    have h1 : ∏ e' ∈ T', contractLast n w₀ e' = ∏ e' : T', ∑ e : preimg e'.1, w₀ e.1 := by
      rw [← Finset.prod_coe_sort T']
      refine Finset.prod_congr rfl fun e' _ => ?_
      dsimp [contractLast, preimg]
      exact (Finset.sum_coe_sort (preimg e'.1) w₀).symm
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_nbij (fun f => fun e' : T' => (f e').1) ?_ ?_ ?_ ?_
    · intro f _
      exact Fintype.mem_piFinset.mpr fun e' => (f e').2
    · intro f₁ _ f₂ _ h
      funext e'
      exact Subtype.ext (congrFun h e')
    · intro g hg
      have hg' := Fintype.mem_piFinset.mp hg
      exact ⟨fun e' => ⟨g e', hg' e'⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hprod_expand, Finset.mul_sum]
  have hT'_prop : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin (n + 1))))).IsTree ∧ ∀ e' ∈ T', ¬ e'.IsDiag := by
    simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using hT'
  have hT'_nd : ∀ e' ∈ T', ¬ e'.IsDiag := hT'_prop.2
  have hT'_tree : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin (n + 1))))).IsTree := hT'_prop.1
  -- Bijection between PiFinset and fiber of S_in over T'
  symm
  refine Finset.sum_nbij
    (fun g : (e' : T') → Sym2 (Fin (n + 2)) =>
      insert e₀ (Finset.univ.image (fun e' : T' => g e'))) ?_ ?_ ?_ ?_
  · intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    let F : Finset (Sym2 (Fin (n + 2))) := Finset.univ.image (fun e' : T' => g e')
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hx := (Finset.mem_filter.mp (hg' x)).2.2
      have hy := (Finset.mem_filter.mp (hg' y)).2.2
      exact Subtype.ext (hx.symm.trans (by rw [hxy]; exact hy))
    have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp (hg' x)).2.1
    have hF_not_e0 : e₀ ∉ F := by
      intro hc
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg' x)).2.2
      have he0_diag : (Sym2.map (mergeLast n) e₀).IsDiag := by
        simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ he0_diag)
    have hF_img : F.image (Sym2.map (mergeLast n)) = T' := by
      ext e'
      simp only [F, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        rw [(Finset.mem_filter.mp (hg' x)).2.2]
        exact x.2
      · intro he'
        exact ⟨g ⟨e', he'⟩, ⟨⟨e', he'⟩, rfl⟩, (Finset.mem_filter.mp (hg' ⟨e', he'⟩)).2.2⟩
    have hF_card : F.card = T'.card := by
      dsimp [F]
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
    have htree_ins : (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).IsTree := by
      rw [mergeLast_isTree_iff n F hF_nd hF_not_e0, hF_img, hF_card]
      refine ⟨hT'_tree, fun e he => ?_, rfl⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      rw [(Finset.mem_filter.mp (hg' x)).2.2]
      exact hT'_nd x.1 x.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self e₀ F⟩, ?_⟩
    · simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨htree_ins, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | hmem
      · simp [e₀, Fin.castSucc_ne_last]
      · exact hF_nd e hmem
    · rw [Finset.erase_insert hF_not_e0, hF_img]
  · intro g₁ hg₁ g₂ hg₂ heq
    have hg1' := Fintype.mem_piFinset.mp hg₁
    have hg2' := Fintype.mem_piFinset.mp hg₂
    have hnot1 : e₀ ∉ Finset.univ.image (fun e' : T' => g₁ e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg1' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    have hnot2 : e₀ ∉ Finset.univ.image (fun e' : T' => g₂ e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg2' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    have himg_eq : Finset.univ.image (fun e' : T' => g₁ e') = Finset.univ.image (fun e' : T' => g₂ e') := by
      have := congrArg (fun S => S.erase e₀) heq
      rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
    funext x
    have hmem : g₁ x ∈ Finset.univ.image (fun e' : T' => g₂ e') :=
      himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
    have hxy : x = y := by
      have hx_ml := (Finset.mem_filter.mp (hg1' x)).2.2
      have hy_ml := (Finset.mem_filter.mp (hg2' y)).2.2
      exact Subtype.ext (hx_ml.symm.trans (by rw [← hy]; exact hy_ml))
    subst hxy
    exact hy.symm
  · intro T hT
    obtain ⟨hTin, hTimg⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTtree, he0T⟩ := Finset.mem_filter.mp hTin
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hTtree
    let F := T.erase e₀
    have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := fun e he => hTtree.2 e (Finset.mem_of_mem_erase he)
    have hT_eq : insert e₀ F = T := Finset.insert_erase he0T
    have htr := (mergeLast_isTree_iff n F hF_nd (Finset.notMem_erase e₀ T)).mp (hT_eq.symm ▸ hTtree.1)
    have hF_inj : Set.InjOn (Sym2.map (mergeLast n)) (F : Set _) :=
      Finset.injOn_of_card_image_eq htr.2.2
    have hex : ∀ x : T', ∃ e ∈ F, Sym2.map (mergeLast n) e = x.1 := fun x =>
      Finset.mem_image.mp (hTimg.symm ▸ x.2)
    choose g hgF hgml using hex
    refine ⟨g, Fintype.mem_piFinset.mpr fun x => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hF_nd (g x) (hgF x), hgml x⟩, ?_⟩
    have himgF : Finset.univ.image g = F := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact hgF x
      · intro heF
        have hmemT' : Sym2.map (mergeLast n) e ∈ T' := hTimg ▸ Finset.mem_image_of_mem _ heF
        refine ⟨⟨Sym2.map (mergeLast n) e, hmemT'⟩, ?_⟩
        exact hF_inj (hgF _) heF (hgml _)
    dsimp only
    rw [himgF, hT_eq]
  · intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    have hg_inj : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext ((Finset.mem_filter.mp (hg' x)).2.2.symm.trans
        (by rw [hxy]; exact (Finset.mem_filter.mp (hg' y)).2.2))
    have hnot : e₀ ∉ Finset.univ.image (fun e' : T' => g e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    rw [Finset.prod_insert hnot, Finset.prod_image (fun x _ y _ h => hg_inj h)]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hne : g x ≠ e₀ := fun h => hnot (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    dsimp [w₀]; rw [Function.update_of_ne hne]

private lemma kirchhoff_weighted :
    ∀ (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ), (redLap n w).det = treeSum n w := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [Matrix.det_isEmpty]
    dsimp [treeSum]
    have htf : treeFinsets 1 = {∅} := by
      classical
      ext T
      simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hnd⟩
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a = b := Subsingleton.elim a b
          exact hnd s(a, b) he (by simp [hab])
      · rintro rfl
        refine ⟨?_, by simp⟩
        rw [SimpleGraph.isTree_iff_connected_and_card]
        constructor
        · refine ⟨fun a b => ?_⟩
          rw [Subsingleton.elim a b]
        · simp
    rw [htf, Finset.sum_singleton, Finset.prod_empty]
  | succ n ih =>
    -- Induction on the number of non-diagonal edges with nonzero weight
    intro w
    let supp : (Sym2 (Fin (n + 2)) → ℚ) → Finset (Sym2 (Fin (n + 2))) := fun w' =>
      Finset.univ.filter (fun e => ¬ e.IsDiag ∧ w' e ≠ 0)
    have hstrong : ∀ (m : ℕ) (w' : Sym2 (Fin (n + 2)) → ℚ),
        (supp w').card = m → (redLap (n + 1) w').det = treeSum (n + 1) w' := by
      intro m
      induction m with
      | zero =>
        intro w' hm
        have hw0 : ∀ e : Sym2 (Fin (n + 2)), ¬ e.IsDiag → w' e = 0 := by
          intro e hnd
          by_contra hne
          have hmem : e ∈ supp w' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnd, hne⟩
          have hpos : 0 < (supp w').card := Finset.card_pos.mpr ⟨e, hmem⟩
          omega
        have hmat0 : redLap (n + 1) w' = 0 := by
          ext i j
          simp only [redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply, Matrix.zero_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : k = i.castSucc
            · rw [if_pos hk]
            · rw [if_neg hk, hw0 _ (by simp [Sym2.isDiag_iff_proj_eq, Ne.symm hk])]
          · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
            rw [if_neg hij', hw0 _ (by simp [hij']), neg_zero]
        rw [hmat0, Matrix.det_zero]
        symm
        dsimp [treeSum]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTprop : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (n + 2))))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag := by
          simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using hT
        have hTtree := hTprop.1
        have hTnd := hTprop.2
        have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).2
        have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (n + 2))))).edgeSet = (T : Set (Sym2 (Fin (n + 2)))) := by
          ext e; simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
          exact ⟨fun h => h.1, fun h => ⟨h, hTnd e h⟩⟩
        rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e, heT⟩ := hne
        exact Finset.prod_eq_zero heT (hw0 e (hTnd e heT))
      | succ m ihm =>
        intro w' hm
        have hne : (supp w').Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e₁, he₁⟩ := hne
        have he1_nd : ¬ e₁.IsDiag := (Finset.mem_filter.mp he₁).2.1
        have he1_nz : w' e₁ ≠ 0 := (Finset.mem_filter.mp he₁).2.2
        induction e₁ using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using he1_nd
          -- Build a permutation σ sending (Fin.last n).castSucc ↦ a and Fin.last (n + 1) ↦ b
          let p1 : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last (n + 1)) b
          let a' : Fin (n + 2) := p1.symm a
          have ha'_ne : a' ≠ Fin.last (n + 1) := by
            intro h
            have : a = b := by
              have h1 := congrArg p1 h
              simpa [a', p1] using h1
            exact hab this
          let p2 : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc a'
          let σ : Equiv.Perm (Fin (n + 2)) := p1 * p2
          have hσ_b : σ (Fin.last (n + 1)) = b := by
            have hne1 : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_ne_last _).symm
            have hne2 : Fin.last (n + 1) ≠ a' := ha'_ne.symm
            simp only [σ, Equiv.Perm.mul_apply, p2, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              p1, Equiv.swap_apply_left]
          have hσ_a : σ (Fin.last n).castSucc = a := by
            simp only [σ, Equiv.Perm.mul_apply, p2, Equiv.swap_apply_left, a', Equiv.apply_symm_apply]
          let w1 : Sym2 (Fin (n + 2)) → ℚ := fun e => w' (Sym2.map σ e)
          let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
          have hσ_e0 : Sym2.map σ e₀ = s(a, b) := by
            simp [e₀, Sym2.map_mk, hσ_a, hσ_b]
          have hw1_e0 : w1 e₀ ≠ 0 := by
            dsimp [w1]; rw [hσ_e0]; exact he1_nz
          let w0 := Function.update w1 e₀ 0
          have hcard_w1 : (supp w1).card = m + 1 := by
            rw [← hm]
            refine Finset.card_nbij (Sym2.map σ) ?_ ?_ ?_
            · intro e he
              have he' := (Finset.mem_filter.mp he).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, he'.2⟩
              induction e using Sym2.ind with
              | _ x y =>
                have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using he'.1
                simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.injective.ne hxy
            · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
            · intro e he
              have he' := (Finset.mem_filter.mp he).2
              refine ⟨Sym2.map σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · induction e using Sym2.ind with
                | _ x y =>
                  have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using he'.1
                  simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.symm.injective.ne hxy
              · dsimp [w1]; simpa [Sym2.map_map] using he'.2
              · simp [Sym2.map_map]
          have hsupp_w0 : supp w0 = (supp w1).erase e₀ := by
            ext e
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases he : e = e₀
            · subst he; simp [w0]
            · simp [he, w0, Function.update_of_ne he]
          have he0_mem : e₀ ∈ supp w1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e₀, Fin.castSucc_ne_last], hw1_e0⟩
          have hcard_w0 : (supp w0).card = m := by
            rw [hsupp_w0, Finset.card_erase_of_mem he0_mem, hcard_w1]
            omega
          rw [← det_redLap_perm (n + 1) w' σ, ← treeSum_perm (n + 1) w' σ]
          change (redLap (n + 1) w1).det = treeSum (n + 1) w1
          rw [det_redLap_delete_contract_last n w1, treeSum_delete_contract_last n w1]
          rw [ihm w0 hcard_w0, ih (contractLast n w0)]
    exact hstrong (supp w).card w rfl

private lemma kirchhoff_simpleGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    ((G.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc).det = (numSpanningTrees G : ℚ) := by
  classical
  let w : Sym2 (Fin (n + 1)) → ℚ := fun e => if e ∈ G.edgeSet then 1 else 0
  have hmat : (G.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc = redLap n w := by
    ext i j
    simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      redLap, fullLap, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ G.Adj i.castSucc i.castSucc := G.loopless.irrefl _
      rw [if_pos rfl, if_neg hnot, sub_zero, if_pos rfl, SimpleGraph.degree_eq_sum_if_adj]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i.castSucc
      · subst hk; simp [hnot]
      · rw [if_neg hk]; simp [w, SimpleGraph.mem_edgeSet]
    · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
      rw [if_neg hij', if_neg hij', zero_sub]
      dsimp [w]
      by_cases hadj : G.Adj i.castSucc j.castSucc
      · rw [if_pos hadj, if_pos (G.mem_edgeSet.mpr hadj)]
      · rw [if_neg hadj, if_neg (fun h => hadj (G.mem_edgeSet.mp h)), neg_zero]
  rw [hmat, kirchhoff_weighted n w]
  -- Show treeSum n w = (numSpanningTrees G : ℚ)
  dsimp [treeSum]
  unfold numSpanningTrees
  let S_fin : Finset (Finset (Sym2 (Fin (n + 1)))) :=
    (treeFinsets (n + 1)).filter (fun (T : Finset (Sym2 (Fin (n + 1)))) => (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet)
  have hsum_eq : ∑ T ∈ treeFinsets (n + 1), ∏ e ∈ T, w e = (S_fin.card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 1))
      (fun (T : Finset (Sym2 (Fin (n + 1)))) => (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet)]
    have hzero : ∑ T ∈ (treeFinsets (n + 1)).filter
        (fun (T : Finset (Sym2 (Fin (n + 1)))) => ¬ (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet), ∏ e ∈ T, w e = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hnsub := (Finset.mem_filter.mp hT).2
      rw [Set.not_subset] at hnsub
      obtain ⟨e, heT, hneG⟩ := hnsub
      exact Finset.prod_eq_zero (Finset.mem_coe.mp heT) (if_neg hneG)
    rw [hzero, add_zero]
    have hones : ∑ T ∈ S_fin, ∏ e ∈ T, w e = ∑ _T ∈ S_fin, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun T hT => Finset.prod_eq_one fun e he => ?_
      exact if_pos ((Finset.mem_filter.mp hT).2 (Finset.mem_coe.mpr he))
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  congr 1
  -- Bijection between S_fin and {T : Set ... | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree}
  rw [← Set.ncard_coe_finset]
  have himg : (fun T : Finset (Sym2 (Fin (n + 1))) => (T : Set (Sym2 (Fin (n + 1))))) '' (S_fin : Set _) =
      {T : Set (Sym2 (Fin (n + 1))) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} := by
    ext T
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · rintro ⟨Tf, hTf, rfl⟩
      have h1 := Finset.mem_filter.mp hTf
      have h2 : (SimpleGraph.fromEdgeSet (Tf : Set (Sym2 (Fin (n + 1))))).IsTree ∧ ∀ e ∈ Tf, ¬ e.IsDiag := by
        simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using h1.1
      exact ⟨h1.2, h2.1⟩
    · rintro ⟨hTsub, hTtree⟩
      refine ⟨T.toFinset, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simpa [Set.coe_toFinset] using hTtree, fun e he => ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (hTsub (Set.mem_toFinset.mp he))
      · simpa [Set.coe_toFinset] using hTsub
      · exact Set.coe_toFinset T
  rw [← himg, Set.InjOn.ncard_image (fun _ _ _ _ h => Finset.coe_injective h)]

end Kirchhoff
section R9Realization

open Classical

private lemma det_add_diag_single {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℤ) (t : V) :
    (L + Matrix.single t t (1 : ℤ)).det =
      L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  classical
  have hrow : L + Matrix.single t t (1 : ℤ) = Matrix.updateRow L t (L t + Pi.single t 1) := by
    ext i j
    by_cases hi : i = t
    · subst hi
      simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow_ne hi, Matrix.single_apply, Ne.symm hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e0 : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let e : V ≃ Fin (n + 1) := e0.trans (Equiv.swap (e0 t) (Fin.last n))
  have het : e t = Fin.last n := by simp [e]
  have hsub : (Matrix.updateRow L t (Pi.single t (1 : ℤ))).det =
      ((Matrix.updateRow L t (Pi.single t (1 : ℤ))).submatrix e.symm e.symm).det :=
    (Matrix.det_submatrix_equiv_self e.symm _).symm
  rw [hsub]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := L.submatrix e.symm e.symm
  have hmat : (Matrix.updateRow L t (Pi.single t (1 : ℤ))).submatrix e.symm e.symm =
      Matrix.updateRow A (Fin.last n) (Pi.single (Fin.last n) 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, A]
    by_cases hi : i = Fin.last n
    · subst hi
      have hsym : e.symm (Fin.last n) = t := e.symm_apply_eq.mpr het.symm
      rw [hsym, Matrix.updateRow_self, Matrix.updateRow_self, Pi.single_apply, Pi.single_apply]
      by_cases hj : j = Fin.last n
      · subst hj; rw [if_pos hsym, if_pos rfl]
      · rw [if_neg (fun h => hj (e.symm.injective (h.trans hsym.symm))), if_neg hj]
    · have hne : e.symm i ≠ t := fun h => hi (by simpa [het] using congrArg e h)
      rw [Matrix.updateRow_ne hne, Matrix.updateRow_ne hi]; rfl
  rw [hmat, Matrix.det_succ_row _ (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    have hsign : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      rw [← two_mul]; simp
    rw [hsign, one_mul]
    let φ : Fin n ≃ {v : V // v ≠ t} :=
      { toFun := fun i => ⟨e.symm i.castSucc, fun h => Fin.castSucc_ne_last i (by simpa [het] using congrArg e h)⟩
        invFun := fun v => ⟨(e v.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1).isLt)
          (fun h => v.2 (e.injective (by rw [het]; exact Fin.ext h)))⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun v => Subtype.ext (by
          have : (⟨(e v.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1).isLt)
            (fun h => v.2 (e.injective (by rw [het]; exact Fin.ext h)))⟩ : Fin n).castSucc = e v.1 := Fin.ext rfl
          exact congrArg e.symm this |>.trans (e.symm_apply_apply v.1)) }
    have hmat_phi : (Matrix.updateRow A (Fin.last n) (Pi.single (Fin.last n) (1 : ℤ))).submatrix
        (Fin.last n).succAbove (Fin.last n).succAbove =
        (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).submatrix φ φ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, φ, Equiv.coe_fn_mk]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]; rfl
    rw [hmat_phi, Matrix.det_submatrix_equiv_self]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_updateRow_single_self {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℤ) (t : V) :
    (Matrix.updateRow L t (Pi.single t (1 : ℤ))).det =
      (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  have h := det_add_diag_single L t
  have hrow : L + Matrix.single t t (1 : ℤ) = Matrix.updateRow L t (L t + Pi.single t 1) := by
    ext i j
    by_cases hi : i = t
    · subst hi; simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow_ne hi, Matrix.single_apply, Ne.symm hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self] at h
  omega

private lemma step_S_det {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℤ) (t : V) :
    let M : Matrix (V ⊕ Unit) (V ⊕ Unit) ℤ :=
      Matrix.fromBlocks (L + Matrix.single t t 1)
        (Matrix.of fun i _ => if i = t then -1 else 0)
        (Matrix.of fun _ j => if j = t then -1 else 0)
        (Matrix.of fun _ _ => 1)
    M.det = L.det ∧
    (M.submatrix (Sum.inl : V → V ⊕ Unit) Sum.inl).det =
      L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  intro M
  constructor
  · let U : Matrix (V ⊕ Unit) (V ⊕ Unit) ℤ := Matrix.of fun a b =>
      match a, b with
      | .inl i, .inl j => if i = j then 1 else 0
      | .inl i, .inr _ => if i = t then 1 else 0
      | .inr _, .inl _ => 0
      | .inr _, .inr _ => 1
    have hUdet : U.det = 1 := by
      have : U = Matrix.fromBlocks (1 : Matrix V V ℤ) (Matrix.of fun i _ => if i = t then (1 : ℤ) else 0)
          0 (1 : Matrix Unit Unit ℤ) := by
        ext a b; rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩ <;> simp [U, Matrix.one_apply]
      rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have hUM : U * M = Matrix.fromBlocks L 0 (Matrix.of fun _ j => if j = t then (-1 : ℤ) else 0) 1 := by
      ext a b
      rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, U, M,
          Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
          Matrix.single_apply]
        by_cases hit : i = t
        · subst hit
          simp only [↓reduceIte, one_mul]
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> simp [hij, eq_comm]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [if_neg hit, zero_mul, add_zero]
          rw [Finset.sum_eq_single i]
          · simp [hit, Ne.symm hit]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, U, M,
          Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hit : i = t <;> simp [hit, eq_comm]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, U, M]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, U, M]
    have hdet := congrArg Matrix.det hUM
    rw [Matrix.det_mul, hUdet, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hdet
    exact hdet
  · change (L + Matrix.single t t 1).det = _
    exact det_add_diag_single L t

private lemma step_g1_det {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℤ) (t : V) :
    let M : Matrix (V ⊕ Unit) (V ⊕ Unit) ℤ :=
      Matrix.fromBlocks (L + Matrix.single t t 1)
        (Matrix.of fun i _ => if i = t then -1 else 0)
        (Matrix.of fun _ j => if j = t then -1 else 0)
        (Matrix.of fun _ _ => 2)
    M.det = 2 * L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det ∧
    (M.submatrix (Sum.inl : V → V ⊕ Unit) Sum.inl).det =
      L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  intro M
  constructor
  · let r1 : V ⊕ Unit → ℤ := fun
      | .inl j => if j = t then -1 else 0
      | .inr _ => 1
    let r2 : V ⊕ Unit → ℤ := fun
      | .inl _ => 0
      | .inr _ => 1
    have hM_split : M = Matrix.updateRow M (Sum.inr ()) (r1 + r2) := by
      ext a b
      rcases a with i | ⟨⟩
      · rw [Matrix.updateRow_ne Sum.inl_ne_inr]
      · rw [Matrix.updateRow_self]
        rcases b with j | ⟨⟩ <;> simp [M, r1, r2]
    rw [hM_split, Matrix.det_updateRow_add]
    have h1 : (Matrix.updateRow M (Sum.inr ()) r1).det = L.det := by
      have heq : Matrix.updateRow M (Sum.inr ()) r1 =
          Matrix.fromBlocks (L + Matrix.single t t 1)
            (Matrix.of fun i _ => if i = t then -1 else 0)
            (Matrix.of fun _ j => if j = t then -1 else 0)
            (Matrix.of fun _ _ => 1) := by
        ext a b
        rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
        · rw [Matrix.updateRow_ne Sum.inl_ne_inr]; rfl
        · rw [Matrix.updateRow_ne Sum.inl_ne_inr]; rfl
        · rw [Matrix.updateRow_self]; rfl
        · rw [Matrix.updateRow_self]; rfl
      rw [heq]; exact (step_S_det L t).1
    have h2 : (Matrix.updateRow M (Sum.inr ()) r2).det =
        L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
      have heq : Matrix.updateRow M (Sum.inr ()) r2 =
          Matrix.fromBlocks (L + Matrix.single t t 1)
            (Matrix.of fun i _ => if i = t then -1 else 0) 0 (1 : Matrix Unit Unit ℤ) := by
        ext a b
        rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
        · rw [Matrix.updateRow_ne Sum.inl_ne_inr]; rfl
        · rw [Matrix.updateRow_ne Sum.inl_ne_inr]; rfl
        · rw [Matrix.updateRow_self]; rfl
        · rw [Matrix.updateRow_self]; simp [r2, Matrix.one_apply]
      rw [heq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      exact det_add_diag_single L t
    rw [h1, h2]; ring
  · change (L + Matrix.single t t 1).det = _
    exact det_add_diag_single L t

private lemma glue_det {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (L₁ : Matrix V₁ V₁ ℤ) (t₁ : V₁) (L₂ : Matrix V₂ V₂ ℤ) (t₂ : V₂) :
    let M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℤ :=
      Matrix.fromBlocks (L₁ + Matrix.single t₁ t₁ 1)
        (Matrix.of fun i j => if i = t₁ ∧ j = t₂ then -1 else 0)
        (Matrix.of fun i j => if i = t₂ ∧ j = t₁ then -1 else 0)
        (L₂ + Matrix.single t₂ t₂ 1)
    M.det =
      L₁.det * (L₂.det + (L₂.submatrix (Subtype.val : {v : V₂ // v ≠ t₂} → V₂) Subtype.val).det) +
      (L₁.submatrix (Subtype.val : {v : V₁ // v ≠ t₁} → V₁) Subtype.val).det * L₂.det := by
  intro M
  let r1 : V₁ ⊕ V₂ → ℤ := fun
    | .inl j => L₁ t₁ j
    | .inr _ => 0
  let r2 : V₁ ⊕ V₂ → ℤ := fun
    | .inl j => if j = t₁ then 1 else 0
    | .inr j => if j = t₂ then -1 else 0
  have hsplit : M = Matrix.updateRow M (Sum.inl t₁) (r1 + r2) := by
    ext a b
    rcases a with i | i
    · by_cases hi : i = t₁
      · subst hi; rw [Matrix.updateRow_self]
        rcases b with j | j <;> simp [M, r1, r2, Matrix.single_apply, eq_comm]
      · rw [Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h))]
    · rw [Matrix.updateRow_ne Sum.inr_ne_inl]
  rw [hsplit, Matrix.det_updateRow_add]
  have hterm1 : (Matrix.updateRow M (Sum.inl t₁) r1).det =
      L₁.det * (L₂.det + (L₂.submatrix (Subtype.val : {v : V₂ // v ≠ t₂} → V₂) Subtype.val).det) := by
    have heq : Matrix.updateRow M (Sum.inl t₁) r1 =
        Matrix.fromBlocks L₁ 0
          (Matrix.of fun i j => if i = t₂ ∧ j = t₁ then -1 else 0)
          (L₂ + Matrix.single t₂ t₂ 1) := by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · by_cases hi : i = t₁
        · subst hi; rw [Matrix.updateRow_self]; rfl
        · rw [Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h))]; simp [M, Matrix.single_apply, Ne.symm hi]
      · by_cases hi : i = t₁
        · subst hi; rw [Matrix.updateRow_self]; rfl
        · rw [Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h))]; simp [M, hi]
      · rw [Matrix.updateRow_ne Sum.inr_ne_inl]; rfl
      · rw [Matrix.updateRow_ne Sum.inr_ne_inl]; rfl
    rw [heq, Matrix.det_fromBlocks_zero₁₂, det_add_diag_single L₂ t₂]
  have hterm2 : (Matrix.updateRow M (Sum.inl t₁) r2).det =
      (L₁.submatrix (Subtype.val : {v : V₁ // v ≠ t₁} → V₁) Subtype.val).det * L₂.det := by
    let U : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℤ := Matrix.of fun a b =>
      match a, b with
      | .inl i, .inl j => if i = j then 1 else 0
      | .inl _, .inr _ => 0
      | .inr i, .inl j => if i = t₂ ∧ j = t₁ then 1 else 0
      | .inr i, .inr j => if i = j then 1 else 0
    have hUdet : U.det = 1 := by
      have : U = Matrix.fromBlocks (1 : Matrix V₁ V₁ ℤ) 0
          (Matrix.of fun i j => if i = t₂ ∧ j = t₁ then (1 : ℤ) else 0) (1 : Matrix V₂ V₂ ℤ) := by
        ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [U, Matrix.one_apply]
      rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hUM : U * Matrix.updateRow M (Sum.inl t₁) r2 =
        Matrix.fromBlocks (Matrix.updateRow L₁ t₁ (Pi.single t₁ 1))
          (Matrix.of fun i j => if i = t₁ ∧ j = t₂ then -1 else 0)
          0 L₂ := by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₁, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
          by_cases hi : i = t₁
          · subst hi; rw [Matrix.updateRow_self, Matrix.updateRow_self]; simp [r2, Pi.single_apply]
          · rw [Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h)), Matrix.updateRow_ne hi]
            simp [M, Matrix.single_apply, Ne.symm hi]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
          by_cases hi : i = t₁
          · subst hi; rw [Matrix.updateRow_self]; simp [r2]
          · rw [Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h))]; simp [M, hi]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hleft : ∑ x : V₁, (if i = t₂ ∧ x = t₁ then (1 : ℤ) else 0) *
            Matrix.updateRow M (Sum.inl t₁) r2 (Sum.inl x) (Sum.inl j) =
            if i = t₂ ∧ j = t₁ then 1 else 0 := by
          by_cases hi : i = t₂
          · subst hi
            rw [Finset.sum_eq_single t₁]
            · simp [r2, Matrix.updateRow_self]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hi]
        have hright : ∑ x : V₂, (if i = x then (1 : ℤ) else 0) *
            Matrix.updateRow M (Sum.inl t₁) r2 (Sum.inr x) (Sum.inl j) =
            if i = t₂ ∧ j = t₁ then -1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp [Matrix.updateRow_ne Sum.inr_ne_inl, M]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright]; split_ifs <;> ring
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₂]
        have hleft : ∑ x : V₁, (if i = t₂ ∧ x = t₁ then (1 : ℤ) else 0) *
            Matrix.updateRow M (Sum.inl t₁) r2 (Sum.inl x) (Sum.inr j) =
            if i = t₂ ∧ j = t₂ then -1 else 0 := by
          by_cases hi : i = t₂
          · subst hi
            rw [Finset.sum_eq_single t₁]
            · simp [r2, Matrix.updateRow_self]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hi]
        have hright : ∑ x : V₂, (if i = x then (1 : ℤ) else 0) *
            Matrix.updateRow M (Sum.inl t₁) r2 (Sum.inr x) (Sum.inr j) =
            L₂ i j + if i = t₂ ∧ j = t₂ then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp [Matrix.updateRow_ne Sum.inr_ne_inl, M, Matrix.single_apply, eq_comm]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright]; split_ifs <;> ring
    have hdet := congrArg Matrix.det hUM
    rw [Matrix.det_mul, hUdet, one_mul, Matrix.det_fromBlocks_zero₂₁,
      det_updateRow_single_self L₁ t₁] at hdet
    exact hdet
  rw [hterm1, hterm2]

private noncomputable def treeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard

private noncomputable def forestCount {V : Type*} (G : SimpleGraph V) (h t : V) : ℕ :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ s(h, t) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h, t) T)).IsTree}.ncard

private lemma tau_f_of_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h t : V) (hht : h ≠ t) :
    let L : Matrix {v : V // v ≠ h} {v : V // v ≠ h} ℤ :=
      (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val
    (treeCount G : ℤ) = L.det ∧
    (forestCount G h t : ℤ) =
      (L.submatrix (Subtype.val : {v : {v : V // v ≠ h} // v.1 ≠ t} → {v : V // v ≠ h}) Subtype.val).det := by
  classical
  intro L
  have hcard_ge : 2 ≤ Fintype.card V := by
    have : ({h, t} : Finset V).card = 2 := Finset.card_pair hht
    exact this ▸ Finset.card_le_univ _
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨Fintype.card V - 2, by omega⟩
  let e0 : V ≃ Fin (n + 2) := Fintype.equivFinOfCardEq hn
  let e : V ≃ Fin (n + 2) := e0.trans (Equiv.swap (e0 h) (Fin.last (n + 1)))
  have heh : e h = Fin.last (n + 1) := by simp [e]
  have het_ne : e t ≠ Fin.last (n + 1) := fun hc => hht (e.injective (hc.symm ▸ heh.symm)).symm
  let i₀ : Fin (n + 1) := ⟨(e t).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e t).isLt)
    (fun hc => het_ne (Fin.ext hc))⟩
  have hei0 : i₀.castSucc = e t := Fin.ext rfl
  let G' : SimpleGraph (Fin (n + 2)) := G.map e.toEmbedding
  have hG'_adj : ∀ a b, G'.Adj a b ↔ G.Adj (e.symm a) (e.symm b) := by
    intro a b
    simp only [G', SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩; simpa using hxy
    · intro hxy; exact ⟨e.symm a, e.symm b, hxy, by simp, by simp⟩
  have hG'_edge : ∀ s, s ∈ G'.edgeSet ↔ Sym2.map e.symm s ∈ G.edgeSet := by
    intro s; induction s using Sym2.ind with | _ a b => simp [SimpleGraph.mem_edgeSet, Sym2.map_mk, hG'_adj]
  let φ : Fin (n + 1) ≃ {v : V // v ≠ h} :=
    { toFun := fun i => ⟨e.symm i.castSucc, fun hc => Fin.castSucc_ne_last i (by simpa [heh] using congrArg e hc)⟩
      invFun := fun v => ⟨(e v.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1).isLt)
        (fun hc => v.2 (e.injective (by rw [heh]; exact Fin.ext hc)))⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun v => Subtype.ext (by
        have : (⟨(e v.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1).isLt)
          (fun hc => v.2 (e.injective (by rw [heh]; exact Fin.ext hc)))⟩ : Fin (n + 1)).castSucc = e v.1 := Fin.ext rfl
        simp [this]) }
  have hL_eq : (G'.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc =
      (L.map (Int.cast : ℤ → ℚ)).submatrix φ φ := by
    ext i j
    simp only [Matrix.submatrix_apply, L, Matrix.map_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, φ, Equiv.coe_fn_mk]
    by_cases hij : i = j
    · subst hij
      have hne_s : ¬ G'.Adj i.castSucc i.castSucc := G'.loopless.irrefl _
      have hne_g : ¬ G.Adj (e.symm i.castSucc) (e.symm i.castSucc) := G.loopless.irrefl _
      simp only [↓reduceIte, hne_s, hne_g, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
      rw [← Equiv.sum_comp e (fun x => if G'.Adj i.castSucc x then (1 : ℚ) else 0)]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      have hiff : G'.Adj i.castSucc (e v) ↔ G.Adj (e.symm i.castSucc) v := by
        simpa [e.symm_apply_apply] using hG'_adj i.castSucc (e v)
      by_cases hv : G.Adj (e.symm i.castSucc) v
      · rw [if_pos (hiff.mpr hv), if_pos hv]
      · rw [if_neg (fun h => hv (hiff.mp h)), if_neg hv]
    · have hij_c : i.castSucc ≠ j.castSucc := fun hc => hij (Fin.castSucc_inj.mp hc)
      have hij_v : e.symm i.castSucc ≠ e.symm j.castSucc := fun hc => hij_c (e.symm.injective hc)
      rw [if_neg hij_c, if_neg hij_v, zero_sub, zero_sub]
      by_cases hadj : G.Adj (e.symm i.castSucc) (e.symm j.castSucc)
      · rw [if_pos ((hG'_adj _ _).mpr hadj), if_pos hadj]; norm_num
      · rw [if_neg (fun h => hadj ((hG'_adj _ _).mp h)), if_neg hadj]; norm_num
  have htau_q : (treeCount G' : ℚ) = (L.det : ℚ) := by
    change (numSpanningTrees G' : ℚ) = (L.det : ℚ)
    rw [← kirchhoff_simpleGraph G', hL_eq, Matrix.det_submatrix_equiv_self]
    exact (RingHom.map_det (Int.castRingHom ℚ) L).symm
  have htree_map : ∀ T : Set (Sym2 V),
      (SimpleGraph.fromEdgeSet (Sym2.map e '' T)).IsTree ↔ (SimpleGraph.fromEdgeSet T).IsTree := by
    intro T
    have hiso : SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' T) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image, Sym2.map_mk]
          constructor
          · rintro ⟨⟨s, hs, hse⟩, hne⟩
            have : s = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hse)
            exact ⟨this ▸ hs, fun hab => hne (by simp [hab])⟩
          · rintro ⟨hab, hne⟩
            exact ⟨⟨s(a, b), hab, rfl⟩, fun heq => hne (e.injective heq)⟩ }
    exact ⟨fun h => hiso.symm.isTree_iff.mp h, fun h => hiso.isTree_iff.mp h⟩
  have htau_eq : treeCount G = treeCount G' := by
    unfold treeCount
    have himg : (fun T : Set (Sym2 V) => Sym2.map e '' T) ''
        {T | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} =
        {T' | T' ⊆ G'.edgeSet ∧ (SimpleGraph.fromEdgeSet T').IsTree} := by
      ext T'
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨T, ⟨hTsub, hTtr⟩, rfl⟩
        exact ⟨by rintro _ ⟨s, hs, rfl⟩; rw [hG'_edge]; simpa [Sym2.map_map] using hTsub hs,
          (htree_map T).mpr hTtr⟩
      · rintro ⟨hTsub, hTtr⟩
        have hTinv : Sym2.map e '' (Sym2.map e.symm '' T') = T' := by
          ext s; simp only [Set.mem_image]; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hu
          · intro hs; exact ⟨Sym2.map e.symm s, ⟨s, hs, rfl⟩, by simp [Sym2.map_map]⟩
        exact ⟨Sym2.map e.symm '' T', ⟨by rintro _ ⟨s, hs, rfl⟩; exact (hG'_edge s).mp (hTsub hs),
          (htree_map _).mp (by rwa [hTinv])⟩, hTinv⟩
    have hinj : Set.InjOn (fun T : Set (Sym2 V) => Sym2.map e '' T) {T | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} :=
      fun _ _ _ _ heq => Set.image_injective.mpr (Sym2.map.injective e.injective) heq
    rw [← himg, hinj.ncard_image]
  constructor
  · exact_mod_cast (by rw [htau_eq]; exact htau_q : (treeCount G : ℚ) = (L.det : ℚ))
  · let e0_edge : Sym2 (Fin (n + 2)) := s(i₀.castSucc, Fin.last (n + 1))
    let w₀ : Sym2 (Fin (n + 2)) → ℚ := fun s => if s ∈ G'.edgeSet ∧ s ≠ e0_edge then 1 else 0
    let w₁ : Sym2 (Fin (n + 2)) → ℚ := Function.update w₀ e0_edge 1
    have hw_diff : redLap (n + 1) w₁ =
        Matrix.updateRow (redLap (n + 1) w₀) i₀ (redLap (n + 1) w₀ i₀ + Pi.single i₀ 1) := by
      ext i j
      simp only [redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
      by_cases hi : i = i₀
      · subst i
        rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
        by_cases hj : j = i₀
        · subst j
          simp only [↓reduceIte]
          simp only [Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte]
          change (∑ k : Fin (n + 2), if k = i₀.castSucc then (0 : ℚ) else w₁ s(i₀.castSucc, k)) =
            (∑ k : Fin (n + 2), if k = i₀.castSucc then (0 : ℚ) else w₀ s(i₀.castSucc, k)) + 1
          rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k = i₀.castSucc then (0 : ℚ) else w₁ s(i₀.castSucc, k)) (a := Fin.last (n + 1)) (Finset.mem_univ _),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k = i₀.castSucc then (0 : ℚ) else w₀ s(i₀.castSucc, k)) (a := Fin.last (n + 1)) (Finset.mem_univ _)]
          have hne_l : Fin.last (n + 1) ≠ i₀.castSucc := (Fin.castSucc_ne_last i₀).symm
          rw [if_neg hne_l, if_neg hne_l]
          have hrest : ∑ k ∈ Finset.univ.erase (Fin.last (n + 1)), (if k = i₀.castSucc then (0 : ℚ) else w₁ s(i₀.castSucc, k)) =
              ∑ k ∈ Finset.univ.erase (Fin.last (n + 1)), (if k = i₀.castSucc then (0 : ℚ) else w₀ s(i₀.castSucc, k)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            split_ifs with hki
            · rfl
            · have hne : s(i₀.castSucc, k) ≠ e0_edge := by
                dsimp [e0_edge]; rw [Sym2.eq_iff]
                rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                · exact (Finset.mem_erase.mp hk).1 h2
                · exact Fin.castSucc_ne_last i₀ h1
              exact Function.update_of_ne hne 1 w₀
          have h1 : w₁ s(i₀.castSucc, Fin.last (n + 1)) = 1 := Function.update_self _ _ _
          have h0 : w₀ s(i₀.castSucc, Fin.last (n + 1)) = 0 := if_neg (fun ⟨_, h⟩ => h rfl)
          rw [hrest, h1, h0]; ring
        · have hj' : i₀.castSucc ≠ j.castSucc := fun hc => hj (Fin.castSucc_inj.mp hc).symm
          simp only [Matrix.submatrix_apply, Matrix.of_apply, if_neg hj', if_neg hj, add_zero]
          have hne : s(i₀.castSucc, j.castSucc) ≠ e0_edge := by
            dsimp [e0_edge]; rw [Sym2.eq_iff]
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact Fin.castSucc_ne_last j h2
            · exact Fin.castSucc_ne_last i₀ h1
          exact congrArg Neg.neg (Function.update_of_ne hne 1 w₀)
      · rw [Matrix.updateRow_ne hi]
        by_cases hj : i = j
        · subst j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hk
          · rfl
          · have hne : s(i.castSucc, k) ≠ e0_edge := by
              dsimp [e0_edge]; rw [Sym2.eq_iff]
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hi (Fin.castSucc_inj.mp h1)
              · exact Fin.castSucc_ne_last i h1
            exact Function.update_of_ne hne 1 w₀
        · have hj' : i.castSucc ≠ j.castSucc := fun hc => hj (Fin.castSucc_inj.mp hc)
          simp only [Matrix.submatrix_apply, Matrix.of_apply, if_neg hj']
          have hne : s(i.castSucc, j.castSucc) ≠ e0_edge := by
            dsimp [e0_edge]; rw [Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hi (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last i h1
          exact congrArg Neg.neg (Function.update_of_ne hne 1 w₀)
    have hdet_diff : (redLap (n + 1) w₁).det - (redLap (n + 1) w₀).det =
        (((G'.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove i₀.succAbove).det := by
      rw [hw_diff, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_sub_cancel_left]
      have hupd : (Matrix.updateRow (redLap (n + 1) w₀) i₀ (Pi.single i₀ 1)).det =
          ((redLap (n + 1) w₀).submatrix i₀.succAbove i₀.succAbove).det := by
        rw [Matrix.det_succ_row _ i₀, Finset.sum_eq_single i₀]
        · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
          have hsign : (-1 : ℚ) ^ ((i₀ : ℕ) + (i₀ : ℕ)) = 1 := by rw [← two_mul]; simp
          rw [hsign, one_mul]
          congr 1; ext a b
          simp only [Matrix.submatrix_apply]
          rw [Matrix.updateRow_ne (Fin.succAbove_ne i₀ a)]
        · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hupd]
      congr 1; ext a b
      simp only [Matrix.submatrix_apply, redLap, fullLap, Matrix.of_apply,
        SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      have ha_ne : i₀.succAbove a ≠ i₀ := Fin.succAbove_ne i₀ a
      by_cases hab : a = b
      · subst hab
        have hnot : ¬ G'.Adj (i₀.succAbove a).castSucc (i₀.succAbove a).castSucc := G'.loopless.irrefl _
        rw [if_pos rfl, if_pos rfl, if_neg hnot, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = (i₀.succAbove a).castSucc
        · subst hk; simp [hnot]
        · rw [if_neg hk]
          have hne : s((i₀.succAbove a).castSucc, k) ≠ e0_edge := by
            dsimp [e0_edge]; rw [Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact ha_ne (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last _ h1
          simp [w₀, hne, SimpleGraph.mem_edgeSet]
      · have hab_c : (i₀.succAbove a).castSucc ≠ (i₀.succAbove b).castSucc :=
          fun hc => hab (Fin.succAbove_right_injective (Fin.castSucc_inj.mp hc))
        rw [if_neg hab_c, if_neg hab_c, zero_sub]
        have hne : s((i₀.succAbove a).castSucc, (i₀.succAbove b).castSucc) ≠ e0_edge := by
          dsimp [e0_edge]; rw [Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact ha_ne (Fin.castSucc_inj.mp h1)
          · exact Fin.castSucc_ne_last _ h1
        simp [w₀, hne, SimpleGraph.mem_edgeSet]
    have hsum_diff : treeSum (n + 1) w₁ - treeSum (n + 1) w₀ = (forestCount G' (Fin.last (n + 1)) i₀.castSucc : ℚ) := by
      dsimp [treeSum]
      rw [← Finset.sum_sub_distrib]
      let F_fin := (treeFinsets (n + 2)).filter fun T => e0_edge ∈ T ∧ ∀ s ∈ T.erase e0_edge, s ∈ G'.edgeSet
      have hterm : ∀ T ∈ treeFinsets (n + 2),
          (∏ s ∈ T, w₁ s - ∏ s ∈ T, w₀ s) = if e0_edge ∈ T ∧ ∀ s ∈ T.erase e0_edge, s ∈ G'.edgeSet then 1 else 0 := by
        intro T _
        by_cases he : e0_edge ∈ T
        · have h0 : ∏ s ∈ T, w₀ s = 0 := Finset.prod_eq_zero he (if_neg (fun ⟨_, h⟩ => h rfl))
          have h1 : ∏ s ∈ T, w₁ s = ∏ s ∈ T.erase e0_edge, w₀ s := by
            rw [← Finset.mul_prod_erase T w₁ he, show w₁ e0_edge = 1 from Function.update_self _ _ _, one_mul]
            refine Finset.prod_congr rfl fun s hs => Function.update_of_ne (Finset.ne_of_mem_erase hs) 1 w₀
          rw [h0, sub_zero, h1]
          by_cases hall : ∀ s ∈ T.erase e0_edge, s ∈ G'.edgeSet
          · rw [if_pos ⟨he, hall⟩]
            refine Finset.prod_eq_one fun s hs => if_pos ⟨hall s hs, Finset.ne_of_mem_erase hs⟩
          · rw [if_neg (fun ⟨_, h⟩ => hall h)]
            push_neg at hall
            obtain ⟨s, hs, hns⟩ := hall
            exact Finset.prod_eq_zero hs (if_neg (fun ⟨h, _⟩ => hns h))
        · rw [if_neg (fun ⟨h, _⟩ => he h)]
          have heq : ∏ s ∈ T, w₁ s = ∏ s ∈ T, w₀ s :=
            Finset.prod_congr rfl fun s hs => Function.update_of_ne (fun h => he (by rwa [← h])) 1 w₀
          rw [heq, sub_self]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      congr 1
      unfold forestCount
      rw [← Set.ncard_coe_finset]
      have himg : (fun T : Finset (Sym2 (Fin (n + 2))) => ((T.erase e0_edge : Finset _) : Set (Sym2 (Fin (n + 2))))) ''
          (F_fin : Set _) =
          {T : Set (Sym2 (Fin (n + 2))) | T ⊆ G'.edgeSet ∧ s(Fin.last (n + 1), i₀.castSucc) ∉ T ∧
            (SimpleGraph.fromEdgeSet (insert s(Fin.last (n + 1), i₀.castSucc) T)).IsTree} := by
        have hswap : s(Fin.last (n + 1), i₀.castSucc) = e0_edge := Sym2.eq_swap
        rw [hswap]
        ext T
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
        constructor
        · rintro ⟨Tf, hTf, rfl⟩
          obtain ⟨hTtr, heTf, hall⟩ := Finset.mem_filter.mp hTf
          have hTtr' : (SimpleGraph.fromEdgeSet (Tf : Set _)).IsTree := (by simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using hTtr : _ ∧ _).1
          refine ⟨fun s hs => hall s hs, fun hc => Finset.notMem_erase e0_edge Tf hc, ?_⟩
          have : insert e0_edge ((Tf.erase e0_edge : Finset _) : Set _) = (Tf : Set _) := by
            rw [← Finset.coe_insert, Finset.insert_erase heTf]
          rwa [this]
        · rintro ⟨hTsub, hnot, hTtr⟩
          let Tf : Finset (Sym2 (Fin (n + 2))) := insert e0_edge T.toFinset
          refine ⟨Tf, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
          · simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · have : (Tf : Set _) = insert e0_edge T := by simp [Tf]
              rwa [this]
            · intro s hs
              rcases Finset.mem_insert.mp hs with rfl | hsT
              · simp [e0_edge, Fin.castSucc_ne_last]
              · exact G'.not_isDiag_of_mem_edgeSet (hTsub (Set.mem_toFinset.mp hsT))
          · intro s hs
            rw [Finset.erase_insert (by simpa using hnot)] at hs
            exact hTsub (Set.mem_toFinset.mp hs)
          · have hne_tf : e0_edge ∉ T.toFinset := by simpa using hnot
            simp [Tf, Finset.erase_insert hne_tf]
      have hinj : Set.InjOn
          (fun T : Finset (Sym2 (Fin (n + 2))) => ((T.erase e0_edge : Finset _) : Set (Sym2 (Fin (n + 2)))))
          (F_fin : Set _) := by
        intro T₁ h1 T₂ h2 heq
        have he1 := (Finset.mem_filter.mp h1).2.1
        have he2 := (Finset.mem_filter.mp h2).2.1
        have hfeq : T₁.erase e0_edge = T₂.erase e0_edge := Finset.coe_injective heq
        rw [← Finset.insert_erase he1, ← Finset.insert_erase he2, hfeq]
      rw [← himg, hinj.ncard_image]
    have hfor_eq : forestCount G h t = forestCount G' (Fin.last (n + 1)) i₀.castSucc := by
      unfold forestCount
      have he_edge : Sym2.map e s(h, t) = s(Fin.last (n + 1), i₀.castSucc) := by
        simp [Sym2.map_mk, heh, hei0]
      have himg : (fun T : Set (Sym2 V) => Sym2.map e '' T) ''
          {T | T ⊆ G.edgeSet ∧ s(h, t) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h, t) T)).IsTree} =
          {T' | T' ⊆ G'.edgeSet ∧ s(Fin.last (n + 1), i₀.castSucc) ∉ T' ∧
            (SimpleGraph.fromEdgeSet (insert s(Fin.last (n + 1), i₀.castSucc) T')).IsTree} := by
        ext T'
        simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · rintro ⟨T, ⟨hTsub, hnot, hTtr⟩, rfl⟩
          refine ⟨by rintro _ ⟨s, hs, rfl⟩; rw [hG'_edge]; simpa [Sym2.map_map] using hTsub hs, ?_, ?_⟩
          · rintro ⟨s, hs, hse⟩
            exact hnot (Sym2.map.injective e.injective (hse.trans he_edge.symm) ▸ hs)
          · rw [← he_edge, ← Set.image_insert_eq]; exact (htree_map _).mpr hTtr
        · rintro ⟨hTsub, hnot, hTtr⟩
          have hTinv : Sym2.map e '' (Sym2.map e.symm '' T') = T' := by
            ext s; simp only [Set.mem_image]; constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hu
            · intro hs; exact ⟨Sym2.map e.symm s, ⟨s, hs, rfl⟩, by simp [Sym2.map_map]⟩
          refine ⟨Sym2.map e.symm '' T', ⟨by rintro _ ⟨s, hs, rfl⟩; exact (hG'_edge s).mp (hTsub hs), ?_, ?_⟩, hTinv⟩
          · rintro ⟨s, hs, hse⟩
            have : s = s(Fin.last (n + 1), i₀.castSucc) := by
              have := congrArg (Sym2.map e) hse
              simpa [Sym2.map_map, he_edge] using this
            exact hnot (this ▸ hs)
          · rw [← htree_map, Set.image_insert_eq, he_edge, hTinv]; exact hTtr
      have hinj : Set.InjOn (fun T : Set (Sym2 V) => Sym2.map e '' T) Set.univ :=
        fun _ _ _ _ heq => Set.image_injective.mpr (Sym2.map.injective e.injective) heq
      rw [← himg, (hinj.mono (Set.subset_univ _)).ncard_image]
    have hq_eq : (forestCount G h t : ℚ) =
        (((L.submatrix (Subtype.val : {v : {v : V // v ≠ h} // v.1 ≠ t} → {v : V // v ≠ h}) Subtype.val).det : ℤ) : ℚ) := by
      rw [hfor_eq, ← hsum_diff, ← kirchhoff_weighted (n + 1) w₁, ← kirchhoff_weighted (n + 1) w₀, hdet_diff, hL_eq]
      let ψ : Fin n ≃ {v : {v : V // v ≠ h} // v.1 ≠ t} :=
        { toFun := fun a => ⟨φ (i₀.succAbove a), fun hc => Fin.succAbove_ne i₀ a (by
            have h1 : (i₀.succAbove a).castSucc = e t := by simpa [φ] using congrArg e hc
            exact Fin.castSucc_inj.mp (h1.trans hei0.symm))⟩
          invFun := fun v => ⟨if (e v.1.1).val < i₀.val then (e v.1.1).val else (e v.1.1).val - 1, by
            have hne : e v.1.1 ≠ i₀.castSucc := fun hc => v.2 (e.injective (hc.trans hei0))
            have hne_l : e v.1.1 ≠ Fin.last (n + 1) := fun hc => v.1.2 (e.injective (hc.trans heh.symm))
            have hlt : (e v.1.1).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1.1).isLt)
              (fun hc => hne_l (Fin.ext hc))
            have hval_ne : (e v.1.1).val ≠ i₀.val := fun hc => hne (Fin.ext hc)
            split_ifs <;> omega⟩
          left_inv := fun a => by
            apply Fin.ext
            simp only [φ, Equiv.coe_fn_mk, e.apply_symm_apply, Fin.val_castSucc]
            by_cases hlt : a.val < i₀.val
            · rw [Fin.succAbove_of_castSucc_lt i₀ a (by exact_mod_cast hlt)]
              simp [hlt]
            · rw [Fin.succAbove_of_le_castSucc i₀ a (by exact_mod_cast (show i₀.val ≤ a.val by omega))]
              simp only [Fin.val_succ, show ¬ (a.val + 1 < i₀.val) by omega, ↓reduceIte, Nat.add_sub_cancel]
          right_inv := fun v => by
            apply Subtype.ext; apply Subtype.ext
            have hne : e v.1.1 ≠ i₀.castSucc := fun hc => v.2 (e.injective (hc.trans hei0))
            have hval_ne : (e v.1.1).val ≠ i₀.val := fun hc => hne (Fin.ext hc)
            have hne_l : e v.1.1 ≠ Fin.last (n + 1) := fun hc => v.1.2 (e.injective (hc.trans heh.symm))
            have hlt_n : (e v.1.1).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e v.1.1).isLt)
              (fun hc => hne_l (Fin.ext hc))
            have hi0_lt : i₀.val < n + 1 := i₀.isLt
            have hidx_lt : (if (e v.1.1).val < i₀.val then (e v.1.1).val else (e v.1.1).val - 1) < n := by
              split_ifs <;> omega
            have hcast : (i₀.succAbove ⟨if (e v.1.1).val < i₀.val then (e v.1.1).val else (e v.1.1).val - 1, hidx_lt⟩).castSucc = e v.1.1 := by
              apply Fin.ext
              by_cases hlt : (e v.1.1).val < i₀.val
              · have hcs : (⟨if (e v.1.1).val < i₀.val then (e v.1.1).val else (e v.1.1).val - 1, hidx_lt⟩ : Fin n).castSucc < i₀ := by
                  change (if _ then _ else _) < i₀.val; simp [hlt]
                rw [Fin.succAbove_of_castSucc_lt i₀ _ hcs]; simp [hlt]
              · have hcs : i₀ ≤ (⟨if (e v.1.1).val < i₀.val then (e v.1.1).val else (e v.1.1).val - 1, hidx_lt⟩ : Fin n).castSucc := by
                  change i₀.val ≤ (if _ then _ else _); simp [hlt]; omega
                rw [Fin.succAbove_of_le_castSucc i₀ _ hcs]; simp [hlt]; omega
            exact (congrArg e.symm hcast).trans (e.symm_apply_apply v.1.1) }
      have hmat_psi : ((L.map (Int.cast : ℤ → ℚ)).submatrix φ φ).submatrix i₀.succAbove i₀.succAbove =
          ((L.submatrix (Subtype.val : {v : {v : V // v ≠ h} // v.1 ≠ t} → {v : V // v ≠ h}) Subtype.val).map
            (Int.cast : ℤ → ℚ)).submatrix ψ ψ := rfl
      rw [hmat_psi, Matrix.det_submatrix_equiv_self]
      exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
    exact_mod_cast hq_eq


private lemma lap_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    G.lapMatrix ℤ a b = if a = b then (G.degree a : ℤ) else if G.Adj a b then -1 else 0 := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : a = b
  · subst h; simp [G.loopless.irrefl]
  · simp [h]; split_ifs <;> norm_num

private structure TermG where
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  G : SimpleGraph V
  h : V
  t : V
  hht : h ≠ t

private instance (T : TermG) : Fintype T.V := T.fintype
private instance (T : TermG) : DecidableEq T.V := T.decEq

private noncomputable def TermG.vec (T : TermG) : Fin 2 → ℤ :=
  ![(treeCount T.G : ℤ), (forestCount T.G T.h T.t : ℤ)]

private noncomputable def TermG.lap (T : TermG) :
    Matrix {v : T.V // v ≠ T.h} {v : T.V // v ≠ T.h} ℤ :=
  (T.G.lapMatrix ℤ).submatrix Subtype.val Subtype.val



private lemma deg_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = (Finset.univ.filter fun y : V => G.Adj x y).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]

private lemma TermG.lap_apply_eq (T : TermG) (a b : {v : T.V // v ≠ T.h}) :
    T.lap a b = if a.1 = b.1 then ((Finset.univ.filter fun y : T.V => T.G.Adj a.1 y).card : ℤ)
                else if T.G.Adj a.1 b.1 then -1 else 0 := by
  dsimp only [TermG.lap, Matrix.submatrix_apply]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h, h, if_neg (T.G.loopless.irrefl _), sub_zero]
    exact_mod_cast deg_eq_card_filter T.G b.1
  · rw [if_neg h, if_neg h, zero_sub]; split_ifs <;> norm_num

private lemma TermG.lap_apply_diag (T : TermG) (a : {v : T.V // v ≠ T.h}) :
    T.lap a a = ((Finset.univ.filter fun y : T.V => T.G.Adj a.1 y).card : ℤ) := by
  rw [T.lap_apply_eq, if_pos rfl]

private lemma TermG.lap_apply_ne (T : TermG) (a b : {v : T.V // v ≠ T.h}) (h : a.1 ≠ b.1) :
    T.lap a b = if T.G.Adj a.1 b.1 then -1 else 0 := by
  rw [T.lap_apply_eq, if_neg h]

private lemma card_filter_dec_eq {α : Type*} [Fintype α] {p : α → Prop}
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ Finset.univ).card = (@Finset.filter α p d₂ Finset.univ).card := by
  have : @Finset.filter α p d₁ Finset.univ = @Finset.filter α p d₂ Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact congrArg Finset.card this

private lemma TermG.lap_apply (T : TermG) (a b : {v : T.V // v ≠ T.h}) :
    T.lap a b = if a.1 = b.1 then (T.G.degree a.1 : ℤ) else if T.G.Adj a.1 b.1 then -1 else 0 := by
  dsimp only [TermG.lap, Matrix.submatrix_apply]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h, h]; simp [T.G.loopless.irrefl]
  · simp [h]; split_ifs <;> norm_num

private lemma TermG.vec_eq_det (T : TermG) :
    T.vec 0 = T.lap.det ∧
    T.vec 1 = (T.lap.submatrix
      (Subtype.val : {v : {v : T.V // v ≠ T.h} // v.1 ≠ T.t} → {v : T.V // v ≠ T.h}) Subtype.val).det :=
  tau_f_of_simpleGraph T.G T.h T.t T.hht


private def baseBlock {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀)) (hN : 2 ≤ N) (hs₀ : 4 ≤ s₀) : TermG where
  V := Fin N ⊕ (Fin (s₀ - 1) ⊕ Unit)
  G := SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl i, .inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .inl i, .inr (.inl k) => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i
    | .inr (.inl k), .inl j => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j
    | .inl i, .inr (.inr _) => (⟨0, by omega⟩ : Fin s₀) ∈ S i
    | .inr (.inr _), .inl j => (⟨0, by omega⟩ : Fin s₀) ∈ S j
    | .inr _, .inr _ => False
  h := Sum.inr (Sum.inr ())
  t := Sum.inl ⟨N - 1, by omega⟩
  hht := Sum.inr_ne_inl

private lemma baseBlock_adj {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀)) (hN : 2 ≤ N) (hs₀ : 4 ≤ s₀)
    (a b : (baseBlock (d := d) S hN hs₀).V) :
    (baseBlock (d := d) S hN hs₀).G.Adj a b ↔
      match a, b with
      | .inl i, .inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .inl i, .inr (.inl k) => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i
      | .inr (.inl k), .inl j => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j
      | .inl i, .inr (.inr _) => (⟨0, by omega⟩ : Fin s₀) ∈ S i
      | .inr (.inr _), .inl j => (⟨0, by omega⟩ : Fin s₀) ∈ S j
      | .inr _, .inr _ => False := by
  simp only [baseBlock, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rcases a with i | (k | ⟨⟩) <;> rcases b with j | (e | ⟨⟩) <;> exact h1
    · rcases a with i | (k | ⟨⟩) <;> rcases b with j | (e | ⟨⟩)
      · exact h2.symm
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
  · intro h1
    rcases a with i | (k | ⟨⟩) <;> rcases b with j | (e | ⟨⟩) <;> refine ⟨?_, Or.inl h1⟩
    · intro heq; have := congrArg Fin.val (Sum.inl.inj heq); omega
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact False.elim h1
    · exact False.elim h1
    · exact Sum.inr_ne_inl
    · exact False.elim h1
    · exact False.elim h1

private lemma baseBlock_lap_eq {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀))
    (hN : 2 ≤ N) (hs₀ : 4 ≤ s₀) (hcard : ∀ i, (S i).card = d) :
    let e : Fin N ⊕ Fin (s₀ - 1) ≃ {v : (baseBlock (d := d) S hN hs₀).V // v ≠ (baseBlock (d := d) S hN hs₀).h} :=
      { toFun := fun
          | .inl i => ⟨Sum.inl i, Sum.inl_ne_inr⟩
          | .inr k => ⟨Sum.inr (Sum.inl k), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩
        invFun := fun v => match hv : v.1 with
          | .inl i => Sum.inl i
          | .inr (.inl k) => Sum.inr k
          | .inr (.inr ()) => absurd hv v.2
        left_inv := fun x => by rcases x with i | k <;> rfl
        right_inv := fun v => by rcases v with ⟨i | (k | ⟨⟩), hv⟩ <;> [rfl; rfl; exact absurd rfl hv] }
    (baseBlock (d := d) S hN hs₀).lap.submatrix e e =
      Matrix.of fun (a b : Fin N ⊕ Fin (s₀ - 1)) =>
        match a, b with
        | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1)
            else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
        | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i then -1 else 0
        | .inr k, .inl j => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j then -1 else 0
        | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).card : ℤ) else 0 := by
  intro e
  ext a b
  rcases a with i | k <;> rcases b with j | c
  · simp only [Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.coe_fn_mk]
    by_cases hij : i = j
    · subst hij
      rw [TermG.lap_apply_diag, if_pos rfl]
      have hcard_eq : (Finset.univ.filter fun y : (baseBlock (d := d) S hN hs₀).V =>
            (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inl i) y).card =
          d + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1) := by
        let B := baseBlock (d := d) S hN hs₀
        have hsum : (Finset.univ.filter fun y : B.V => B.G.Adj (Sum.inl i) y).card =
            ∑ y : Fin N ⊕ (Fin (s₀ - 1) ⊕ Unit), (if B.G.Adj (Sum.inl i) y then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]; rfl
        rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rw [show (∑ x : Unit, if B.G.Adj (Sum.inl i) (Sum.inr (Sum.inr x)) then (1 : ℕ) else 0) =
            if B.G.Adj (Sum.inl i) (Sum.inr (Sum.inr ())) then 1 else 0 from by rw [Fintype.sum_unique]]
        have hhub : ∑ x : Fin (s₀ - 1), (if B.G.Adj (Sum.inl i) (Sum.inr (Sum.inl x)) then (1 : ℕ) else 0) +
            (if B.G.Adj (Sum.inl i) (Sum.inr (Sum.inr ())) then 1 else 0) = d := by
          have htot : ∑ y : Fin s₀, (if y ∈ S i then (1 : ℕ) else 0) = d := by
            rw [← Finset.card_filter]
            have : Finset.univ.filter (fun y : Fin s₀ => y ∈ S i) = S i := by ext y; simp
            rw [this, hcard i]
          let fs : Fin (s₀ - 1) ⊕ Unit ≃ Fin s₀ :=
            { toFun := fun | .inl x => ⟨x.1 + 1, by omega⟩ | .inr () => ⟨0, by omega⟩
              invFun := fun y => if hy : y.1 = 0 then Sum.inr () else Sum.inl ⟨y.1 - 1, by omega⟩
              left_inv := fun x => by rcases x with x | ⟨⟩ <;> simp
              right_inv := fun y => by
                by_cases hy : y.1 = 0
                · simp only [hy, ↓reduceDIte]; exact Fin.ext hy.symm
                · simp only [hy, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega) }
          rw [← htot, ← Equiv.sum_comp fs, Fintype.sum_sum_type]
          rw [show (∑ x : Unit, if fs (Sum.inr x) ∈ S i then (1 : ℕ) else 0) =
              if fs (Sum.inr ()) ∈ S i then 1 else 0 from by rw [Fintype.sum_unique]]
          congr 1
          · exact Finset.sum_congr rfl fun x _ => by
              have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inl i) (Sum.inr (Sum.inl x))
              simp only [B, fs, Equiv.coe_fn_mk, ha]
          · have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inl i) (Sum.inr (Sum.inr ()))
            simp only [B, fs, Equiv.coe_fn_mk, ha]
        have hpath : ∑ x : Fin N, (if B.G.Adj (Sum.inl i) (Sum.inl x) then (1 : ℕ) else 0) =
            (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1) := by
          have hsplit : ∀ x : Fin N, (if B.G.Adj (Sum.inl i) (Sum.inl x) then (1 : ℕ) else 0) =
              (if x.1 + 1 = i.1 then 1 else 0) + (if i.1 + 1 = x.1 then 1 else 0) := by
            intro x
            have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inl i) (Sum.inl x)
            simp only [B, ha]
            by_cases h1 : x.1 + 1 = i.1 <;> by_cases h2 : i.1 + 1 = x.1 <;> simp [h1, h2] <;> omega
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          · by_cases hi0 : i.1 = 0
            · rw [if_pos hi0]; exact Finset.sum_eq_zero fun x _ => if_neg (by omega)
            · rw [if_neg hi0, Finset.sum_eq_single ⟨i.1 - 1, by have := i.isLt; omega⟩]
              · simp [show i.1 - 1 + 1 = i.1 by omega]
              · intro x _ hx; exact if_neg (fun hc => hx (Fin.ext (by dsimp only; omega)))
              · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hiN : i.1 + 1 = N
            · rw [if_pos hiN]; exact Finset.sum_eq_zero fun x _ => if_neg (by have := x.isLt; omega)
            · rw [if_neg hiN, Finset.sum_eq_single ⟨i.1 + 1, by have := i.isLt; omega⟩]
              · simp
              · intro x _ hx; exact if_neg (fun hc => hx (Fin.ext hc.symm))
              · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpath, hhub]; omega
      have hc : ((Finset.univ.filter fun y : (baseBlock (d := d) S hN hs₀).V =>
          (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inl i) y).card : ℤ) =
          (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1) := by
        convert congrArg (Nat.cast (R := ℤ)) hcard_eq using 1
        push_cast; rfl
      exact hc
    · rw [TermG.lap_apply_ne _ _ _ (fun hc => hij (Sum.inl.inj hc)), if_neg hij]
      have ha : (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inl i) (Sum.inl j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :=
        baseBlock_adj (d := d) S hN hs₀ (Sum.inl i) (Sum.inl j)
      simp only [ha]
  · simp only [Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.coe_fn_mk]
    rw [TermG.lap_apply_ne _ _ _ Sum.inl_ne_inr]
    have ha : (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inl i) (Sum.inr (Sum.inl c)) ↔ (⟨c.1 + 1, by omega⟩ : Fin s₀) ∈ S i :=
      baseBlock_adj (d := d) S hN hs₀ (Sum.inl i) (Sum.inr (Sum.inl c))
    simp only [ha]
  · simp only [Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.coe_fn_mk]
    rw [TermG.lap_apply_ne _ _ _ Sum.inr_ne_inl]
    have ha : (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inr (Sum.inl k)) (Sum.inl j) ↔ (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j :=
      baseBlock_adj (d := d) S hN hs₀ (Sum.inr (Sum.inl k)) (Sum.inl j)
    simp only [ha]
  · simp only [Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.coe_fn_mk]
    by_cases hkc : k = c
    · subst hkc
      rw [TermG.lap_apply_diag, if_pos rfl]
      have hflt : (Finset.univ.filter fun y : Fin N ⊕ (Fin (s₀ - 1) ⊕ Unit) =>
            (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inr (Sum.inl k)) y) =
          (Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).image Sum.inl := by
        ext y; rcases y with i | (x | ⟨⟩)
        · have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inr (Sum.inl k)) (Sum.inl i); simp [ha]
        · have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl x)); simp [ha]
        · have ha := baseBlock_adj (d := d) S hN hs₀ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ())); simp [ha]
      have hc := (congrArg Finset.card hflt).trans (Finset.card_image_of_injective _ Sum.inl_injective)
      have hc' : (Finset.univ.filter fun y : (baseBlock (d := d) S hN hs₀).V =>
          (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inr (Sum.inl k)) y).card =
          (Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).card := by
        rw [← hc]; exact card_filter_dec_eq _ _
      exact_mod_cast hc'
    · rw [TermG.lap_apply_ne _ _ _ (fun hc => hkc (Sum.inl.inj (Sum.inr.inj hc))), if_neg hkc]
      have ha : (baseBlock (d := d) S hN hs₀).G.Adj (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl c)) ↔ False :=
        baseBlock_adj (d := d) S hN hs₀ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl c))
      simp only [ha, ↓reduceIte]

private def glueG (T₁ T₂ : TermG) (t₂L : T₂.V) (ht₂L : t₂L ≠ T₂.h) (hLR : t₂L ≠ T₂.t) : TermG where
  V := {v : T₁.V // v ≠ T₁.h} ⊕ ({v : T₂.V // v ≠ T₂.h} ⊕ Unit)
  G := SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl x, .inl y => T₁.G.Adj x.1 y.1
    | .inl x, .inr (.inr _) => T₁.G.Adj x.1 T₁.h
    | .inr (.inr _), .inl y => T₁.G.Adj T₁.h y.1
    | .inr (.inl x), .inr (.inl y) => T₂.G.Adj x.1 y.1
    | .inr (.inl x), .inr (.inr _) => T₂.G.Adj x.1 T₂.h
    | .inr (.inr _), .inr (.inl y) => T₂.G.Adj T₂.h y.1
    | .inl x, .inr (.inl y) => x.1 = T₁.t ∧ y.1 = t₂L
    | .inr (.inl x), .inl y => x.1 = t₂L ∧ y.1 = T₁.t
    | .inr (.inr _), .inr (.inr _) => False
  h := Sum.inr (Sum.inr ())
  t := Sum.inr (Sum.inl ⟨T₂.t, T₂.hht.symm⟩)
  hht := fun hc => Sum.inl_ne_inr (Sum.inr.inj hc).symm

private lemma glueG_adj (T₁ T₂ : TermG) (t₂L : T₂.V) (ht₂L : t₂L ≠ T₂.h) (hLR : t₂L ≠ T₂.t)
    (a b : (glueG T₁ T₂ t₂L ht₂L hLR).V) :
    (glueG T₁ T₂ t₂L ht₂L hLR).G.Adj a b ↔
      match a, b with
      | .inl x, .inl y => T₁.G.Adj x.1 y.1
      | .inl x, .inr (.inr _) => T₁.G.Adj x.1 T₁.h
      | .inr (.inr _), .inl y => T₁.G.Adj T₁.h y.1
      | .inr (.inl x), .inr (.inl y) => T₂.G.Adj x.1 y.1
      | .inr (.inl x), .inr (.inr _) => T₂.G.Adj x.1 T₂.h
      | .inr (.inr _), .inr (.inl y) => T₂.G.Adj T₂.h y.1
      | .inl x, .inr (.inl y) => x.1 = T₁.t ∧ y.1 = t₂L
      | .inr (.inl x), .inl y => x.1 = t₂L ∧ y.1 = T₁.t
      | .inr (.inr _), .inr (.inr _) => False := by
  simp only [glueG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rcases a with x | (x | ⟨⟩) <;> rcases b with y | (y | ⟨⟩) <;> exact h1
    · rcases a with x | (x | ⟨⟩) <;> rcases b with y | (y | ⟨⟩)
      · exact h2.symm
      · exact ⟨h2.2, h2.1⟩
      · exact h2.symm
      · exact ⟨h2.2, h2.1⟩
      · exact h2.symm
      · exact h2.symm
      · exact h2.symm
      · exact h2.symm
      · exact h2
  · intro h1
    rcases a with x | (x | ⟨⟩) <;> rcases b with y | (y | ⟨⟩) <;> refine ⟨?_, Or.inl h1⟩
    · exact fun hc => T₁.G.loopless.irrefl x.1 (by have hx : x = y := Sum.inl.inj hc; rw [← hx] at h1; exact h1)
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact fun hc => T₂.G.loopless.irrefl x.1 (by have hx : x = y := Sum.inl.inj (Sum.inr.inj hc); rw [← hx] at h1; exact h1)
    · exact fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)
    · exact Sum.inr_ne_inl
    · exact fun hc => Sum.inr_ne_inl (Sum.inr.inj hc)
    · exact False.elim h1

private lemma glueG_lap_eq (T₁ T₂ : TermG) (t₂L : T₂.V) (ht₂L : t₂L ≠ T₂.h) (hLR : t₂L ≠ T₂.t) :
    let V₁ := {v : T₁.V // v ≠ T₁.h}
    let V₂ := {v : T₂.V // v ≠ T₂.h}
    let G := glueG T₁ T₂ t₂L ht₂L hLR
    let e : V₁ ⊕ V₂ ≃ {v : G.V // v ≠ G.h} :=
      { toFun := fun
          | .inl x => ⟨Sum.inl x, Sum.inl_ne_inr⟩
          | .inr y => ⟨Sum.inr (Sum.inl y), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩
        invFun := fun v => match hv : v.1 with
          | .inl x => Sum.inl x
          | .inr (.inl y) => Sum.inr y
          | .inr (.inr ()) => absurd hv v.2
        left_inv := fun x => by rcases x with x | y <;> rfl
        right_inv := fun v => by rcases v with ⟨x | (y | ⟨⟩), hv⟩ <;> [rfl; rfl; exact absurd rfl hv] }
    let t₁' : V₁ := ⟨T₁.t, T₁.hht.symm⟩
    let t₂' : V₂ := ⟨t₂L, ht₂L⟩
    G.lap.submatrix e e =
      Matrix.fromBlocks (T₁.lap + Matrix.single t₁' t₁' 1)
        (Matrix.of fun i j => if i = t₁' ∧ j = t₂' then -1 else 0)
        (Matrix.of fun i j => if i = t₂' ∧ j = t₁' then -1 else 0)
        (T₂.lap + Matrix.single t₂' t₂' 1) := by
  intro V₁ V₂ G e t₁' t₂'
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.single_apply, e, Equiv.coe_fn_mk]
    by_cases hij : i = j
    · subst hij
      rw [TermG.lap_apply_diag, TermG.lap_apply_diag]
      have hcard_eq : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inl i) y).card =
          (Finset.univ.filter fun y : T₁.V => T₁.G.Adj i.1 y).card + if i = t₁' then 1 else 0 := by
        have hsumG : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inl i) y).card =
            ∑ y : V₁ ⊕ (V₂ ⊕ Unit), (if G.G.Adj (Sum.inl i) y then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
        have hsum1 : (Finset.univ.filter fun y : T₁.V => T₁.G.Adj i.1 y).card =
            ∑ y : T₁.V, (if T₁.G.Adj i.1 y then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]
        rw [hsumG, hsum1, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rw [show (∑ x : Unit, if G.G.Adj (Sum.inl i) (Sum.inr (Sum.inr x)) then (1 : ℕ) else 0) =
            if G.G.Adj (Sum.inl i) (Sum.inr (Sum.inr ())) then 1 else 0 from by rw [Fintype.sum_unique]]
        have hdeg1 : ∑ x : V₁, (if G.G.Adj (Sum.inl i) (Sum.inl x) then (1 : ℕ) else 0) +
            (if G.G.Adj (Sum.inl i) (Sum.inr (Sum.inr ())) then 1 else 0) =
            ∑ x : T₁.V, (if T₁.G.Adj i.1 x then 1 else 0) := by
          let f1 : V₁ ⊕ Unit ≃ T₁.V :=
            { toFun := fun | .inl x => x.1 | .inr () => T₁.h
              invFun := fun x => if hx : x = T₁.h then Sum.inr () else Sum.inl ⟨x, hx⟩
              left_inv := fun x => by cases x with | inl x => simp [x.2] | inr _ => simp
              right_inv := fun x => by by_cases hx : x = T₁.h <;> simp only [hx, ↓reduceDIte] }
          rw [← Equiv.sum_comp f1, Fintype.sum_sum_type]
          rw [show (∑ x : Unit, if T₁.G.Adj i.1 (f1 (Sum.inr x)) then (1 : ℕ) else 0) =
              if T₁.G.Adj i.1 (f1 (Sum.inr ())) then 1 else 0 from by rw [Fintype.sum_unique]]
          congr 1
          · exact Finset.sum_congr rfl fun x _ => by
              have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl i) (Sum.inl x)
              simp only [G, f1, Equiv.coe_fn_mk, ha]
          · have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl i) (Sum.inr (Sum.inr ()))
            simp only [G, f1, Equiv.coe_fn_mk, ha]
        have hbridge : ∑ y : V₂, (if G.G.Adj (Sum.inl i) (Sum.inr (Sum.inl y)) then (1 : ℕ) else 0) =
            if i = t₁' then 1 else 0 := by
          by_cases hit : i = t₁'
          · subst hit
            rw [if_pos rfl, Finset.sum_eq_single t₂']
            · have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl t₁') (Sum.inr (Sum.inl t₂'))
              simp [G, ha, t₁', t₂']
            · intro y _ hy
              have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl t₁') (Sum.inr (Sum.inl y))
              simp [G, ha, t₁', t₂', show y.1 ≠ t₂L from fun hc => hy (Subtype.ext hc)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hit]
            refine Finset.sum_eq_zero fun y _ => ?_
            have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl i) (Sum.inr (Sum.inl y))
            simp [G, ha, show i.1 ≠ T₁.t from fun hc => hit (Subtype.ext hc)]
        rw [hbridge, ← hdeg1]; omega
      by_cases hit : i = t₁'
      · subst hit; simp only [↓reduceIte, and_self] at hcard_eq ⊢
        have hc' : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inl t₁') y).card =
            (Finset.univ.filter fun y : T₁.V => T₁.G.Adj t₁'.1 y).card + 1 := hcard_eq
        exact_mod_cast hc'
      · simp only [if_neg hit, add_zero, show ¬(t₁' = i ∧ t₁' = i) from fun h => hit h.1.symm] at hcard_eq ⊢
        exact_mod_cast hcard_eq
    · have hnt : ¬ (t₁' = i ∧ t₁' = j) := fun ⟨a, b⟩ => hij (a.symm.trans b)
      rw [TermG.lap_apply_ne _ _ _ (fun hc => hij (Sum.inl.inj hc)),
          TermG.lap_apply_ne _ _ _ (fun hc => hij (Subtype.ext hc)),
          if_neg hnt, add_zero]
      have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl i) (Sum.inl j)
      simp only [G, ha]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, e, Equiv.coe_fn_mk]
    rw [TermG.lap_apply_ne _ _ _ Sum.inl_ne_inr]
    have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inl i) (Sum.inr (Sum.inl j))
    simp only [G, ha]
    by_cases h : i = t₁' ∧ j = t₂'
    · have h' : i.1 = T₁.t ∧ j.1 = t₂L := ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
      rw [if_pos h', if_pos h]
    · have h' : ¬ (i.1 = T₁.t ∧ j.1 = t₂L) := fun ⟨a, b⟩ => h ⟨Subtype.ext a, Subtype.ext b⟩
      rw [if_neg h', if_neg h]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, e, Equiv.coe_fn_mk]
    rw [TermG.lap_apply_ne _ _ _ Sum.inr_ne_inl]
    have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl i)) (Sum.inl j)
    simp only [G, ha]
    by_cases h : i = t₂' ∧ j = t₁'
    · have h' : i.1 = t₂L ∧ j.1 = T₁.t := ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
      rw [if_pos h', if_pos h]
    · have h' : ¬ (i.1 = t₂L ∧ j.1 = T₁.t) := fun ⟨a, b⟩ => h ⟨Subtype.ext a, Subtype.ext b⟩
      rw [if_neg h', if_neg h]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.single_apply, e, Equiv.coe_fn_mk]
    by_cases hij : i = j
    · subst hij
      rw [TermG.lap_apply_diag, TermG.lap_apply_diag]
      have hcard_eq : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inr (Sum.inl i)) y).card =
          (Finset.univ.filter fun y : T₂.V => T₂.G.Adj i.1 y).card + if i = t₂' then 1 else 0 := by
        have hsumG : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inr (Sum.inl i)) y).card =
            ∑ y : V₁ ⊕ (V₂ ⊕ Unit), (if G.G.Adj (Sum.inr (Sum.inl i)) y then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
        have hsum2 : (Finset.univ.filter fun y : T₂.V => T₂.G.Adj i.1 y).card =
            ∑ y : T₂.V, (if T₂.G.Adj i.1 y then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]
        rw [hsumG, hsum2, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rw [show (∑ x : Unit, if G.G.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr x)) then (1 : ℕ) else 0) =
            if G.G.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) then 1 else 0 from by rw [Fintype.sum_unique]]
        have hdeg2 : ∑ y : V₂, (if G.G.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl y)) then (1 : ℕ) else 0) +
            (if G.G.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) then 1 else 0) =
            ∑ y : T₂.V, (if T₂.G.Adj i.1 y then 1 else 0) := by
          let f2 : V₂ ⊕ Unit ≃ T₂.V :=
            { toFun := fun | .inl y => y.1 | .inr () => T₂.h
              invFun := fun y => if hy : y = T₂.h then Sum.inr () else Sum.inl ⟨y, hy⟩
              left_inv := fun y => by cases y with | inl y => simp [y.2] | inr _ => simp
              right_inv := fun y => by by_cases hy : y = T₂.h <;> simp only [hy, ↓reduceDIte] }
          rw [← Equiv.sum_comp f2, Fintype.sum_sum_type]
          rw [show (∑ x : Unit, if T₂.G.Adj i.1 (f2 (Sum.inr x)) then (1 : ℕ) else 0) =
              if T₂.G.Adj i.1 (f2 (Sum.inr ())) then 1 else 0 from by rw [Fintype.sum_unique]]
          congr 1
          · exact Finset.sum_congr rfl fun y _ => by
              have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl y))
              simp only [G, f2, Equiv.coe_fn_mk, ha]
          · have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ()))
            simp only [G, f2, Equiv.coe_fn_mk, ha]
        have hbridge : ∑ x : V₁, (if G.G.Adj (Sum.inr (Sum.inl i)) (Sum.inl x) then (1 : ℕ) else 0) =
            if i = t₂' then 1 else 0 := by
          by_cases hit : i = t₂'
          · subst hit
            rw [if_pos rfl, Finset.sum_eq_single t₁']
            · have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl t₂')) (Sum.inl t₁')
              simp [G, ha, t₁', t₂']
            · intro x _ hx
              have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl t₂')) (Sum.inl x)
              simp [G, ha, t₁', t₂', show x.1 ≠ T₁.t from fun hc => hx (Subtype.ext hc)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hit]
            refine Finset.sum_eq_zero fun x _ => ?_
            have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl i)) (Sum.inl x)
            simp [G, ha, show i.1 ≠ t₂L from fun hc => hit (Subtype.ext hc)]
        rw [hbridge, ← hdeg2]; omega
      by_cases hit : i = t₂'
      · subst hit; simp only [↓reduceIte, and_self] at hcard_eq ⊢
        have hc' : (Finset.univ.filter fun y : G.V => G.G.Adj (Sum.inr (Sum.inl t₂')) y).card =
            (Finset.univ.filter fun y : T₂.V => T₂.G.Adj t₂'.1 y).card + 1 := hcard_eq
        exact_mod_cast hc'
      · simp only [if_neg hit, add_zero, show ¬(t₂' = i ∧ t₂' = i) from fun h => hit h.1.symm] at hcard_eq ⊢
        exact_mod_cast hcard_eq
    · have hnt : ¬ (t₂' = i ∧ t₂' = j) := fun ⟨a, b⟩ => hij (a.symm.trans b)
      rw [TermG.lap_apply_ne _ _ _ (fun hc => hij (Sum.inl.inj (Sum.inr.inj hc))),
          TermG.lap_apply_ne _ _ _ (fun hc => hij (Subtype.ext hc)),
          if_neg hnt, add_zero]
      have ha := glueG_adj T₁ T₂ t₂L ht₂L hLR (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      simp only [G, ha]

private lemma transport_to_fin (T : TermG) (k : ℕ) (hk : Fintype.card T.V = k) :
    ∃ (G : SimpleGraph (Fin k)) (h t : Fin k), h ≠ t ∧
      (numSpanningTrees G : ℤ) = T.vec 0 ∧
      ({E : Set (Sym2 (Fin k)) | E ⊆ G.edgeSet ∧ s(h, t) ∉ E ∧ (SimpleGraph.fromEdgeSet (insert s(h, t) E)).IsTree}.ncard : ℤ) = T.vec 1 := by
  let e : T.V ≃ Fin k := Fintype.equivFinOfCardEq hk
  let G : SimpleGraph (Fin k) := T.G.map e.toEmbedding
  have hG_edge : ∀ s, s ∈ G.edgeSet ↔ Sym2.map e.symm s ∈ T.G.edgeSet := by
    intro s; induction s using Sym2.ind with | _ a b =>
      simp only [G, SimpleGraph.mem_edgeSet, Sym2.map_mk, SimpleGraph.map_adj, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, x, y, hxy, rfl, rfl⟩; simpa using hxy
      · intro hxy
        exact ⟨fun hc => T.G.loopless.irrefl _ (by rwa [hc] at hxy),
          e.symm a, e.symm b, hxy, e.apply_symm_apply a, e.apply_symm_apply b⟩
  have htree_map : ∀ E : Set (Sym2 T.V),
      (SimpleGraph.fromEdgeSet (Sym2.map e '' E)).IsTree ↔ (SimpleGraph.fromEdgeSet E).IsTree := by
    intro E
    let iso : SimpleGraph.fromEdgeSet E ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' E) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image, Sym2.map_mk]
          constructor
          · rintro ⟨⟨s, hs, hse⟩, hne⟩
            have : s = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hse)
            exact ⟨this ▸ hs, fun hab => hne (by simp [hab])⟩
          · rintro ⟨hab, hne⟩; exact ⟨⟨s(a, b), hab, rfl⟩, fun heq => hne (e.injective heq)⟩ }
    exact ⟨fun h => iso.symm.isTree_iff.mp h, fun h => iso.isTree_iff.mp h⟩
  have hinv : ∀ E' : Set (Sym2 (Fin k)), Sym2.map e '' (Sym2.map e.symm '' E') = E' := by
    intro E'; ext s; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hu
    · intro hs; exact ⟨Sym2.map e.symm s, ⟨s, hs, rfl⟩, by simp [Sym2.map_map]⟩
  have hinj : ∀ S : Set (Set (Sym2 T.V)), Set.InjOn (fun E : Set (Sym2 T.V) => Sym2.map e '' E) S :=
    fun _ _ _ _ _ heq => Set.image_injective.mpr (Sym2.map.injective e.injective) heq
  refine ⟨G, e T.h, e T.t, e.injective.ne T.hht, ?_, ?_⟩
  · have heq : treeCount T.G = numSpanningTrees G := by
      unfold treeCount numSpanningTrees
      have himg : (fun E : Set (Sym2 T.V) => Sym2.map e '' E) ''
          {E | E ⊆ T.G.edgeSet ∧ (SimpleGraph.fromEdgeSet E).IsTree} =
          {E' | E' ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet E').IsTree} := by
        ext E'; simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · rintro ⟨E, ⟨hEsub, hEtr⟩, rfl⟩
          exact ⟨by rintro _ ⟨s, hs, rfl⟩; rw [hG_edge]; simpa [Sym2.map_map] using hEsub hs, (htree_map E).mpr hEtr⟩
        · rintro ⟨hEsub, hEtr⟩
          exact ⟨Sym2.map e.symm '' E', ⟨by rintro _ ⟨s, hs, rfl⟩; exact (hG_edge s).mp (hEsub hs),
            (htree_map _).mp (by rwa [hinv E'])⟩, hinv E'⟩
      rw [← himg, (hinj _).ncard_image]
    simp [TermG.vec, heq]
  · have he_edge : Sym2.map e s(T.h, T.t) = s(e T.h, e T.t) := rfl
    have heq : forestCount T.G T.h T.t = forestCount G (e T.h) (e T.t) := by
      unfold forestCount
      have himg : (fun E : Set (Sym2 T.V) => Sym2.map e '' E) ''
          {E | E ⊆ T.G.edgeSet ∧ s(T.h, T.t) ∉ E ∧ (SimpleGraph.fromEdgeSet (insert s(T.h, T.t) E)).IsTree} =
          {E' | E' ⊆ G.edgeSet ∧ s(e T.h, e T.t) ∉ E' ∧ (SimpleGraph.fromEdgeSet (insert s(e T.h, e T.t) E')).IsTree} := by
        ext E'; simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · rintro ⟨E, ⟨hEsub, hnot, hEtr⟩, rfl⟩
          refine ⟨by rintro _ ⟨s, hs, rfl⟩; rw [hG_edge]; simpa [Sym2.map_map] using hEsub hs, ?_, ?_⟩
          · rintro ⟨s, hs, hse⟩
            exact hnot (Sym2.map.injective e.injective (hse.trans he_edge.symm) ▸ hs)
          · rw [← he_edge, ← Set.image_insert_eq]; exact (htree_map _).mpr hEtr
        · rintro ⟨hEsub, hnot, hEtr⟩
          refine ⟨Sym2.map e.symm '' E', ⟨by rintro _ ⟨s, hs, rfl⟩; exact (hG_edge s).mp (hEsub hs), ?_, ?_⟩, hinv E'⟩
          · rintro ⟨s, hs, hse⟩
            have : s = s(e T.h, e T.t) := by
              have := congrArg (Sym2.map e) hse; simpa [Sym2.map_map, he_edge] using this
            exact hnot (this ▸ hs)
          · rw [← htree_map, Set.image_insert_eq, he_edge, hinv E']; exact hEtr
      rw [← himg, (hinj _).ncard_image]
    change (forestCount G (e T.h) (e T.t) : ℤ) = (forestCount T.G T.h T.t : ℤ); rw [heq]

private lemma baseBlock_minors {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀))
    (hN : 2 ≤ N) (hs₀ : 4 ≤ s₀) (hcd : ∀ i, (S i).card = d) :
    let B := baseBlock (d := d) S hN hs₀
    let M := Matrix.of fun (a b : Fin N ⊕ Fin (s₀ - 1)) =>
      match a, b with
      | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
      | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i then -1 else 0
      | .inr k, .inl j => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j then -1 else 0
      | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).card : ℤ) else 0
    B.lap.det = (M.submatrix (Sum.map (fun x : Fin (N - 0 - 0) => ⟨x.1 + 0, by omega⟩) id)
      (Sum.map (fun x : Fin (N - 0 - 0) => ⟨x.1 + 0, by omega⟩) id)).det ∧
    (B.lap.submatrix (Subtype.val : {v : {v : B.V // v ≠ B.h} // v.1 ≠ B.t} → _) Subtype.val).det =
      (M.submatrix (Sum.map (fun x : Fin (N - 0 - 1) => ⟨x.1 + 0, by omega⟩) id)
      (Sum.map (fun x : Fin (N - 0 - 1) => ⟨x.1 + 0, by omega⟩) id)).det ∧
    (B.lap.submatrix (Subtype.val : {v : {v : B.V // v ≠ B.h} // v.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).det =
      (M.submatrix (Sum.map (fun x : Fin (N - 1 - 0) => ⟨x.1 + 1, by omega⟩) id)
      (Sum.map (fun x : Fin (N - 1 - 0) => ⟨x.1 + 1, by omega⟩) id)).det ∧
    ((B.lap.submatrix (Subtype.val : {v : {v : B.V // v ≠ B.h} // v.1 ≠ B.t} → _) Subtype.val).submatrix
      (Subtype.val : {v : {v : {v : B.V // v ≠ B.h} // v.1 ≠ B.t} // v.1.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).det =
      (M.submatrix (Sum.map (fun x : Fin (N - 1 - 1) => ⟨x.1 + 1, by omega⟩) id)
      (Sum.map (fun x : Fin (N - 1 - 1) => ⟨x.1 + 1, by omega⟩) id)).det := by
  intro B M
  have hM := baseBlock_lap_eq (d := d) S hN hs₀ hcd
  let eB : Fin N ⊕ Fin (s₀ - 1) ≃ {v : B.V // v ≠ B.h} :=
    { toFun := fun
        | .inl i => ⟨Sum.inl i, Sum.inl_ne_inr⟩
        | .inr k => ⟨Sum.inr (Sum.inl k), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩
      invFun := fun v => match hv : v.1 with
        | .inl i => Sum.inl i
        | .inr (.inl k) => Sum.inr k
        | .inr (.inr ()) => absurd hv v.2
      left_inv := fun x => by rcases x with i | k <;> rfl
      right_inv := fun v => by rcases v with ⟨i | (k | ⟨⟩), hv⟩ <;> [rfl; rfl; exact absurd rfl hv] }
  have hMB : B.lap.submatrix eB eB = M := hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · let f0 : Fin (N - 0 - 0) ⊕ Fin (s₀ - 1) ≃ Fin N ⊕ Fin (s₀ - 1) :=
      Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)
    rw [← Matrix.det_submatrix_equiv_self eB B.lap, hMB, ← Matrix.det_submatrix_equiv_self f0 M]
    rfl
  · let f01 : Fin (N - 0 - 1) ⊕ Fin (s₀ - 1) ≃ {v : {v : B.V // v ≠ B.h} // v.1 ≠ B.t} :=
      { toFun := fun
          | .inl x => ⟨eB (Sum.inl ⟨x.1, by omega⟩), fun hc => by
              have := congrArg Fin.val (Sum.inl.inj hc); dsimp [B, baseBlock] at this; omega⟩
          | .inr k => ⟨eB (Sum.inr k), fun hc => Sum.inl_ne_inr hc.symm⟩
        invFun := fun v => match hv : v.1.1 with
          | .inl i => Sum.inl ⟨i.1, Nat.lt_of_le_of_ne (by omega) (fun hc => v.2 (by
              simp only [hv, B, baseBlock]; congr 1; exact Fin.ext hc))⟩
          | .inr (.inl k) => Sum.inr k
          | .inr (.inr ()) => absurd hv v.1.2
        left_inv := fun x => by rcases x with x | k <;> rfl
        right_inv := fun v => by rcases v with ⟨⟨i | (k | ⟨⟩), hv1⟩, hv2⟩ <;> [rfl; rfl; exact absurd rfl hv1] }
    rw [← Matrix.det_submatrix_equiv_self f01 _]
    congr 1; ext x y
    rcases x with i | k <;> rcases y with j | c <;>
      exact congrFun (congrFun hMB _) _
  · let f10 : Fin (N - 1 - 0) ⊕ Fin (s₀ - 1) ≃ {v : {v : B.V // v ≠ B.h} // v.1 ≠ Sum.inl ⟨0, by omega⟩} :=
      { toFun := fun
          | .inl x => ⟨eB (Sum.inl ⟨x.1 + 1, by omega⟩), fun hc => by
              have hv : x.1 + 1 = 0 := congrArg Fin.val (Sum.inl.inj hc); omega⟩
          | .inr k => ⟨eB (Sum.inr k), fun hc => Sum.inl_ne_inr hc.symm⟩
        invFun := fun v => match hv : v.1.1 with
          | .inl i => Sum.inl ⟨i.1 - 1, by
              have : i.1 ≠ 0 := fun hc => v.2 (by simp only [hv]; congr 1; exact Fin.ext hc)
              omega⟩
          | .inr (.inl k) => Sum.inr k
          | .inr (.inr ()) => absurd hv v.1.2
        left_inv := fun x => by rcases x with x | k <;> [exact congrArg Sum.inl (Fin.ext (by simp)); rfl]
        right_inv := fun v => by
          rcases v with ⟨⟨i | (k | ⟨⟩), hv1⟩, hv2⟩
          · have hi0 : i.1 ≠ 0 := fun hc => hv2 (congrArg Sum.inl (Fin.ext hc))
            exact Subtype.ext (Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp [eB]; omega))))
          · rfl
          · exact absurd rfl hv1 }
    rw [← Matrix.det_submatrix_equiv_self f10 _]
    congr 1; ext x y
    rcases x with i | k <;> rcases y with j | c <;>
      exact congrFun (congrFun hMB _) _
  · let f11 : Fin (N - 1 - 1) ⊕ Fin (s₀ - 1) ≃
        {v : {v : {v : B.V // v ≠ B.h} // v.1 ≠ B.t} // v.1.1 ≠ Sum.inl ⟨0, by omega⟩} :=
      { toFun := fun
          | .inl x => ⟨⟨eB (Sum.inl ⟨x.1 + 1, by omega⟩), fun hc => by
              have hv := congrArg Fin.val (Sum.inl.inj hc); dsimp [B, baseBlock] at hv; omega⟩, fun hc => by
              have hv : x.1 + 1 = 0 := congrArg Fin.val (Sum.inl.inj hc); omega⟩
          | .inr k => ⟨⟨eB (Sum.inr k), fun hc => Sum.inl_ne_inr hc.symm⟩, fun hc => Sum.inl_ne_inr hc.symm⟩
        invFun := fun v => match hv : v.1.1.1 with
          | .inl i => Sum.inl ⟨i.1 - 1, by
              have h0 : i.1 ≠ 0 := fun hc => v.2 (by simp only [hv]; congr 1; exact Fin.ext hc)
              have hN1 : i.1 ≠ N - 1 := fun hc => v.1.2 (by simp only [hv, B, baseBlock]; congr 1; exact Fin.ext hc)
              omega⟩
          | .inr (.inl k) => Sum.inr k
          | .inr (.inr ()) => absurd hv v.1.1.2
        left_inv := fun x => by rcases x with x | k <;> [exact congrArg Sum.inl (Fin.ext (by simp)); rfl]
        right_inv := fun v => by
          rcases v with ⟨⟨⟨i | (k | ⟨⟩), hv1⟩, hv2⟩, hv3⟩
          · have hi0 : i.1 ≠ 0 := fun hc => hv3 (congrArg Sum.inl (Fin.ext hc))
            exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp [eB]; omega)))))
          · rfl
          · exact absurd rfl hv1 }
    rw [← Matrix.det_submatrix_equiv_self f11 _]
    congr 1; ext x y
    rcases x with i | k <;> rcases y with j | c <;>
      exact congrFun (congrFun hMB _) _

end R9Realization

end OMA.R11H1R1H3Proof

open OMA.R11H1R1H3Proof in
private def R9_minor {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀))
    (hs₀ : 4 ≤ s₀) (a b : ℕ) (hab : a + b ≤ N) : ℤ :=
  let g i (k : Fin (s₀ - 1)) := (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i
  let M : Matrix (Fin N ⊕ Fin (s₀ - 1)) _ ℤ := .of fun
    | .inl i, .inl j => if i = j then d + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
    | .inl i, .inr k => if g i k then -1 else 0
    | .inr k, .inl j => if g j k then -1 else 0
    | .inr k, .inr e => if k = e then (Finset.univ.filter (g · k)).card else 0
  (M.submatrix (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)
    (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)).det

open OMA.R11H1R1H3Proof in
private lemma baseBlock_minor_eq_R9 {N d s₀ : ℕ} (S : Fin N → Finset (Fin s₀))
    (hN : 2 ≤ N) (hs₀ : 4 ≤ s₀) (a b : ℕ) (hab : a + b ≤ N)
    (M_cl : Matrix (Fin N ⊕ Fin (s₀ - 1)) (Fin N ⊕ Fin (s₀ - 1)) ℤ)
    (hM_cl : ∀ x y, M_cl x y = match x, y with
      | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
      | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i then -1 else 0
      | .inr k, .inl j => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S j then -1 else 0
      | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).card : ℤ) else 0) :
    (M_cl.submatrix (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)
      (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)).det =
    R9_minor (d := d) S hs₀ a b hab := by
  dsimp only [R9_minor]
  congr 1; ext u v
  simp only [Matrix.submatrix_apply, hM_cl, Matrix.of_apply]

section R11H1R1H3Comp

open SimpleGraph Finset Matrix OMA.R11H1R1H3Proof

private def add01Sub (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := .of fun i j =>
  if i = (0 : Fin (k + 2)) ∧ j = (1 : Fin (k + 2)) then 1 else if i = j then 1 else 0

private lemma add01Sub_det (k : ℕ) : (add01Sub k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [add01Sub]
  · intro i j hji
    have hji' : j < i := hji
    have hne : ¬ (i = (0 : Fin (k + 2)) ∧ j = 1) := fun ⟨hi, _⟩ => by
      subst hi; exact absurd hji' (Fin.not_lt_zero _)
    have hij : i ≠ j := ne_of_gt hji'
    simp only [add01Sub, Matrix.of_apply, if_neg hne, if_neg hij]

private lemma add01Sub_mul_apply {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (i j : Fin (k + 2)) :
    (add01Sub k * M) i j = if i = 0 then M 0 j + M 1 j else M i j := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  simp only [Matrix.mul_apply, add01Sub, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 2)))]
    have hm1 : (1 : Fin (k + 2)) ∈ univ.erase (0 : Fin (k + 2)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hz : ∑ x ∈ (univ.erase (0 : Fin (k + 2))).erase 1,
        (if (0 : Fin (k + 2)) = 0 ∧ x = 1 then (1 : ℤ) else if (0 : Fin (k + 2)) = x then 1 else 0) * M x j = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]
    rw [hz, add_zero]; simp [h01]
  · rw [if_neg hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz : ∑ x ∈ univ.erase i,
        (if i = (0 : Fin (k + 2)) ∧ x = 1 then (1 : ℤ) else if i = x then 1 else 0) * M x j = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hi, (Finset.mem_erase.mp hx).1.symm]
    rw [hz, add_zero]; simp [hi]

private lemma mul_add01SubT_apply {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (i j : Fin (k + 2)) :
    (M * (add01Sub k).transpose) i j = if j = 0 then M i 0 + M i 1 else M i j := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, add01Sub, Matrix.of_apply]
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 2)))]
    have hm1 : (1 : Fin (k + 2)) ∈ univ.erase (0 : Fin (k + 2)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hz : ∑ x ∈ (univ.erase (0 : Fin (k + 2))).erase 1,
        M i x * (if (0 : Fin (k + 2)) = 0 ∧ x = 1 then (1 : ℤ) else if (0 : Fin (k + 2)) = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]
    rw [hz, add_zero]; simp [h01]
  · rw [if_neg hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hz : ∑ x ∈ univ.erase j,
        M i x * (if j = (0 : Fin (k + 2)) ∧ x = 1 then (1 : ℤ) else if j = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hj, (Finset.mem_erase.mp hx).1.symm]
    rw [hz, add_zero]; simp [hj]

private lemma add01Sub_conj_apply {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (i j : Fin (k + 2)) :
    (add01Sub k * M * (add01Sub k).transpose) i j =
      if i = 0 then (if j = 0 then M 0 0 + M 0 1 + (M 1 0 + M 1 1) else M 0 j + M 1 j)
      else (if j = 0 then M i 0 + M i 1 else M i j) := by
  rw [mul_add01SubT_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp only [↓reduceIte, add01Sub_mul_apply]; ring
  · subst hi; simp only [↓reduceIte, hj, add01Sub_mul_apply]
  · subst hj; simp only [hi, ↓reduceIte, add01Sub_mul_apply]
  · simp only [hi, hj, ↓reduceIte, add01Sub_mul_apply]

private lemma det_drop_zero_eq_drop_last {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j : Fin (k + 1), M i j = 0) :
    (M.submatrix (fun i : Fin k => i.succ) (fun j : Fin k => j.succ)).det =
    (M.submatrix (fun i : Fin k => i.castSucc) (fun j : Fin k => j.castSucc)).det := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hcol : ∀ j, ∑ i : Fin (k + 1), M i j = 0 := fun j => by
      calc ∑ i, M i j = ∑ i, M j i := Finset.sum_congr rfl fun i _ => hsym i j
        _ = 0 := hrow j
    let l : Fin k := ⟨k - 1, by omega⟩
    let E : Matrix (Fin k) (Fin k) ℤ := .of fun i j =>
      if i = l then -1 else if i = j then 1 else 0
    have hEE : E * E = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply, E, Matrix.of_apply]
      by_cases hi : i = l
      · subst hi
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
        simp only [↓reduceIte]
        by_cases hj : l = j
        · subst hj
          have hz : ∑ x ∈ univ.erase l, (-1 : ℤ) * (if x = l then -1 else if x = l then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hz]; norm_num
        · have hmem : j ∈ univ.erase l := Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have hz : ∑ x ∈ (univ.erase l).erase j, (-1 : ℤ) * (if x = l then -1 else if x = j then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
          rw [hz]; simp [hj, Ne.symm hj]
      · simp only [if_neg hi]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul, if_neg hi]
        have hz : ∑ x ∈ univ.erase i, (if i = x then (1 : ℤ) else 0) * (if x = l then -1 else if x = j then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
        rw [hz, add_zero]
    have hdetE2 : E.det * E.det = 1 := by rw [← Matrix.det_mul, hEE, Matrix.det_one]
    let A := M.submatrix (fun i : Fin k => i.succ) (fun j : Fin k => j.succ)
    let B := M.submatrix (fun i : Fin k => i.castSucc) (fun j : Fin k => j.castSucc)
    let σ : Fin k ≃ Fin k :=
      { toFun := fun i => if h : i = l then ⟨0, by omega⟩ else ⟨i.1 + 1, by
          have : i.1 ≠ k - 1 := fun heq => h (Fin.ext heq); omega⟩
        invFun := fun j => if h : j.1 = 0 then l else ⟨j.1 - 1, by omega⟩
        left_inv := fun i => by
          by_cases h : i = l
          · subst h; simp [l]
          · have hne : i.1 ≠ k - 1 := fun heq => h (Fin.ext heq); simp [h]
        right_inv := fun j => by
          by_cases h : j.1 = 0
          · simp [h, Fin.ext_iff]
          · have hne : (⟨j.1 - 1, by omega⟩ : Fin k) ≠ l := fun heq => by
              have := congrArg Fin.val heq; dsimp [l] at this; omega
            dsimp only; rw [dif_neg h, dif_neg hne]
            apply Fin.ext; dsimp only; omega }
    have hσ_succ : ∀ i : Fin k, (if i = l then (0 : Fin (k + 1)) else i.succ) = (σ i).castSucc := by
      intro i; by_cases h : i = l
      · subst h; apply Fin.ext; simp [σ, l]
      · apply Fin.ext; simp [σ, h]
    have hEA : E * A = .of fun i j => M (σ i).castSucc j.succ := by
      ext i j
      simp only [Matrix.mul_apply, E, A, Matrix.of_apply, Matrix.submatrix_apply]
      by_cases hi : i = l
      · subst hi
        simp only [↓reduceIte, neg_one_mul, Finset.sum_neg_distrib]
        have h := hcol j.succ; rw [Fin.sum_univ_succ] at h
        have h0 : (σ l).castSucc = (0 : Fin (k + 1)) := by rw [← hσ_succ l, if_pos rfl]
        rw [h0]; linarith
      · simp only [if_neg hi]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul]
        have hz : ∑ x ∈ univ.erase i, (if i = x then (1 : ℤ) else 0) * M x.succ j.succ = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
        rw [hz, add_zero, ← hσ_succ i, if_neg hi]
    have hEAE : E * A * E.transpose = B.submatrix σ σ := by
      rw [hEA]; ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, E, B, Matrix.of_apply, Matrix.submatrix_apply]
      by_cases hj : j = l
      · subst hj
        simp only [↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib]
        have h := hrow (σ i).castSucc; rw [Fin.sum_univ_succ] at h
        have h0 : (σ l).castSucc = (0 : Fin (k + 1)) := by rw [← hσ_succ l, if_pos rfl]
        rw [h0]; linarith
      · simp only [if_neg hj]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, mul_one]
        have hz : ∑ x ∈ univ.erase j, M (σ i).castSucc x.succ * (if j = x then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1.symm, mul_zero]
        rw [hz, add_zero, ← hσ_succ j, if_neg hj]
    calc A.det
        = (E.det * E.det) * A.det := by rw [hdetE2, one_mul]
      _ = E.det * A.det * E.det := by ring
      _ = (E * A * E.transpose).det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      _ = (B.submatrix σ σ).det := by rw [hEAE]
      _ = B.det := Matrix.det_submatrix_equiv_self σ B

private lemma det_drop_eq_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j : ι, M i j = 0) (u v : ι) :
    (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).det =
    (M.submatrix (Subtype.val : {x : ι // x ≠ v} → ι) Subtype.val).det := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hcard2 : 2 ≤ Fintype.card ι := by
      have := Fintype.card_le_of_injective (fun b : Bool => if b then u else v)
        (fun a b h => by cases a <;> cases b <;> simp_all [Ne.symm huv])
      simpa using this
    let n := Fintype.card ι - 1
    have hn : Fintype.card ι = n + 1 := by omega
    let e0 : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
    let e1 := e0.trans (Equiv.swap (e0 u) 0)
    let e := e1.trans (Equiv.swap (e1 v) (Fin.last n))
    have heu : e u = 0 := by
      have h1 : e1 u = 0 := by simp [e1]
      have h2 : e1 v ≠ 0 := by rw [← h1]; exact e1.injective.ne (Ne.symm huv)
      have h3 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
        have := congrArg Fin.val h; change 0 = n at this; omega
      simp only [e, Equiv.trans_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne h2.symm h3
    have hev : e v = Fin.last n := by simp [e]
    let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix e.symm e.symm
    have hsym' : ∀ i j, M' i j = M' j i := fun i j => hsym _ _
    have hrow' : ∀ i, ∑ j, M' i j = 0 := fun i => by
      have := Fintype.sum_equiv e.symm (fun j => M (e.symm i) (e.symm j)) (fun y => M (e.symm i) y) (fun _ => rfl)
      rw [show (∑ j, M' i j) = ∑ j, M (e.symm i) (e.symm j) from rfl, this]
      exact hrow (e.symm i)
    have hinv := det_drop_zero_eq_drop_last M' hsym' hrow'
    let eu : Fin n ≃ {x : ι // x ≠ u} :=
      { toFun := fun i => ⟨e.symm i.succ, fun h => by
          have := congrArg e h; rw [e.apply_symm_apply, heu] at this; exact Fin.succ_ne_zero i this⟩
        invFun := fun x => ⟨(e x.1).val - 1, by
          have hne : e x.1 ≠ 0 := fun h => x.2 (e.injective (h.trans heu.symm))
          have hpos : 1 ≤ (e x.1).val := by
            have : (e x.1).val ≠ 0 := fun h => hne (Fin.ext h); omega
          have := (e x.1).2; omega⟩
        left_inv := fun i => by apply Fin.ext; simp
        right_inv := fun x => by
          apply Subtype.ext; dsimp only
          have hne : e x.1 ≠ 0 := fun h => x.2 (e.injective (h.trans heu.symm))
          have hpos : 1 ≤ (e x.1).val := by
            have : (e x.1).val ≠ 0 := fun h => hne (Fin.ext h); omega
          have hs : (⟨(e x.1).val - 1, by have := (e x.1).2; omega⟩ : Fin n).succ = e x.1 :=
            Fin.ext (by change (e x.1).val - 1 + 1 = (e x.1).val; omega)
          rw [hs, e.symm_apply_apply] }
    let ev : Fin n ≃ {x : ι // x ≠ v} :=
      { toFun := fun i => ⟨e.symm i.castSucc, fun h => by
          have := congrArg e h; rw [e.apply_symm_apply, hev] at this; exact Fin.castSucc_ne_last i this⟩
        invFun := fun x => ⟨(e x.1).val, by
          have hne : e x.1 ≠ Fin.last n := fun h => x.2 (e.injective (h.trans hev.symm))
          have hv : (e x.1).val ≠ n := fun h => hne (Fin.ext h)
          have := (e x.1).2; omega⟩
        left_inv := fun i => by apply Fin.ext; simp
        right_inv := fun x => by
          apply Subtype.ext; dsimp only
          have hs : (⟨(e x.1).val, by
            have hne : e x.1 ≠ Fin.last n := fun h => x.2 (e.injective (h.trans hev.symm))
            have hv : (e x.1).val ≠ n := fun h => hne (Fin.ext h)
            have := (e x.1).2; omega⟩ : Fin n).castSucc = e x.1 := Fin.ext rfl
          rw [hs, e.symm_apply_apply] }
    have hL : (M'.submatrix (fun i : Fin n => i.succ) (fun j : Fin n => j.succ)).det =
        (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).det := by
      rw [← Matrix.det_submatrix_equiv_self eu _]; rfl
    have hR : (M'.submatrix (fun i : Fin n => i.castSucc) (fun j : Fin n => j.castSucc)).det =
        (M.submatrix (Subtype.val : {x : ι // x ≠ v} → ι) Subtype.val).det := by
      rw [← Matrix.det_submatrix_equiv_self ev _]; rfl
    rw [← hL, ← hR, hinv]

/-- 1-pivot overlap determinant lemma. -/
private lemma det_overlap_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α ⊕ Unit) (α ⊕ Unit) ℤ) (B : Matrix (Unit ⊕ β) (Unit ⊕ β) ℤ) :
    let M : Matrix ((α ⊕ Unit) ⊕ β) ((α ⊕ Unit) ⊕ β) ℤ := .of fun
      | .inl x, .inl y => A x y + (match x, y with | .inr (), .inr () => B (.inl ()) (.inl ()) | _, _ => 0)
      | .inl (.inr ()), .inr b => B (.inl ()) (.inr b)
      | .inr a, .inl (.inr ()) => B (.inr a) (.inl ())
      | .inr a, .inr b => B (.inr a) (.inr b)
      | _, _ => 0
    M.det = A.det * (B.submatrix Sum.inr Sum.inr).det +
            (A.submatrix Sum.inl Sum.inl).det * B.det := by
  intro M
  let p : (α ⊕ Unit) ⊕ β := Sum.inl (Sum.inr ())
  let rA : (α ⊕ Unit) ⊕ β → ℤ := fun
    | .inl y => A (Sum.inr ()) y
    | .inr _ => 0
  let rB : (α ⊕ Unit) ⊕ β → ℤ := fun
    | .inl (.inr ()) => B (Sum.inl ()) (Sum.inl ())
    | .inl (.inl _) => 0
    | .inr b => B (Sum.inl ()) (Sum.inr b)
  have hp_row : M p = rA + rB := by
    ext j; rcases j with (a | ⟨⟩) | b <;> simp [M, p, rA, rB]
  have hsplit : M = M.updateRow p (rA + rB) := by
    rw [← hp_row, Matrix.updateRow_eq_self]
  rw [hsplit, Matrix.det_updateRow_add]
  have h1 : (M.updateRow p rA).det = A.det * (B.submatrix Sum.inr Sum.inr).det := by
    have hbl : M.updateRow p rA = Matrix.fromBlocks A (0 : Matrix (α ⊕ Unit) β ℤ)
        (Matrix.of fun a x => match x with | .inl _ => 0 | .inr () => B (.inr a) (.inl ()))
        (B.submatrix Sum.inr Sum.inr) := by
      ext i j
      rcases i with (a | ⟨⟩) | a <;> rcases j with (b | ⟨⟩) | b <;>
        simp [M, p, rA, Matrix.updateRow_apply, Matrix.fromBlocks]
    rw [hbl, Matrix.det_fromBlocks_zero₁₂]
  have h2 : (M.updateRow p rB).det = (A.submatrix Sum.inl Sum.inl).det * B.det := by
    let e : α ⊕ (Unit ⊕ β) ≃ (α ⊕ Unit) ⊕ β := (Equiv.sumAssoc α Unit β).symm
    rw [← Matrix.det_submatrix_equiv_self e _]
    have hbu : (M.updateRow p rB).submatrix e e =
        Matrix.fromBlocks (A.submatrix Sum.inl Sum.inl)
          (Matrix.of fun a x => match x with | .inl () => A (.inl a) (.inr ()) | .inr _ => 0)
          (0 : Matrix (Unit ⊕ β) α ℤ) B := by
      ext i j
      rcases i with a | (⟨⟩ | a) <;> rcases j with b | (⟨⟩ | b) <;>
        simp [M, p, rB, e, Matrix.updateRow_apply, Matrix.fromBlocks]
    rw [hbu, Matrix.det_fromBlocks_zero₂₁]
  rw [h1, h2]

private lemma det_add_to_row_col_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (r₀ : ι) (S : Finset ι) (hr₀ : r₀ ∉ S) :
    let E : Matrix ι ι ℤ := .of fun i j =>
      if i = r₀ ∧ j ∈ S then 1 else if i = j then 1 else 0
    (E * M * E.transpose).det = M.det := by
  intro E
  have hdetE : E.det = 1 := by
    let n := Fintype.card ι
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨r₀⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, hk⟩
    let e0 : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
    let e := e0.trans (Equiv.swap (e0 r₀) 0)
    have her0 : e r₀ = 0 := by simp [e]
    rw [← Matrix.det_submatrix_equiv_self e.symm E, Matrix.det_of_isUpperTriangular]
    · simp [E]
    · intro i j hji
      have hji' : j < i := hji
      have hne : ¬ (e.symm i = r₀ ∧ e.symm j ∈ S) := fun ⟨hi, _⟩ => by
        have : i = 0 := by rw [← her0, ← hi, e.apply_symm_apply]
        subst this; exact absurd hji' (Fin.not_lt_zero _)
      have hij : e.symm i ≠ e.symm j := e.symm.injective.ne (ne_of_gt hji')
      simp only [Matrix.submatrix_apply, E, Matrix.of_apply, if_neg hne, if_neg hij]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetE, one_mul, mul_one]

private def hkAdjB {m : ℕ} (b : Fin m → Bool) (i j : Fin (m + 3)) : Bool :=
  if hij : i = j then false
  else let a := min i.1 j.1; let c := max i.1 j.1
  if hc : c = m + 2 then true
  else if hc1 : c = 1 then false
  else let w := if c = 2 then 0 else c - 1
  if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
  then decide (a = w) else decide (a ≠ w)

private lemma hkAdjB_symm {m : ℕ} (b : Fin m → Bool) (i j : Fin (m + 3)) :
    hkAdjB b i j = hkAdjB b j i := by
  dsimp only [hkAdjB]; by_cases h : i = j
  · subst h; simp
  · rw [dif_neg h, dif_neg (Ne.symm h)]; simp only [min_comm, max_comm]

private lemma hkAdjB_irrefl {m : ℕ} (b : Fin m → Bool) (i : Fin (m + 3)) :
    hkAdjB b i i = false := by simp [hkAdjB]

private lemma hkAdjB_01 {m : ℕ} (b : Fin m → Bool) :
    hkAdjB b ⟨0, by omega⟩ ⟨1, by omega⟩ = false := by
  dsimp only [hkAdjB]
  rw [dif_neg (by intro h; have := congrArg Fin.val h; simp at this)]
  have hm : max 0 1 = 1 := rfl
  simp only [hm]
  split_ifs with h1 <;> [omega; rfl]

private def hkLapB {m : ℕ} (b : Fin m → Bool) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
  if i = j then #(univ.filter (hkAdjB b i ·)) else if hkAdjB b i j then -1 else 0

private lemma hkLapB_symm {m : ℕ} (b : Fin m → Bool) (i j : Fin (m + 3)) :
    hkLapB b i j = hkLapB b j i := by
  dsimp only [hkLapB, Matrix.of_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), hkAdjB_symm]

private lemma hkLapB_row_sum {m : ℕ} (b : Fin m → Bool) (i : Fin (m + 3)) :
    ∑ j : Fin (m + 3), hkLapB b i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : hkLapB b i i = (#(univ.filter (hkAdjB b i ·)) : ℤ) := by simp [hkLapB]
  have h1 : ∑ j ∈ univ.erase i, - hkLapB b i j = ∑ j ∈ univ.erase i, if hkAdjB b i j then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun j hj => by
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      dsimp only [hkLapB, Matrix.of_apply]; rw [if_neg hne]; split_ifs <;> ring
  have h2 : ∑ j ∈ univ.erase i, (if hkAdjB b i j then (1 : ℤ) else 0) =
      (#(univ.filter (hkAdjB b i ·)) : ℤ) := by
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by intro heq; subst heq; simp [hkAdjB_irrefl] at h, h⟩⟩)
  have hoff : ∑ j ∈ univ.erase i, hkLapB b i j = - (#(univ.filter (hkAdjB b i ·)) : ℤ) := by
    have hneg : ∑ j ∈ univ.erase i, - hkLapB b i j = - ∑ j ∈ univ.erase i, hkLapB b i j :=
      Finset.sum_neg_distrib (fun j => hkLapB b i j)
    linarith
  rw [hdiag, hoff, add_neg_cancel]

private def hkMatB {m : ℕ} (b : Fin m → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  let L := hkLapB b
  let dl {k} (f : Fin k → Fin (m + 3)) := (L.submatrix f f).det
  let s (i : Fin m) : Finset (Fin (m + 3)) :=
    if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
  ![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
    ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]

private def hkLc {m : ℕ} (b : Fin m → Bool) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j =>
  ∑ r ∈ (if i.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨i.1 + 1, by omega⟩}),
  ∑ t ∈ (if j.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨j.1 + 1, by omega⟩}),
    hkLapB b r t

private lemma hkLc_symm {m : ℕ} (b : Fin m → Bool) (i j : Fin (m + 2)) :
    hkLc b i j = hkLc b j i := by
  dsimp only [hkLc, Matrix.of_apply]
  calc ∑ r ∈ _, ∑ t ∈ _, hkLapB b r t
      = ∑ t ∈ _, ∑ r ∈ _, hkLapB b r t := Finset.sum_comm
    _ = ∑ t ∈ _, ∑ r ∈ _, hkLapB b t r :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => hkLapB_symm b r t

private lemma hkLc_row {m : ℕ} (b : Fin m → Bool) (i : Fin (m + 2)) :
    ∑ j : Fin (m + 2), hkLc b i j = 0 := by
  have hpart : ∀ (f : Fin (m + 3) → ℤ),
      ∑ j : Fin (m + 2), ∑ t ∈ (if j.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨j.1 + 1, by omega⟩}), f t =
      ∑ t : Fin (m + 3), f t := fun f => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Finset.sum_singleton]
    rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have htot : ∑ t : Fin (m + 3), f t = f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + ∑ x : Fin (m + 1), f ⟨x.1 + 2, by omega⟩) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl
    rw [htot, add_assoc]
  dsimp only [hkLc, Matrix.of_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hpart (fun t => hkLapB b r t)]; exact hkLapB_row_sum b r

private lemma hkLc_drop_zero_det {m : ℕ} (b : Fin m → Bool) :
    ((hkLc b).submatrix (Subtype.val : {x : Fin (m + 2) // x ≠ 0} → _) Subtype.val).det =
      ((hkLapB b).submatrix (fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩) (fun j : Fin (m + 1) => ⟨j.1 + 2, by omega⟩)).det := by
  let e0 : Fin (m + 1) ≃ {x : Fin (m + 2) // x ≠ 0} :=
    { toFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
      invFun := fun x => ⟨x.1.val - 1, by
        have : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h); have := x.1.isLt; omega⟩
      left_inv := fun k => Fin.ext (Nat.add_sub_cancel k.1 1)
      right_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
        change x.1.val - 1 + 1 = x.1.val; omega }
  rw [← Matrix.det_submatrix_equiv_self e0 _]
  congr 1; ext i j
  change hkLc b i.succ j.succ = hkLapB b ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
  dsimp only [hkLc, Matrix.of_apply]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Finset.sum_singleton]

private lemma add01_conj_hkLapB {m : ℕ} (b : Fin m → Bool) (hm : 2 ≤ m) :
    let LHt := add01Sub (m + 1) * hkLapB b * (add01Sub (m + 1)).transpose
    let hp : Fin (m + 3) := ⟨m + 1, by omega⟩
    let tp : Fin (m + 3) := ⟨m + 2, by omega⟩
    let i1 : Fin (m + 3) := ⟨1, by omega⟩
    (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} → _) Subtype.val).det =
      hkMatB b 0 0 ∧
    (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val).det =
      hkMatB b 0 1 ∧
    (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp ∧ x ≠ i1} → _) Subtype.val).det =
      hkMatB b 1 0 ∧
    (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} → _) Subtype.val).det =
      hkMatB b 1 1 := by
  intro LHt hp tp i1
  have hLHt_entry : ∀ x y : Fin (m + 3),
      LHt x y = ∑ r ∈ (if x.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {x}),
                ∑ t ∈ (if y.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {y}),
                  hkLapB b r t := by
    intro x y; dsimp only [LHt]; rw [add01Sub_conj_apply]
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · subst hx; subst hy
      simp only [↓reduceIte, Fin.val_zero]
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      rfl
    · subst hx; have hyv : y.1 ≠ 0 := fun h => hy (Fin.ext h)
      simp only [↓reduceIte, hy, hyv, Fin.val_zero, Finset.sum_singleton]
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      rfl
    · subst hy; have hxv : x.1 ≠ 0 := fun h => hx (Fin.ext h)
      simp only [↓reduceIte, hx, hxv, Fin.val_zero, Finset.sum_singleton]
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      rfl
    · have hxv : x.1 ≠ 0 := fun h => hx (Fin.ext h)
      have hyv : y.1 ≠ 0 := fun h => hy (Fin.ext h)
      simp only [hx, hy, hxv, hyv, ↓reduceIte, Finset.sum_singleton]
  have h1 : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} → _) Subtype.val).det = hkMatB b 0 0 := by
    let e : Fin (m + 1) ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} :=
      { toFun := fun k => ⟨if k.1 = 0 then ⟨0, by omega⟩ else if k.1 < m then ⟨k.1 + 1, by omega⟩ else ⟨m + 2, by omega⟩, by
          constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only [hp, i1] at hv <;> split_ifs at hv <;> simp only at hv <;> omega⟩
        invFun := fun x => ⟨if x.1.1 = 0 then 0 else if x.1.1 < m + 1 then x.1.1 - 1 else m, by
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
          have h2' : x.1.1 ≠ 1 := fun h => x.2.2 (Fin.ext h)
          have hlt := x.1.isLt
          split_ifs <;> omega⟩
        left_inv := fun k => by apply Fin.ext; have hk := k.isLt; dsimp only; split_ifs <;> simp_all <;> omega
        right_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
          have h2' : x.1.1 ≠ 1 := fun h => x.2.2 (Fin.ext h)
          have hlt := x.1.isLt
          dsimp only; split_ifs <;> simp_all <;> omega }
    let e2 : Fin (m + 1) ≃ {x : Fin (m + 2) // x ≠ ⟨m, by omega⟩} :=
      { toFun := fun k => ⟨if k.1 < m then ⟨k.1, by omega⟩ else ⟨m + 1, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; split_ifs at hv <;> simp only at hv <;> omega⟩
        invFun := fun x => ⟨if x.1.1 < m then x.1.1 else m, by
          have h1' : x.1.1 ≠ m := fun h => x.2 (Fin.ext h)
          have hlt := x.1.isLt
          split_ifs <;> omega⟩
        left_inv := fun k => by apply Fin.ext; have hk := k.isLt; dsimp only; split_ifs <;> simp_all <;> omega
        right_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have h1' : x.1.1 ≠ m := fun h => x.2 (Fin.ext h)
          have hlt := x.1.isLt
          dsimp only; split_ifs <;> simp_all <;> omega }
    have hLce : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} → _) Subtype.val).submatrix e e =
        ((hkLc b).submatrix (Subtype.val : {x : Fin (m + 2) // x ≠ ⟨m, by omega⟩} → _) Subtype.val).submatrix e2 e2 := by
      have hval_e : ∀ k : Fin (m + 1), (e k).1.1 = if k.1 = 0 then 0 else if k.1 < m then k.1 + 1 else m + 2 := fun k => by
        show (if k.1 = 0 then (⟨0, by omega⟩ : Fin (m + 3)) else if k.1 < m then ⟨k.1 + 1, by omega⟩ else ⟨m + 2, by omega⟩).1 = _
        by_cases hk0 : k.1 = 0
        · rw [if_pos hk0, if_pos hk0]
        · rw [if_neg hk0, if_neg hk0]
          by_cases hkm : k.1 < m
          · rw [if_pos hkm, if_pos hkm]
          · rw [if_neg hkm, if_neg hkm]
      have hval_e2 : ∀ k : Fin (m + 1), (e2 k).1.1 = if k.1 < m then k.1 else m + 1 := fun k => by
        show (if k.1 < m then (⟨k.1, by omega⟩ : Fin (m + 2)) else ⟨m + 1, by omega⟩).1 = _
        by_cases hkm : k.1 < m
        · rw [if_pos hkm, if_pos hkm]
        · rw [if_neg hkm, if_neg hkm]
      have hset : ∀ k : Fin (m + 1),
          (if (e k).1.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {(e k).1}) =
          (if (e2 k).1.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨(e2 k).1.1 + 1, by omega⟩}) := by
        intro k
        by_cases hk0 : k.1 = 0
        · have hek : (e k).1.1 = 0 := by rw [hval_e k, if_pos hk0]
          have he2k : (e2 k).1.1 = 0 := by rw [hval_e2 k, if_pos (by omega : k.1 < m), hk0]
          rw [if_pos hek, if_pos he2k]
        · by_cases hkm : k.1 < m
          · have hek : (e k).1.1 = k.1 + 1 := by rw [hval_e k, if_neg hk0, if_pos hkm]
            have he2k : (e2 k).1.1 = k.1 := by rw [hval_e2 k, if_pos hkm]
            rw [if_neg (by omega : (e k).1.1 ≠ 0), if_neg (by omega : (e2 k).1.1 ≠ 0)]
            have hf : (e k).1 = ⟨(e2 k).1.1 + 1, by omega⟩ :=
              Fin.ext (show (e k).1.1 = (e2 k).1.1 + 1 by rw [hek, he2k])
            rw [hf]
          · have hek : (e k).1.1 = m + 2 := by rw [hval_e k, if_neg hk0, if_neg hkm]
            have he2k : (e2 k).1.1 = m + 1 := by rw [hval_e2 k, if_neg hkm]
            rw [if_neg (by omega : (e k).1.1 ≠ 0), if_neg (by omega : (e2 k).1.1 ≠ 0)]
            have hf : (e k).1 = ⟨(e2 k).1.1 + 1, by omega⟩ :=
              Fin.ext (show (e k).1.1 = (e2 k).1.1 + 1 by rw [hek, he2k])
            rw [hf]
      ext i j
      change LHt (e i).1 (e j).1 = hkLc b (e2 i).1 (e2 j).1
      rw [hLHt_entry]
      dsimp only [hkLc, Matrix.of_apply]
      rw [hset i, hset j]
    have hsub_eq : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} → _) Subtype.val).det =
        ((hkLc b).submatrix (Subtype.val : {x : Fin (m + 2) // x ≠ ⟨m, by omega⟩} → _) Subtype.val).det := by
      rw [← Matrix.det_submatrix_equiv_self e _, hLce, Matrix.det_submatrix_equiv_self e2 _]
    rw [hsub_eq, det_drop_eq_drop (hkLc b) (hkLc_symm b) (hkLc_row b) ⟨m, by omega⟩ 0]
    exact hkLc_drop_zero_det b
  have h2 : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val).det = hkMatB b 0 1 := by
    let e : Fin (m + 2) ≃ {x : Fin (m + 3) // x ≠ hp} :=
      { toFun := fun k => ⟨if k.1 < m + 1 then ⟨k.1, by omega⟩ else ⟨m + 2, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; dsimp only [hp] at hv; by_cases hk : k.1 < m + 1
          · rw [if_pos hk] at hv; change k.1 = m + 1 at hv; omega
          · rw [if_neg hk] at hv; change m + 2 = m + 1 at hv; omega⟩
        invFun := fun x => ⟨if x.1.1 < m + 1 then x.1.1 else m + 1, by
          have := x.1.isLt; by_cases hx : x.1.1 < m + 1
          · rw [if_pos hx]; omega
          · rw [if_neg hx]; omega⟩
        left_inv := fun k => by
          apply Fin.ext; have hk := k.isLt; dsimp only; split_ifs <;> simp_all <;> omega
        right_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2 (Fin.ext h); have := x.1.isLt
          dsimp only; split_ifs <;> simp_all <;> omega }
    have hsub : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val).submatrix e e =
        add01Sub m * ((hkLapB b).submatrix (fun k : Fin (m + 2) => (e k).1) (fun k : Fin (m + 2) => (e k).1)) * (add01Sub m).transpose := by
      ext i j; simp only [Matrix.submatrix_apply, LHt]
      rw [add01Sub_conj_apply, add01Sub_conj_apply]
      have h0e : (e 0).1 = (0 : Fin (m + 3)) := by
        apply Fin.ext; show (if (0 : ℕ) < m + 1 then (0 : ℕ) else m + 2) = 0; simp
      have h1e : (e 1).1 = (1 : Fin (m + 3)) := by
        apply Fin.ext
        have h1v : ((1 : Fin (m + 2)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
        dsimp only [e, Equiv.coe_fn_mk]
        simp only [h1v]
        rw [if_pos (by omega)]
        rfl
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simp only [↓reduceIte, Matrix.submatrix_apply, h0e, h1e]
      · subst hi; have hie : (e j).1 ≠ 0 := by intro h; apply hj; apply e.injective; apply Subtype.ext; rw [h, h0e]
        simp only [↓reduceIte, hj, hie, Matrix.submatrix_apply, h0e, h1e]
      · subst hj; have hie : (e i).1 ≠ 0 := by intro h; apply hi; apply e.injective; apply Subtype.ext; rw [h, h0e]
        simp only [↓reduceIte, hi, hie, Matrix.submatrix_apply, h0e, h1e]
      · have hie : (e i).1 ≠ 0 := by intro h; apply hi; apply e.injective; apply Subtype.ext; rw [h, h0e]
        have hje : (e j).1 ≠ 0 := by intro h; apply hj; apply e.injective; apply Subtype.ext; rw [h, h0e]
        simp only [hi, hj, hie, hje, ↓reduceIte, Matrix.submatrix_apply]
    have hdet1 : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val).det =
        ((hkLapB b).submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val).det := by
      rw [← Matrix.det_submatrix_equiv_self e _, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          add01Sub_det, one_mul, mul_one]
      exact Matrix.det_submatrix_equiv_self e ((hkLapB b).submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val)
    rw [hdet1, det_drop_eq_drop (hkLapB b) (hkLapB_symm b) (hkLapB_row_sum b) hp 0]
    let e0 : Fin (m + 2) ≃ {x : Fin (m + 3) // x ≠ 0} :=
      { toFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
        invFun := fun x => ⟨x.1.val - 1, by
          have : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h); have := x.1.isLt; omega⟩
        left_inv := fun k => Fin.ext (Nat.add_sub_cancel k.1 1)
        right_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
          change x.1.val - 1 + 1 = x.1.val; omega }
    rw [← Matrix.det_submatrix_equiv_self e0 _]
    have hsub2 : ((hkLapB b).submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ 0} → _) Subtype.val).submatrix e0 e0 =
        (hkLapB b).submatrix (fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩) (fun j : Fin (m + 2) => ⟨j.1 + 1, by omega⟩) := by
      ext i j; rfl
    rw [hsub2]
    rfl
  have h3 : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp ∧ x ≠ i1} → _) Subtype.val).det = hkMatB b 1 0 := by
    let e : Fin m ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp ∧ x ≠ i1} :=
      { toFun := fun k => ⟨if k.1 = 0 then ⟨0, by omega⟩ else ⟨k.1 + 1, by omega⟩, by
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only [hp, tp, i1] at hv <;> split_ifs at hv <;> simp only at hv <;> omega⟩
        invFun := fun x => ⟨if x.1.1 = 0 then 0 else x.1.1 - 1, by
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
          have h2' : x.1.1 ≠ m + 2 := fun h => x.2.2.1 (Fin.ext h)
          have h3' : x.1.1 ≠ 1 := fun h => x.2.2.2 (Fin.ext h)
          have := x.1.isLt; split_ifs <;> omega⟩
        left_inv := fun k => by
          apply Fin.ext; have hk := k.isLt; dsimp only
          by_cases hk0 : k.1 = 0
          · simp only [if_pos hk0]; exact hk0.symm
          · simp only [if_neg hk0, if_neg (Nat.succ_ne_zero k.1)]; omega
        right_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
          have h2' : x.1.1 ≠ m + 2 := fun h => x.2.2.1 (Fin.ext h)
          have h3' : x.1.1 ≠ 1 := fun h => x.2.2.2 (Fin.ext h)
          have := x.1.isLt; dsimp only
          by_cases hx0 : x.1.1 = 0
          · simp only [if_pos hx0]; exact hx0.symm
          · simp only [if_neg hx0, if_neg (show x.1.1 - 1 ≠ 0 by omega)]; omega }
    rw [← Matrix.det_submatrix_equiv_self e _]
    dsimp only [hkMatB, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, hLHt_entry, Matrix.of_apply, e, Equiv.coe_fn_mk]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simp only [hi, hj, ↓reduceIte]
    · simp only [hi, hj, ↓reduceIte, Nat.succ_ne_zero, Finset.sum_singleton]
    · simp only [hi, hj, ↓reduceIte, Nat.succ_ne_zero, Finset.sum_singleton]
    · simp only [hi, hj, ↓reduceIte, Nat.succ_ne_zero, Finset.sum_singleton]
  have h4 : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} → _) Subtype.val).det = hkMatB b 1 1 := by
    rcases Nat.exists_eq_add_of_le hm with ⟨m', hm'⟩
    let ek : Fin (m' + 3) ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} :=
      { toFun := fun k => ⟨⟨k.1, by omega⟩, by
          constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only [hp, tp] at hv <;> change k.1 = _ at hv <;> omega⟩
        invFun := fun x => ⟨x.1.1, by
          have h1' : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
          have h2' : x.1.1 ≠ m + 2 := fun h => x.2.2 (Fin.ext h)
          have := x.1.isLt; omega⟩
        left_inv := fun k => by apply Fin.ext; rfl
        right_inv := fun x => by apply Subtype.ext; apply Fin.ext; rfl }
    have hsub : (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} → _) Subtype.val).submatrix ek ek =
        add01Sub (m' + 1) * ((hkLapB b).submatrix (fun k : Fin (m' + 3) => (ek k).1) (fun k : Fin (m' + 3) => (ek k).1)) *
          (add01Sub (m' + 1)).transpose := by
      ext i j; simp only [Matrix.submatrix_apply, LHt]
      rw [add01Sub_conj_apply, add01Sub_conj_apply]
      have h0e : (ek 0).1 = 0 := rfl
      have h1e : (ek 1).1 = 1 := rfl
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simp only [↓reduceIte, Matrix.submatrix_apply, h0e, h1e]
      · subst hi; have hie : (ek j).1 ≠ 0 := by intro h; apply hj; apply ek.injective; apply Subtype.ext; rw [h, h0e]
        simp only [↓reduceIte, hj, hie, Matrix.submatrix_apply, h0e, h1e]
      · subst hj; have hie : (ek i).1 ≠ 0 := by intro h; apply hi; apply ek.injective; apply Subtype.ext; rw [h, h0e]
        simp only [↓reduceIte, hi, hie, Matrix.submatrix_apply, h0e, h1e]
      · have hie : (ek i).1 ≠ 0 := by intro h; apply hi; apply ek.injective; apply Subtype.ext; rw [h, h0e]
        have hje : (ek j).1 ≠ 0 := by intro h; apply hj; apply ek.injective; apply Subtype.ext; rw [h, h0e]
        simp only [hi, hj, hie, hje, ↓reduceIte, Matrix.submatrix_apply]
    rw [← Matrix.det_submatrix_equiv_self ek _, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        add01Sub_det, one_mul, mul_one]
    dsimp only [hkMatB, Matrix.cons_val_one]
    let eeq : Fin (m' + 3) ≃ Fin (m + 1) := finCongr (by omega)
    rw [← Matrix.det_submatrix_equiv_self eeq _]
    rfl
  exact ⟨h1, h2, h3, h4⟩

private def compH (T : TermG) (m : ℕ) (b : Fin m → Bool) (hm : 2 ≤ m) : TermG where
  V := T.V ⊕ Fin (m + 1)
  G := SimpleGraph.fromRel fun a c =>
    match a, c with
    | .inl x, .inl y => T.G.Adj x y
    | .inl x, .inr k =>
        (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) ∨
        (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true)
    | .inr k, .inl y =>
        (y = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) ∨
        (y = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true)
    | .inr k, .inr l => hkAdjB b ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ = true
  h := Sum.inr ⟨m - 1, by omega⟩
  t := Sum.inr ⟨m, by omega⟩
  hht := fun hc => by have hv : m - 1 = m := congrArg Fin.val (Sum.inr.inj hc); omega

private lemma compH_adj (T : TermG) (m : ℕ) (b : Fin m → Bool) (hm : 2 ≤ m)
    (a c : T.V ⊕ Fin (m + 1)) :
    (compH T m b hm).G.Adj a c ↔
      match a, c with
      | .inl x, .inl y => T.G.Adj x y
      | .inl x, .inr k =>
          (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) ∨
          (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true)
      | .inr k, .inl y =>
          (y = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) ∨
          (y = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true)
      | .inr k, .inr l => hkAdjB b ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ = true := by
  simp only [compH, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rcases a with x | k <;> rcases c with y | l <;> exact h1
    · rcases a with x | k <;> rcases c with y | l
      · exact h2.symm
      · exact h2
      · exact h2
      · dsimp only at h2 ⊢; rw [hkAdjB_symm]; exact h2
  · intro h1
    rcases a with x | k <;> rcases c with y | l <;> refine ⟨?_, Or.inl h1⟩
    · exact fun heq => T.G.loopless.irrefl x (by rw [← Sum.inl.inj heq] at h1; exact h1)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · intro heq; have hkl : k = l := Sum.inr.inj heq; subst hkl; simp [hkAdjB_irrefl] at h1

private lemma lap_entry_gen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.lapMatrix ℤ) u v =
      if u = v then ((univ.filter fun y : V => G.Adj u y).card : ℤ)
      else if G.Adj u v then -1 else 0 := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst h; rw [if_pos rfl, if_pos rfl, if_neg (G.loopless.irrefl _), sub_zero]
    exact_mod_cast deg_eq_card_filter G u
  · rw [if_neg h, if_neg h, zero_sub]; split_ifs <;> norm_num

private lemma compH_vec (T : TermG) (m : ℕ) (b : Fin m → Bool) (hm : 2 ≤ m) :
    (compH T m b hm).vec = (hkMatB b).mulVec T.vec := by
  classical
  let G := compH T m b hm
  have hL_G : ∀ u v : T.V ⊕ Fin (m + 1), (G.G.lapMatrix ℤ) u v =
      if u = v then ((univ.filter fun y : T.V ⊕ Fin (m + 1) => G.G.Adj u y).card : ℤ)
      else if G.G.Adj u v then -1 else 0 := fun u v =>
    lap_entry_gen G.G u v
  have hL_T : ∀ x y : T.V, (T.G.lapMatrix ℤ) x y =
      if x = y then ((univ.filter fun z : T.V => T.G.Adj x z).card : ℤ)
      else if T.G.Adj x y then -1 else 0 := fun x y => by
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases h : x = y
    · subst h; rw [if_pos rfl, if_pos rfl, if_neg (T.G.loopless.irrefl _), sub_zero]
      exact_mod_cast deg_eq_card_filter T.G x
    · rw [if_neg h, if_neg h, zero_sub]; split_ifs <;> norm_num
  let ι : Fin (m + 3) → T.V ⊕ Fin (m + 1) := fun p =>
    if h0 : p.1 = 0 then Sum.inl T.h
    else if h1 : p.1 = 1 then Sum.inl T.t
    else Sum.inr ⟨p.1 - 2, by omega⟩
  have hι_inj : Function.Injective ι := by
    intro p q hpq; dsimp only [ι] at hpq
    by_cases p0 : p.1 = 0 <;> by_cases q0 : q.1 = 0
    · exact Fin.ext (p0.trans q0.symm)
    · simp only [p0, q0, ↓reduceDIte] at hpq
      by_cases q1 : q.1 = 1
      · simp only [q1, ↓reduceDIte] at hpq; exact absurd (Sum.inl.inj hpq) T.hht
      · simp only [q1, ↓reduceDIte] at hpq; exact absurd hpq Sum.inl_ne_inr
    · simp only [p0, q0, ↓reduceDIte] at hpq
      by_cases p1 : p.1 = 1
      · simp only [p1, ↓reduceDIte] at hpq; exact absurd (Sum.inl.inj hpq).symm T.hht
      · simp only [p1, ↓reduceDIte] at hpq; exact absurd hpq.symm Sum.inl_ne_inr
    · simp only [p0, q0, ↓reduceDIte] at hpq
      by_cases p1 : p.1 = 1 <;> by_cases q1 : q.1 = 1
      · exact Fin.ext (p1.trans q1.symm)
      · simp only [p1, q1, ↓reduceDIte] at hpq; exact absurd hpq Sum.inl_ne_inr
      · simp only [p1, q1, ↓reduceDIte] at hpq; exact absurd hpq.symm Sum.inl_ne_inr
      · simp only [p1, q1, ↓reduceDIte] at hpq
        have hv : p.1 - 2 = q.1 - 2 := congrArg Fin.val (Sum.inr.inj hpq)
        exact Fin.ext (by omega)
  let LT := T.G.lapMatrix ℤ
  let LH := hkLapB b
  have hLG_split : ∀ u v : T.V ⊕ Fin (m + 1), (G.G.lapMatrix ℤ) u v =
      (match u, v with | .inl x, .inl y => LT x y | _, _ => 0) +
      match u, v with
      | .inl x, .inl y =>
          if x = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
          else if x = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩
          else 0
      | .inl x, .inr k =>
          if x = T.h then LH ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩
          else if x = T.t then LH ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩
          else 0
      | .inr k, .inl y =>
          if y = T.h then LH ⟨k.1 + 2, by omega⟩ ⟨0, by omega⟩
          else if y = T.t then LH ⟨k.1 + 2, by omega⟩ ⟨1, by omega⟩
          else 0
      | .inr k, .inr l => LH ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ := by
    intro u v; rw [hL_G]
    rcases u with x | k <;> rcases v with y | l
    · dsimp only [LT]; rw [hL_T]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]
        have hflt : (univ.filter fun w : T.V ⊕ Fin (m + 1) => G.G.Adj (Sum.inl x) w) =
            (univ.filter fun z : T.V => T.G.Adj x z).image Sum.inl ∪
            (univ.filter fun j : Fin (m + 1) =>
              (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
              (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)).image Sum.inr := by
          ext w; rcases w with z | j
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
              Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
            exact compH_adj T m b hm (Sum.inl x) (Sum.inl z)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
              Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or]
            exact compH_adj T m b hm (Sum.inl x) (Sum.inr j)
        have hdisj : Disjoint ((univ.filter fun z : T.V => T.G.Adj x z).image Sum.inl)
            ((univ.filter fun j : Fin (m + 1) =>
              (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
              (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)).image Sum.inr) := by
          rw [Finset.disjoint_left]; rintro _ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; exact Sum.inr_ne_inl hc
        have hc : (univ.filter fun w : T.V ⊕ Fin (m + 1) => G.G.Adj (Sum.inl x) w).card =
            (univ.filter fun z : T.V => T.G.Adj x z).card +
            (univ.filter fun j : Fin (m + 1) =>
              (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
              (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)).card := by
          calc (univ.filter fun w : T.V ⊕ Fin (m + 1) => G.G.Adj (Sum.inl x) w).card
              = ((univ.filter fun z : T.V => T.G.Adj x z).image Sum.inl ∪
                  (univ.filter fun j : Fin (m + 1) =>
                    (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
                    (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)).image Sum.inr).card := by
                rw [hflt]
            _ = _ := by
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
                    Finset.card_image_of_injective _ Sum.inr_injective]
        rw [hc]; push_cast
        by_cases xh : x = T.h
        · subst xh
          have hd : #(univ.filter fun j : Fin (m + 1) =>
              (T.h = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
              (T.h = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)) =
              #(univ.filter (hkAdjB b ⟨0, by omega⟩ ·)) := by
            refine Finset.card_bij (fun j _ => (⟨j.1 + 2, by omega⟩ : Fin (m + 3))) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.hht, false_and, or_false] at hj ⊢; exact hj
            · intro a _ c _ h; exact Fin.ext (by have hv : a.1 + 2 = c.1 + 2 := congrArg Fin.val h; omega)
            · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hplt := p.isLt
              have hp0 : p.1 ≠ 0 := fun h => by
                have hpe : p = ⟨0, by omega⟩ := Fin.ext h; rw [hpe, hkAdjB_irrefl] at hp; exact Bool.noConfusion hp
              have hp1 : p.1 ≠ 1 := fun h => by
                have hpe : p = ⟨1, by omega⟩ := Fin.ext h; rw [hpe, hkAdjB_01] at hp; exact Bool.noConfusion hp
              have hpe : (⟨p.1 - 2 + 2, by omega⟩ : Fin (m + 3)) = p := Fin.ext (show p.1 - 2 + 2 = p.1 by omega)
              refine ⟨⟨p.1 - 2, by omega⟩, ?_, hpe⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.hht, false_and, or_false]
              exact hpe.symm ▸ hp
          rw [if_pos ⟨rfl, rfl⟩]
          simp only [LH, hkLapB, Matrix.of_apply, ↓reduceIte]
          congr 1
          exact_mod_cast (by
            convert hd using 2
            ext j; simp [T.hht])
        · by_cases xt : x = T.t
          · subst xt
            have hd : #(univ.filter fun j : Fin (m + 1) =>
                (T.t = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
                (T.t = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)) =
                #(univ.filter (hkAdjB b ⟨1, by omega⟩ ·)) := by
              refine Finset.card_bij (fun j _ => (⟨j.1 + 2, by omega⟩ : Fin (m + 3))) ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.hht.symm, false_and, false_or] at hj ⊢; exact hj
              · intro a _ c _ h; exact Fin.ext (by have hv : a.1 + 2 = c.1 + 2 := congrArg Fin.val h; omega)
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                have hplt := p.isLt
                have hp0 : p.1 ≠ 0 := fun h => by
                  have hpe : p = ⟨0, by omega⟩ := Fin.ext h; rw [hpe, hkAdjB_symm, hkAdjB_01] at hp; exact Bool.noConfusion hp
                have hp1 : p.1 ≠ 1 := fun h => by
                  have hpe : p = ⟨1, by omega⟩ := Fin.ext h; rw [hpe, hkAdjB_irrefl] at hp; exact Bool.noConfusion hp
                have hpe : (⟨p.1 - 2 + 2, by omega⟩ : Fin (m + 3)) = p := Fin.ext (show p.1 - 2 + 2 = p.1 by omega)
                refine ⟨⟨p.1 - 2, by omega⟩, ?_, hpe⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.hht.symm, false_and, false_or]
                exact hpe.symm ▸ hp
            rw [if_neg (fun h => T.hht h.1.symm), if_pos ⟨rfl, rfl⟩]
            simp only [LH, hkLapB, Matrix.of_apply, ↓reduceIte]
            congr 1
            exact_mod_cast (by
              convert hd using 2
              ext j; simp [T.hht.symm])
          · have hd : #(univ.filter fun j : Fin (m + 1) =>
                (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = true) ∨
                (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ = true)) = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp [xh, xt]
            simp [xh, xt, hd]
      · have hne : (Sum.inl x : T.V ⊕ Fin (m + 1)) ≠ Sum.inl y := fun h => hxy (Sum.inl.inj h)
        simp only [if_neg hne, if_neg hxy]
        have hzero : (if x = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
            else if x = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.1.trans h1.2.symm) hxy
          · exact absurd (h2.1.trans h2.2.symm) hxy
          · rfl
        rw [hzero, add_zero]
        have hadj_xy : G.G.Adj (Sum.inl x) (Sum.inl y) ↔ T.G.Adj x y := compH_adj T m b hm _ _
        by_cases hA : T.G.Adj x y
        · rw [if_pos (hadj_xy.mpr hA), if_pos hA]
        · rw [if_neg (fun h => hA (hadj_xy.mp h)), if_neg hA]
    · rw [if_neg Sum.inl_ne_inr, zero_add]
      have hne : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨l.1 + 2, by omega⟩ := fun h => by
        have hv : (0 : ℕ) = l.1 + 2 := congrArg Fin.val h; omega
      have hne1 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨l.1 + 2, by omega⟩ := fun h => by
        have hv : (1 : ℕ) = l.1 + 2 := congrArg Fin.val h; omega
      have hadj_iff : G.G.Adj (Sum.inl x) (Sum.inr l) ↔
          (x = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨l.1 + 2, by omega⟩ = true) ∨
          (x = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨l.1 + 2, by omega⟩ = true) := compH_adj T m b hm _ _
      by_cases xh : x = T.h
      · subst xh
        have hne0 : (0 : Fin (m + 3)) ≠ ⟨l.1 + 2, by omega⟩ := fun h => by
          have hv : (0 : ℕ) = l.1 + 2 := congrArg Fin.val h; omega
        simp only [LH, hkLapB, Matrix.of_apply, if_pos rfl, if_neg hne, hadj_iff,
          true_and, T.hht, false_and, or_false, ↓reduceIte, Fin.zero_eta, if_neg hne0]
      · by_cases xt : x = T.t
        · subst xt
          have hne1' : (1 : Fin (m + 3)) ≠ ⟨l.1 + 2, by omega⟩ := fun h => by
            have hv : (1 : ℕ) = l.1 + 2 := congrArg Fin.val h; omega
          simp only [LH, hkLapB, Matrix.of_apply, if_neg xh, if_pos rfl, if_neg hne1, hadj_iff,
            xh, true_and, false_and, false_or, ↓reduceIte, Fin.mk_one, if_neg hne1']
        · simp [hadj_iff, xh, xt]
    · rw [if_neg Sum.inr_ne_inl, zero_add]
      have hne : (⟨k.1 + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨0, by omega⟩ := fun h => by
        have hv : k.1 + 2 = 0 := congrArg Fin.val h; omega
      have hne1 : (⟨k.1 + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun h => by
        have hv : k.1 + 2 = 1 := congrArg Fin.val h; omega
      have hadj_iff : G.G.Adj (Sum.inr k) (Sum.inl y) ↔
          (y = T.h ∧ hkAdjB b ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) ∨
          (y = T.t ∧ hkAdjB b ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ = true) := compH_adj T m b hm _ _
      by_cases yh : y = T.h
      · subst yh
        have hne0 : (⟨k.1 + 2, by omega⟩ : Fin (m + 3)) ≠ 0 := fun h => by
          have hv : k.1 + 2 = 0 := congrArg Fin.val h; omega
        simp only [LH, hkLapB, Matrix.of_apply, if_pos rfl, if_neg hne, hkAdjB_symm, hadj_iff,
          true_and, T.hht, false_and, or_false, ↓reduceIte, Fin.zero_eta, if_neg hne0]
      · by_cases yt : y = T.t
        · subst yt
          have hne1' : (⟨k.1 + 2, by omega⟩ : Fin (m + 3)) ≠ 1 := fun h => by
            have hv : k.1 + 2 = 1 := congrArg Fin.val h; omega
          simp only [LH, hkLapB, Matrix.of_apply, if_neg yh, if_pos rfl, if_neg hne1, hkAdjB_symm, hadj_iff,
            yh, true_and, false_and, false_or, ↓reduceIte, Fin.mk_one, if_neg hne1']
        · simp [hadj_iff, yh, yt]
    · simp only [zero_add]
      by_cases hkl : k = l
      · subst hkl; simp only [LH, hkLapB, Matrix.of_apply, ↓reduceIte]
        have hflt : (univ.filter fun w : T.V ⊕ Fin (m + 1) => G.G.Adj (Sum.inr k) w) =
            (univ.filter (hkAdjB b ⟨k.1 + 2, by omega⟩ ·)).image ι := by
          ext w; rw [Finset.mem_filter, Finset.mem_image]
          rcases w with z | j
          · rw [compH_adj T m b hm]; simp only [Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact ⟨⟨0, by omega⟩, by rwa [hkAdjB_symm], rfl⟩
              · exact ⟨⟨1, by omega⟩, by rwa [hkAdjB_symm], rfl⟩
            · rintro ⟨p, hp, hpeq⟩
              dsimp only [ι] at hpeq
              split_ifs at hpeq with p0 p1
              · left; refine ⟨(Sum.inl.inj hpeq).symm, ?_⟩
                have hpe : p = ⟨0, by omega⟩ := Fin.ext p0; rwa [hpe, hkAdjB_symm] at hp
              · right; refine ⟨(Sum.inl.inj hpeq).symm, ?_⟩
                have hpe : p = ⟨1, by omega⟩ := Fin.ext p1; rwa [hpe, hkAdjB_symm] at hp
          · rw [compH_adj T m b hm]; simp only [Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · intro h; exact ⟨⟨j.1 + 2, by omega⟩, h, rfl⟩
            · rintro ⟨p, hp, hpeq⟩
              dsimp only [ι] at hpeq
              split_ifs at hpeq with p0 p1
              have hv : p.1 - 2 = j.1 := congrArg Fin.val (Sum.inr.inj hpeq)
              have hpe : p = ⟨j.1 + 2, by omega⟩ := Fin.ext (show p.1 = j.1 + 2 by omega)
              rwa [hpe] at hp
        rw [hflt, Finset.card_image_of_injective _ hι_inj]
      · have hne : (Sum.inr k : T.V ⊕ Fin (m + 1)) ≠ Sum.inr l := fun h => hkl (Sum.inr.inj h)
        have hne' : (⟨k.1 + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨l.1 + 2, by omega⟩ := fun h =>
          hkl (Fin.ext (by have hv : k.1 + 2 = l.1 + 2 := congrArg Fin.val h; omega))
        have hadj_iff : G.G.Adj (Sum.inr k) (Sum.inr l) ↔ hkAdjB b ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ = true :=
          compH_adj T m b hm _ _
        simp only [if_neg hne, LH, hkLapB, Matrix.of_apply, if_neg hne']
        by_cases hb : hkAdjB b ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ = true
        · rw [if_pos (hadj_iff.mpr hb), if_pos hb]
        · rw [if_neg (fun h => hb (hadj_iff.mp h)), if_neg hb]
  let LHt := add01Sub (m + 1) * hkLapB b * (add01Sub (m + 1)).transpose
  let hp : Fin (m + 3) := ⟨m + 1, by omega⟩
  let tp : Fin (m + 3) := ⟨m + 2, by omega⟩
  let i1 : Fin (m + 3) := ⟨1, by omega⟩
  have hLHt := add01_conj_hkLapB b hm
  let α := {x : T.V // x ≠ T.h ∧ x ≠ T.t}
  have hLT_det : (LT.submatrix (Subtype.val : {x : T.V // x ≠ T.h} → _) Subtype.val).det = T.vec 0 :=
    (T.vec_eq_det).1.symm
  have hLT_α : (LT.submatrix (Subtype.val : α → _) Subtype.val).det = T.vec 1 := by
    let eα : α ≃ {v : {v : T.V // v ≠ T.h} // v.1 ≠ T.t} :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := Matrix.det_submatrix_equiv_self eα (T.lap.submatrix (Subtype.val : {v : {v : T.V // v ≠ T.h} // v.1 ≠ T.t} → _) Subtype.val)
    rw [T.vec_eq_det.2]
    exact he
  have hLT_row : ∀ x : T.V, ∑ y : T.V, LT x y = 0 := fun x => by
    have h := SimpleGraph.lapMatrix_mulVec_const_eq_zero (R := ℤ) T.G
    have hx := congrFun h x; simpa [Matrix.mulVec, dotProduct] using hx
  have hLT_col : ∀ y : T.V, ∑ x : T.V, LT x y = 0 := fun y => by
    have hsym : ∀ x y, LT x y = LT y x := fun x y => by
      dsimp [LT]; rw [hL_T, hL_T]; by_cases h : x = y
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]; simp [T.G.adj_comm]
    calc ∑ x, LT x y = ∑ x, LT y x := Finset.sum_congr rfl fun x _ => hsym x y
      _ = 0 := hLT_row y
  have hunified : ∀ (keepH : Finset (Fin (m + 1))),
      let S_G : Type := {v : G.V // match v with | .inl _ => True | .inr k => k ∈ keepH}
      let β := {p : Fin (m + 3) // p = 0 ∨ p = 1 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2}
      let β' := {p : Fin (m + 3) // p ≠ 1 ∧ (p = 0 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2)}
      ((G.G.lapMatrix ℤ).submatrix (Subtype.val : S_G → _) Subtype.val).det =
        (LHt.submatrix (Subtype.val : β' → _) Subtype.val).det * T.vec 0 +
        (LHt.submatrix (Subtype.val : β → _) Subtype.val).det * T.vec 1 := by
    intro keepH S_G β β'
    let r₀ : S_G := ⟨Sum.inl T.h, trivial⟩
    let Sadd : Finset S_G := univ.filter fun v => match v.1 with | .inl x => x ≠ T.h | .inr _ => False
    have hr₀_not : r₀ ∉ Sadd := by simp [Sadd, r₀]
    let E : Matrix S_G S_G ℤ := .of fun i j =>
      if i = r₀ ∧ j ∈ Sadd then 1 else if i = j then 1 else 0
    let MG : Matrix S_G S_G ℤ :=
      ((G.G.lapMatrix ℤ) : Matrix (T.V ⊕ Fin (m + 1)) (T.V ⊕ Fin (m + 1)) ℤ).submatrix Subtype.val Subtype.val
    have hconj_eq : (E * MG * E.transpose).det = MG.det :=
      det_add_to_row_col_zero MG r₀ Sadd hr₀_not
    have hsum_add : ∀ (f : S_G → ℤ),
        (∑ x : S_G, (if x = r₀ ∨ x ∈ Sadd then f x else 0)) =
        ∑ x : T.V, f ⟨Sum.inl x, trivial⟩ := fun f => by
      have h1 : (∑ x : S_G, (if x = r₀ ∨ x ∈ Sadd then f x else 0)) =
          ∑ x ∈ univ.filter (fun v : S_G => match v.1 with | .inl _ => True | .inr _ => False), f x := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => ?_
        rcases hv : v.1 with x | k
        · by_cases xh : x = T.h
          · subst xh; have : v = r₀ := Subtype.ext hv; simp [this]
          · have : v ∈ Sadd := by simp [Sadd, hv, xh]
            simp [this]
        · have h1' : v ≠ r₀ := fun h => by have := congrArg Subtype.val h; simp [hv, r₀] at this
          have h2' : v ∉ Sadd := by simp [Sadd, hv]
          simp [h1', h2']
      rw [h1]
      refine Finset.sum_bij (fun v _ => match v.1 with | .inl x => x | .inr _ => T.h)
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          rcases hv₁' : v₁.1 with x₁ | k₁ <;> rcases hv₂' : v₂.1 with x₂ | k₂
          · simp only [hv₁', hv₂'] at heq; exact Subtype.ext (by rw [hv₁', hv₂', heq])
          · exfalso; simp [hv₂'] at hv₂
          · exfalso; simp [hv₁'] at hv₁
          · exfalso; simp [hv₁'] at hv₁)
        (fun x _ => ⟨⟨Sum.inl x, trivial⟩, by simp, rfl⟩)
        (fun v hv => by
          rcases hv' : v.1 with x | k
          · congr 1; exact Subtype.ext hv'
          · exfalso; simp [hv'] at hv)
    have hE_mul : ∀ (M : Matrix S_G S_G ℤ) i j,
        (E * M) i j = if i = r₀ then ∑ x : T.V, M ⟨Sum.inl x, trivial⟩ j else M i j := by
      intro M i j; simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hi : i = r₀
      · subst hi; simp only [true_and, ↓reduceIte]
        rw [← hsum_add (fun x => M x j)]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = r₀
        · subst hx; simp [hr₀_not]
        · by_cases hxs : x ∈ Sadd <;> simp [hx, Ne.symm hx, hxs]
      · rw [if_neg hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hz : ∑ x ∈ univ.erase i, (if i = r₀ ∧ x ∈ Sadd then (1 : ℤ) else if i = x then 1 else 0) * M x j = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [if_neg (fun h => hi h.1), if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
        rw [hz, add_zero, if_neg (fun h => hi h.1), if_pos rfl, one_mul]
    have hmul_ET : ∀ (M : Matrix S_G S_G ℤ) i j,
        (M * E.transpose) i j = if j = r₀ then ∑ y : T.V, M i ⟨Sum.inl y, trivial⟩ else M i j := by
      intro M i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply]
      by_cases hj : j = r₀
      · subst hj; simp only [true_and, ↓reduceIte]
        rw [← hsum_add (fun y => M i y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y = r₀
        · subst hy; simp [hr₀_not]
        · by_cases hys : y ∈ Sadd <;> simp [hy, Ne.symm hy, hys]
      · rw [if_neg hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hz : ∑ y ∈ univ.erase j, M i y * (if j = r₀ ∧ y ∈ Sadd then (1 : ℤ) else if j = y then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            rw [if_neg (fun h => hj h.1), if_neg (Finset.mem_erase.mp hy).1.symm, mul_zero]
        rw [hz, add_zero, if_neg (fun h => hj h.1), if_pos rfl, mul_one]
    let eA : α ⊕ Unit ≃ {x : T.V // x ≠ T.h} :=
      { toFun := fun
          | .inl a => ⟨a.1, a.2.1⟩
          | .inr () => ⟨T.t, T.hht.symm⟩
        invFun := fun x => if ht : x.1 = T.t then Sum.inr () else Sum.inl ⟨x.1, x.2, ht⟩
        left_inv := fun z => by
          rcases z with a | ⟨⟩
          · dsimp only; rw [dif_neg a.2.2]
          · dsimp only; rw [dif_pos rfl]
        right_inv := fun x => by
          by_cases ht : x.1 = T.t
          · dsimp only; rw [dif_pos ht]; exact Subtype.ext ht.symm
          · dsimp only; rw [dif_neg ht] }
    let eB : Unit ⊕ β' ≃ β :=
      { toFun := fun
          | .inl () => ⟨1, Or.inr (Or.inl rfl)⟩
          | .inr p => ⟨p.1, p.2.2.elim Or.inl (fun hk => Or.inr (Or.inr hk))⟩
        invFun := fun p => if h1 : p.1 = 1 then Sum.inl () else
          Sum.inr ⟨p.1, h1, p.2.elim Or.inl (fun h => h.elim (fun he => absurd he h1) Or.inr)⟩
        left_inv := fun z => by
          rcases z with ⟨⟩ | p
          · dsimp only; rw [dif_pos rfl]
          · dsimp only; rw [dif_neg p.2.1]
        right_inv := fun p => by
          by_cases h1 : p.1 = 1
          · dsimp only; rw [dif_pos h1]; exact Subtype.ext h1.symm
          · dsimp only; rw [dif_neg h1] }
    let ψ : (α ⊕ Unit) ⊕ β' ≃ S_G :=
      { toFun := fun
          | .inl (.inl a) => ⟨Sum.inl a.1, trivial⟩
          | .inl (.inr ()) => ⟨Sum.inl T.t, trivial⟩
          | .inr p =>
              if h0 : p.1 = 0 then ⟨Sum.inl T.h, trivial⟩
              else ⟨Sum.inr ⟨p.1.1 - 2, by
                rcases p.2.2 with hp0 | ⟨k, _, hk⟩
                · exact absurd hp0 h0
                · have := k.isLt; omega⟩, by
                rcases p.2.2 with hp0 | ⟨k, hkmem, hk⟩
                · exact absurd hp0 h0
                · have heq : (⟨p.1.1 - 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp only; omega)
                  simpa only [heq] using hkmem⟩
        invFun := fun v =>
          match hv : v.1 with
          | .inl x =>
              if xh : x = T.h then Sum.inr ⟨0, by intro h; have := congrArg Fin.val h; simp at this, Or.inl rfl⟩
              else if xt : x = T.t then Sum.inl (Sum.inr ())
              else Sum.inl (Sum.inl ⟨x, xh, xt⟩)
          | .inr k => Sum.inr ⟨⟨k.1 + 2, by omega⟩,
              by intro h; have hv := congrArg Fin.val h; change k.1 + 2 = 1 at hv; omega,
              Or.inr ⟨k, by simpa [hv] using v.2, rfl⟩⟩
        left_inv := fun z => by
          rcases z with (a | ⟨⟩) | p
          · dsimp only; rw [dif_neg a.2.1, dif_neg a.2.2]
          · dsimp only; rw [dif_neg T.hht.symm, dif_pos rfl]
          · dsimp only; by_cases h0 : p.1 = 0
            · rw [dif_pos h0]; dsimp only; rw [dif_pos rfl]; exact congrArg Sum.inr (Subtype.ext h0.symm)
            · rw [dif_neg h0]; dsimp only; apply congrArg Sum.inr; apply Subtype.ext; apply Fin.ext
              rcases p.2.2 with hp0 | ⟨k, _, hk⟩
              · exact absurd hp0 h0
              · dsimp only; omega
        right_inv := fun v => by
          rcases v with ⟨x | k, hprop⟩
          · dsimp only
            by_cases xh : x = T.h
            · rw [dif_pos xh]; dsimp only; rw [dif_pos rfl]; exact Subtype.ext (congrArg Sum.inl xh.symm)
            · by_cases xt : x = T.t
              · rw [dif_neg xh, dif_pos xt]; exact Subtype.ext (congrArg Sum.inl xt.symm)
              · rw [dif_neg xh, dif_neg xt]
          · dsimp only
            rw [dif_neg (by intro h; have hv := congrArg Fin.val h; change k.1 + 2 = 0 at hv; omega)]
            exact Subtype.ext (congrArg Sum.inr (Fin.ext (by change k.1 + 2 - 2 = k.1; omega))) }
    let A : Matrix (α ⊕ Unit) (α ⊕ Unit) ℤ := (LT.submatrix Subtype.val Subtype.val).submatrix eA eA
    let B : Matrix (Unit ⊕ β') (Unit ⊕ β') ℤ := (LHt.submatrix Subtype.val Subtype.val).submatrix eB eB
    let idxOf : S_G → Fin (m + 3) := fun v =>
      match v.1 with
      | .inl x => if x = T.h then 0 else if x = T.t then 1 else 0
      | .inr k => ⟨k.1 + 2, by omega⟩
    have hsum_h : ∀ (u v : S_G),
        (if u = r₀ then (if v = r₀ then ∑ x : T.V, ∑ y : T.V, MG ⟨.inl x, trivial⟩ ⟨.inl y, trivial⟩
          else ∑ x : T.V, MG ⟨.inl x, trivial⟩ v)
         else if v = r₀ then ∑ y : T.V, MG u ⟨.inl y, trivial⟩
         else MG u v) =
        (if u = r₀ ∨ v = r₀ then (0 : ℤ) else match u.1, v.1 with | .inl x, .inl y => LT x y | _, _ => 0) +
        (if (match u.1 with | .inl x => x = T.h ∨ x = T.t | .inr _ => True) ∧
            (match v.1 with | .inl y => y = T.h ∨ y = T.t | .inr _ => True)
         then LHt (idxOf u) (idxOf v) else 0) := by
      intro u v
      have h0_eq : (0 : Fin (m + 3)) = ⟨0, by omega⟩ := rfl
      have h1_eq : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := rfl
      have hH_sum_T : ∀ (w : T.V ⊕ Fin (m + 1)),
          (∑ x : T.V, match (Sum.inl x : T.V ⊕ Fin (m + 1)), w with
            | .inl x', .inl y' =>
                if x' = T.h ∧ y' = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                else if x' = T.t ∧ y' = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0
            | .inl x', .inr k =>
                if x' = T.h then LH ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩
                else if x' = T.t then LH ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ else 0
            | _, _ => 0) =
          match w with
          | .inl y' => if y' = T.h then LH 0 0 else if y' = T.t then LH 1 1 else 0
          | .inr k => LH 0 ⟨k.1 + 2, by omega⟩ + LH 1 ⟨k.1 + 2, by omega⟩ := by
        intro w; rcases w with y' | k
        · dsimp only
          by_cases yh : y' = T.h
          · subst yh; rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ T.h)]
            have hz : ∑ x ∈ univ.erase T.h,
                (if x = T.h ∧ T.h = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                 else if x = T.t ∧ T.h = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_erase.mp hx).1, T.hht]
            rw [hz, add_zero, if_pos ⟨rfl, rfl⟩]; rfl
          · by_cases yt : y' = T.t
            · subst yt; rw [if_neg yh, if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ T.t)]
              have hz : ∑ x ∈ univ.erase T.t,
                  (if x = T.h ∧ T.t = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                   else if x = T.t ∧ T.t = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_erase.mp hx).1, T.hht.symm]
              rw [hz, add_zero, if_neg (fun h => T.hht h.1.symm), if_pos ⟨rfl, rfl⟩]; rfl
            · rw [if_neg yh, if_neg yt]; exact Finset.sum_eq_zero fun x _ => by simp [yh, yt]
        · dsimp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.h)]
          have hm1 : T.t ∈ univ.erase T.h := Finset.mem_erase.mpr ⟨T.hht.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hm1]
          have hz : ∑ x ∈ (univ.erase T.h).erase T.t,
              (if x = T.h then LH ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩
               else if x = T.t then LH ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
          rw [hz, add_zero, if_pos rfl, if_neg T.hht.symm, if_pos rfl]; rfl
      have hH_sum_T2 : ∀ (u' : T.V ⊕ Fin (m + 1)),
          (∑ y : T.V, match u', (Sum.inl y : T.V ⊕ Fin (m + 1)) with
            | .inl x', .inl y' =>
                if x' = T.h ∧ y' = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                else if x' = T.t ∧ y' = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0
            | .inr k, .inl y' =>
                if y' = T.h then LH ⟨k.1 + 2, by omega⟩ ⟨0, by omega⟩
                else if y' = T.t then LH ⟨k.1 + 2, by omega⟩ ⟨1, by omega⟩ else 0
            | _, _ => 0) =
          match u' with
          | .inl x' => if x' = T.h then LH 0 0 else if x' = T.t then LH 1 1 else 0
          | .inr k => LH ⟨k.1 + 2, by omega⟩ 0 + LH ⟨k.1 + 2, by omega⟩ 1 := by
        intro u'; rcases u' with x' | k
        · dsimp only
          by_cases xh : x' = T.h
          · subst xh; rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ T.h)]
            have hz : ∑ y ∈ univ.erase T.h,
                (if T.h = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                 else if T.h = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_erase.mp hy).1, T.hht]
            rw [hz, add_zero, if_pos ⟨rfl, rfl⟩]; rfl
          · by_cases xt : x' = T.t
            · subst xt; rw [if_neg xh, if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ T.t)]
              have hz : ∑ y ∈ univ.erase T.t,
                  (if T.t = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                   else if T.t = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_erase.mp hy).1, T.hht.symm]
              rw [hz, add_zero, if_neg (fun h => T.hht h.1.symm), if_pos ⟨rfl, rfl⟩]; rfl
            · rw [if_neg xh, if_neg xt]; exact Finset.sum_eq_zero fun y _ => by simp [xh, xt]
        · dsimp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.h)]
          have hm1 : T.t ∈ univ.erase T.h := Finset.mem_erase.mpr ⟨T.hht.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hm1]
          have hz : ∑ y ∈ (univ.erase T.h).erase T.t,
              (if y = T.h then LH ⟨k.1 + 2, by omega⟩ ⟨0, by omega⟩
               else if y = T.t then LH ⟨k.1 + 2, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              simp [(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1]
          rw [hz, add_zero, if_pos rfl, if_neg T.hht.symm, if_pos rfl]; rfl
      have hLH01 : LH 0 1 = 0 := by
        have hne01 : (0 : Fin (m + 3)) ≠ 1 := fun h => by
          have hv := congrArg Fin.val h; simp at hv
        dsimp only [LH, hkLapB, Matrix.of_apply]
        rw [if_neg hne01, ← Fin.zero_eta, ← Fin.mk_one, hkAdjB_01]
        simp
      have hLH10 : LH 1 0 = 0 := by
        have hsym : LH 1 0 = LH 0 1 := hkLapB_symm b 1 0
        rw [hsym]; exact hLH01
      have hMG_eq : ∀ u₁ u₂ : S_G, MG u₁ u₂ = (G.G.lapMatrix ℤ) u₁.1 u₂.1 := fun _ _ => rfl
      by_cases hu : u = r₀ <;> by_cases hv : v = r₀
      · subst hu; subst hv
        simp only [↓reduceIte, true_or, zero_add, r₀, idxOf, LHt, add01Sub_conj_apply, hLH01, hLH10, hMG_eq]
        have hsum_eq : (∑ x : T.V, ∑ y : T.V, (G.G.lapMatrix ℤ) (Sum.inl x) (Sum.inl y)) =
            (∑ x : T.V, ∑ y : T.V, LT x y) +
            ∑ x : T.V, ∑ y : T.V,
              (if x = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
               else if x = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => hLG_split (Sum.inl x) (Sum.inl y)
        rw [hsum_eq]
        have hT0 : ∑ x : T.V, ∑ y : T.V, LT x y = 0 := Finset.sum_eq_zero fun x _ => hLT_row x
        rw [hT0, zero_add, Finset.sum_comm]
        simp_rw [hH_sum_T (Sum.inl _)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.h)]
        have hm1 : T.t ∈ univ.erase T.h := Finset.mem_erase.mpr ⟨T.hht.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hm1]
        have hz : ∑ y ∈ (univ.erase T.h).erase T.t, (if y = T.h then LH 0 0 else if y = T.t then LH 1 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1]
        have hLH01' : hkLapB b 0 1 = 0 := hLH01
        have hLH10' : hkLapB b 1 0 = 0 := hLH10
        simp only [hz, add_zero, if_pos rfl, if_neg T.hht.symm, hLH01', hLH10', zero_add, LH,
          true_and, ↓reduceIte]
      · subst hu
        simp only [↓reduceIte, hv, true_or, zero_add, r₀, idxOf, LHt, add01Sub_conj_apply, hLH01, hLH10, hMG_eq]
        rcases hv' : v.1 with y | k
        · have hyh : y ≠ T.h := fun h => hv (Subtype.ext (by rw [hv', h]))
          have hsum_eq : (∑ x : T.V, (G.G.lapMatrix ℤ) (Sum.inl x) (Sum.inl y)) =
              (∑ x : T.V, LT x y) +
              ∑ x : T.V,
                (if x = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                 else if x = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => hLG_split (Sum.inl x) (Sum.inl y)
          rw [hsum_eq, hLT_col y, zero_add, hH_sum_T (Sum.inl y)]
          have hLH01' : hkLapB b 0 1 = 0 := hLH01
          by_cases hyt : y = T.t <;> simp [hyh, hyt, T.hht.symm, hLH01', LH]
        · have hsum_eq : (∑ x : T.V, (G.G.lapMatrix ℤ) (Sum.inl x) (Sum.inr k)) =
              ∑ x : T.V,
                (if x = T.h then LH ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩
                 else if x = T.t then LH ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ else 0) :=
            Finset.sum_congr rfl fun x _ => (hLG_split (Sum.inl x) (Sum.inr k)).trans (zero_add _)
          rw [hsum_eq, hH_sum_T (Sum.inr k)]; simp [LH]
      · subst hv
        simp only [↓reduceIte, hu, or_true, zero_add, r₀, idxOf, LHt, add01Sub_conj_apply, hLH01, hLH10, hMG_eq]
        rcases hu' : u.1 with x | k
        · have hxh : x ≠ T.h := fun h => hu (Subtype.ext (by rw [hu', h]))
          have hsum_eq : (∑ y : T.V, (G.G.lapMatrix ℤ) (Sum.inl x) (Sum.inl y)) =
              (∑ y : T.V, LT x y) +
              ∑ y : T.V,
                (if x = T.h ∧ y = T.h then LH ⟨0, by omega⟩ ⟨0, by omega⟩
                 else if x = T.t ∧ y = T.t then LH ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => hLG_split (Sum.inl x) (Sum.inl y)
          rw [hsum_eq, hLT_row x, zero_add, hH_sum_T2 (Sum.inl x)]
          have hLH10' : hkLapB b 1 0 = 0 := hLH10
          by_cases hxt : x = T.t <;> simp [hxh, hxt, T.hht.symm, hLH10', LH]
        · have hsum_eq : (∑ y : T.V, (G.G.lapMatrix ℤ) (Sum.inr k) (Sum.inl y)) =
              ∑ y : T.V,
                (if y = T.h then LH ⟨k.1 + 2, by omega⟩ ⟨0, by omega⟩
                 else if y = T.t then LH ⟨k.1 + 2, by omega⟩ ⟨1, by omega⟩ else 0) :=
            Finset.sum_congr rfl fun y _ => (hLG_split (Sum.inr k) (Sum.inl y)).trans (zero_add _)
          rw [hsum_eq, hH_sum_T2 (Sum.inr k)]; simp [LH]
      · simp only [hu, hv, or_self, ↓reduceIte, hMG_eq]
        have hsp : (G.G.lapMatrix ℤ) u.1 v.1 = _ := hLG_split u.1 v.1
        rw [hsp]
        simp only [idxOf, LHt, add01Sub_conj_apply]
        rcases hu' : u.1 with x | k <;> rcases hv' : v.1 with y | l
        · have hxh : x ≠ T.h := fun h => hu (Subtype.ext (by rw [hu', h]))
          have hyh : y ≠ T.h := fun h => hv (Subtype.ext (by rw [hv', h]))
          by_cases hxt : x = T.t <;> by_cases hyt : y = T.t <;> simp [hxh, hyh, hxt, hyt, T.hht.symm, LH]
        · have hxh : x ≠ T.h := fun h => hu (Subtype.ext (by rw [hu', h]))
          by_cases hxt : x = T.t <;> simp [hxh, hxt, T.hht.symm, LH]
        · have hyh : y ≠ T.h := fun h => hv (Subtype.ext (by rw [hv', h]))
          by_cases hyt : y = T.t <;> simp [hyh, hyt, T.hht.symm, LH]
        · simp [LH]
    have hmat_eq : (E * MG * E.transpose).submatrix ψ ψ = Matrix.of fun
        | .inl x, .inl y => A x y + (match x, y with | .inr (), .inr () => B (.inl ()) (.inl ()) | _, _ => 0)
        | .inl (.inr ()), .inr q => B (.inl ()) (.inr q)
        | .inr p, .inl (.inr ()) => B (.inr p) (.inl ())
        | .inr p, .inr q => B (.inr p) (.inr q)
        | _, _ => 0 := by
      ext i j
      rw [Matrix.submatrix_apply, hmul_ET]
      simp_rw [hE_mul]
      have hfin_ge2 : ∀ (p : β'), p.1 ≠ 0 → 2 ≤ p.1.1 := fun p hp0 => by
        rcases p.2.2 with h0 | ⟨k, _, hk⟩
        · exact absurd h0 hp0
        · omega
      have hfin_sub : ∀ (p : β') (hp0 : p.1 ≠ 0),
          (⟨p.1.1 - 2 + 2, by have := p.1.isLt; have := hfin_ge2 p hp0; omega⟩ : Fin (m + 3)) = p.1 := fun p hp0 =>
        Fin.ext (by have := hfin_ge2 p hp0; dsimp only; omega)
      have hcomm : (if ψ j = r₀ then ∑ y : T.V, if ψ i = r₀ then ∑ x : T.V, MG ⟨Sum.inl x, trivial⟩ ⟨Sum.inl y, trivial⟩ else MG (ψ i) ⟨Sum.inl y, trivial⟩
          else if ψ i = r₀ then ∑ x : T.V, MG ⟨Sum.inl x, trivial⟩ (ψ j) else MG (ψ i) (ψ j)) =
          (if ψ i = r₀ then if ψ j = r₀ then ∑ x : T.V, ∑ y : T.V, MG ⟨Sum.inl x, trivial⟩ ⟨Sum.inl y, trivial⟩ else ∑ x : T.V, MG ⟨Sum.inl x, trivial⟩ (ψ j)
          else if ψ j = r₀ then ∑ y : T.V, MG (ψ i) ⟨Sum.inl y, trivial⟩ else MG (ψ i) (ψ j)) := by
        by_cases hi₀ : ψ i = r₀ <;> by_cases hj₀ : ψ j = r₀
        · simp only [hi₀, hj₀, ↓reduceIte]; exact Finset.sum_comm
        · simp [hi₀, hj₀]
        · simp [hi₀, hj₀]
        · simp [hi₀, hj₀]
      rw [hcomm, hsum_h (ψ i) (ψ j)]
      rcases i with (a | ⟨⟩) | p <;> rcases j with (c | ⟨⟩) | q
      · simp only [ψ, Equiv.coe_fn_mk, r₀, Subtype.mk.injEq, Sum.inl.injEq,
          a.2.1, a.2.2, c.2.1, c.2.2, or_self, or_false, false_and, ↓reduceIte,
          add_zero, A, eA, Matrix.submatrix_apply, Matrix.of_apply]
        exact if_neg (by rintro (h | h); exact a.2.1 (Sum.inl.inj (congrArg Subtype.val h)); exact c.2.1 (Sum.inl.inj (congrArg Subtype.val h)))
      · simp only [ψ, Equiv.coe_fn_mk, r₀, Subtype.mk.injEq, Sum.inl.injEq,
          a.2.1, a.2.2, T.hht.symm, or_self, or_false, false_and, ↓reduceIte,
          add_zero, A, eA, Matrix.submatrix_apply, Matrix.of_apply]
        exact if_neg (by rintro (h | h); exact a.2.1 (Sum.inl.inj (congrArg Subtype.val h)); exact T.hht.symm (Sum.inl.inj (congrArg Subtype.val h)))
      · by_cases hq0 : q.1 = 0
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hq0, dif_pos, Subtype.mk.injEq, Sum.inl.injEq,
            a.2.1, a.2.2, or_true, or_false, false_and, ↓reduceIte, add_zero, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hq0, dif_neg, ↓reduceDIte, Subtype.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, a.2.1, a.2.2, or_self, or_false, false_and, ↓reduceIte, add_zero, Matrix.of_apply]
          simp [a.2.1]
      · simp only [ψ, Equiv.coe_fn_mk, r₀, Subtype.mk.injEq, Sum.inl.injEq,
          c.2.1, c.2.2, T.hht.symm, or_self, or_false, and_false, ↓reduceIte,
          add_zero, A, eA, Matrix.submatrix_apply, Matrix.of_apply]
        exact if_neg (by rintro (h | h); exact T.hht.symm (Sum.inl.inj (congrArg Subtype.val h)); exact c.2.1 (Sum.inl.inj (congrArg Subtype.val h)))
      · simp only [ψ, Equiv.coe_fn_mk, r₀, Subtype.mk.injEq, Sum.inl.injEq,
          T.hht.symm, or_self, or_true, and_self, ↓reduceIte, idxOf,
          A, B, eA, eB, Matrix.submatrix_apply, Matrix.of_apply]
        rw [if_neg (fun h => T.hht.symm (Sum.inl.inj (congrArg Subtype.val h)))]
      · by_cases hq0 : q.1 = 0
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hq0, dif_pos, Subtype.mk.injEq, Sum.inl.injEq,
            T.hht.symm, or_true, true_or, and_self, ↓reduceIte, zero_add, idxOf, B, eB,
            Matrix.submatrix_apply, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hq0, dif_neg, ↓reduceDIte, Subtype.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, T.hht.symm, or_self, or_true, and_true, ↓reduceIte, zero_add,
            idxOf, B, eB, hfin_sub q hq0, Matrix.submatrix_apply, Matrix.of_apply]
          simp [T.hht.symm]
      · by_cases hp0 : p.1 = 0
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, dif_pos, Subtype.mk.injEq, Sum.inl.injEq,
            c.2.1, c.2.2, true_or, or_false, and_false, ↓reduceIte, add_zero, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, dif_neg, ↓reduceDIte, Subtype.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, c.2.1, c.2.2, or_self, or_false, and_false, ↓reduceIte, add_zero, Matrix.of_apply]
          simp [c.2.1]
      · by_cases hp0 : p.1 = 0
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, dif_pos, Subtype.mk.injEq, Sum.inl.injEq,
            T.hht.symm, true_or, or_true, and_self, ↓reduceIte, zero_add, idxOf, B, eB,
            Matrix.submatrix_apply, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, dif_neg, ↓reduceDIte, Subtype.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, T.hht.symm, or_self, or_true, true_and, ↓reduceIte, zero_add,
            idxOf, B, eB, hfin_sub p hp0, Matrix.submatrix_apply, Matrix.of_apply]
          simp [T.hht.symm]
      · by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, hq0, dif_pos, true_or, and_self, ↓reduceIte,
            zero_add, idxOf, B, eB, Matrix.submatrix_apply, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, hq0, dif_pos, dif_neg, ↓reduceDIte,
            Subtype.mk.injEq, reduceCtorEq, true_or, and_true, ↓reduceIte,
            zero_add, idxOf, B, eB, hfin_sub q hq0, Matrix.submatrix_apply, Matrix.of_apply]
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, hq0, dif_pos, dif_neg, ↓reduceDIte,
            Subtype.mk.injEq, reduceCtorEq, or_true, true_and, ↓reduceIte,
            zero_add, idxOf, B, eB, hfin_sub p hp0, Matrix.submatrix_apply, Matrix.of_apply]
          simp
        · simp only [ψ, Equiv.coe_fn_mk, r₀, hp0, hq0, dif_neg, ↓reduceDIte,
            Subtype.mk.injEq, reduceCtorEq, or_self, and_self, ↓reduceIte,
            zero_add, idxOf, B, eB, hfin_sub p hp0, hfin_sub q hq0, Matrix.submatrix_apply, Matrix.of_apply]
          simp
    have hAdet : A.det = T.vec 0 := by rw [Matrix.det_submatrix_equiv_self eA _, hLT_det]
    have hAα : (A.submatrix Sum.inl Sum.inl).det = T.vec 1 := hLT_α
    have hBdet : B.det = (LHt.submatrix (Subtype.val : β → _) Subtype.val).det :=
      Matrix.det_submatrix_equiv_self eB _
    have hBβ : (B.submatrix Sum.inr Sum.inr).det = (LHt.submatrix (Subtype.val : β' → _) Subtype.val).det := rfl
    rw [← hconj_eq, ← Matrix.det_submatrix_equiv_self ψ _, hmat_eq]
    have hdov := det_overlap_one A B
    rw [hAdet, hAα, hBdet, hBβ] at hdov
    exact (Eq.trans (congrArg Matrix.det (by ext x y; rfl)) hdov).trans (by ring)
  have ⟨hv0, hv1⟩ := G.vec_eq_det
  ext i; fin_cases i
  · -- Component 0: τ_G = a τ_T + b' f_T
    let keepH : Finset (Fin (m + 1)) := univ.erase ⟨m - 1, by omega⟩
    have hu := hunified keepH
    let eτ : {v : G.V // match v with | .inl _ => True | .inr k => k ∈ keepH} ≃ {v : G.V // v ≠ G.h} :=
      { toFun := fun v => ⟨v.1, by
          rcases hv : v.1 with x | k
          · exact Sum.inl_ne_inr
          · intro hc; have hmem := v.2; rw [hv] at hmem
            have hkh : k = ⟨m - 1, by omega⟩ := Sum.inr.inj hc
            exact (Finset.mem_erase.mp hmem).1 hkh⟩
        invFun := fun v => ⟨v.1, by
          rcases hv : v.1 with x | k
          · trivial
          · exact Finset.mem_erase.mpr ⟨fun hk => v.2 (by rw [hv, hk]; rfl), Finset.mem_univ k⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eβ' : {p : Fin (m + 3) // p ≠ 1 ∧ (p = 0 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2)} ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} :=
      { toFun := fun p => ⟨p.1, ⟨fun h => by
            rcases p.2.2 with h0 | ⟨k, hk, hkv⟩
            · have hv0 : (0 : ℕ) = m + 1 := congrArg Fin.val (h0.symm.trans h); omega
            · have hv1 : p.1.1 = m + 1 := congrArg Fin.val h
              exact (Finset.mem_erase.mp hk).1 (Fin.ext (show k.1 = m - 1 by omega)), p.2.1⟩⟩
        invFun := fun x => ⟨x.1, x.2.2, by
          by_cases h0 : x.1 = 0; · exact Or.inl h0
          · have hlt := x.1.isLt
            have h1' : x.1.1 ≠ 1 := fun h => x.2.2 (Fin.ext h)
            have h0' : x.1.1 ≠ 0 := fun h => h0 (Fin.ext h)
            have hhp : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
            exact Or.inr ⟨⟨x.1.1 - 2, by omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩,
              show x.1.1 = x.1.1 - 2 + 2 by omega⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eβ : {p : Fin (m + 3) // p = 0 ∨ p = 1 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2} ≃ {x : Fin (m + 3) // x ≠ hp} :=
      { toFun := fun p => ⟨p.1, fun h => by
          rcases p.2 with h0 | h1 | ⟨k, hk, hkv⟩
          · have hv0 : (0 : ℕ) = m + 1 := congrArg Fin.val (h0.symm.trans h); omega
          · have hv1 : (1 : ℕ) = m + 1 := congrArg Fin.val (h1.symm.trans h); omega
          · have hv1 : p.1.1 = m + 1 := congrArg Fin.val h
            exact (Finset.mem_erase.mp hk).1 (Fin.ext (show k.1 = m - 1 by omega))⟩
        invFun := fun x => ⟨x.1, by
          by_cases h0 : x.1 = 0; · exact Or.inl h0
          · by_cases h1 : x.1 = 1; · exact Or.inr (Or.inl h1)
            · have hlt := x.1.isLt
              have h0' : x.1.1 ≠ 0 := fun h => h0 (Fin.ext h)
              have h1' : x.1.1 ≠ 1 := fun h => h1 (Fin.ext h)
              have hhp : x.1.1 ≠ m + 1 := fun h => x.2 (Fin.ext h)
              exact Or.inr (Or.inr ⟨⟨x.1.1 - 2, by omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩,
                show x.1.1 = x.1.1 - 2 + 2 by omega⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hL_eq : G.lap.det = ((G.G.lapMatrix ℤ).submatrix (Subtype.val : {v : G.V // match v with | .inl _ => True | .inr k => k ∈ keepH} → _) Subtype.val).det := by
      have h := Matrix.det_submatrix_equiv_self eτ ((G.G.lapMatrix ℤ).submatrix (Subtype.val : {v : G.V // v ≠ G.h} → _) Subtype.val)
      exact h.symm
    have hB'_eq : (LHt.submatrix (Subtype.val : {p : Fin (m + 3) // p ≠ 1 ∧ (p = 0 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2)} → _) Subtype.val).det = hkMatB b 0 0 := by
      have h := Matrix.det_submatrix_equiv_self eβ' (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ i1} → _) Subtype.val)
      rw [← hLHt.1]; exact h
    have hB_eq : (LHt.submatrix (Subtype.val : {p : Fin (m + 3) // p = 0 ∨ p = 1 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2} → _) Subtype.val).det = hkMatB b 0 1 := by
      have h := Matrix.det_submatrix_equiv_self eβ (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp} → _) Subtype.val)
      rw [← hLHt.2.1]; exact h
    change G.vec 0 = _
    rw [hv0, hL_eq, hu, hB'_eq, hB_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hkMatB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · -- Component 1: f_G = c τ_T + d f_T
    let keepH : Finset (Fin (m + 1)) := (univ.erase ⟨m - 1, by omega⟩).erase ⟨m, by omega⟩
    have hu := hunified keepH
    let ef : {v : G.V // match v with | .inl _ => True | .inr k => k ∈ keepH} ≃ {v : {v : G.V // v ≠ G.h} // v.1 ≠ G.t} :=
      { toFun := fun v => ⟨⟨v.1, by
            rcases hv : v.1 with x | k
            · exact Sum.inl_ne_inr
            · intro hc; have hmem := v.2; rw [hv] at hmem
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 (Sum.inr.inj hc)⟩,
          by
            rcases hv : v.1 with x | k
            · exact Sum.inl_ne_inr
            · intro hc; have hmem := v.2; rw [hv] at hmem
              exact (Finset.mem_erase.mp hmem).1 (Sum.inr.inj hc)⟩
        invFun := fun v => ⟨v.1.1, by
          rcases hv : v.1.1 with x | k
          · trivial
          · exact Finset.mem_erase.mpr ⟨fun hk => v.2 (by rw [hv, hk]; rfl),
              Finset.mem_erase.mpr ⟨fun hk => v.1.2 (by rw [hv, hk]; rfl), Finset.mem_univ k⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eβ' : {p : Fin (m + 3) // p ≠ 1 ∧ (p = 0 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2)} ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp ∧ x ≠ i1} :=
      { toFun := fun p => ⟨p.1, ⟨fun h => by
            rcases p.2.2 with h0 | ⟨k, hk, hkv⟩
            · have hv0 : (0 : ℕ) = m + 1 := congrArg Fin.val (h0.symm.trans h); omega
            · have hv1 : p.1.1 = m + 1 := congrArg Fin.val h
              have hkm1 : k.1 = m - 1 := by omega
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext hkm1),
          fun h => by
            rcases p.2.2 with h0 | ⟨k, hk, hkv⟩
            · have hv0 : (0 : ℕ) = m + 2 := congrArg Fin.val (h0.symm.trans h); omega
            · have hv1 : p.1.1 = m + 2 := congrArg Fin.val h
              exact (Finset.mem_erase.mp hk).1 (Fin.ext (show k.1 = m by omega)), p.2.1⟩⟩
        invFun := fun x => ⟨x.1, x.2.2.2, by
          by_cases h0 : x.1 = 0; · exact Or.inl h0
          · have hlt := x.1.isLt
            have h0' : x.1.1 ≠ 0 := fun h => h0 (Fin.ext h)
            have h1' : x.1.1 ≠ 1 := fun h => x.2.2.2 (Fin.ext h)
            have hhp : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
            have htp : x.1.1 ≠ m + 2 := fun h => x.2.2.1 (Fin.ext h)
            exact Or.inr ⟨⟨x.1.1 - 2, by omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m := congrArg Fin.val h; omega,
              Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩⟩,
              show x.1.1 = x.1.1 - 2 + 2 by omega⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eβ : {p : Fin (m + 3) // p = 0 ∨ p = 1 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2} ≃ {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} :=
      { toFun := fun p => ⟨p.1, ⟨fun h => by
            rcases p.2 with h0 | h1 | ⟨k, hk, hkv⟩
            · have hv0 : (0 : ℕ) = m + 1 := congrArg Fin.val (h0.symm.trans h); omega
            · have hv1 : (1 : ℕ) = m + 1 := congrArg Fin.val (h1.symm.trans h); omega
            · have hv1 : p.1.1 = m + 1 := congrArg Fin.val h
              have hkm1 : k.1 = m - 1 := by omega
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext hkm1),
          fun h => by
            rcases p.2 with h0 | h1 | ⟨k, hk, hkv⟩
            · have hv0 : (0 : ℕ) = m + 2 := congrArg Fin.val (h0.symm.trans h); omega
            · have hv1 : (1 : ℕ) = m + 2 := congrArg Fin.val (h1.symm.trans h); omega
            · have hv1 : p.1.1 = m + 2 := congrArg Fin.val h
              have hkm : k.1 = m := by omega
              exact (Finset.mem_erase.mp hk).1 (Fin.ext hkm)⟩⟩
        invFun := fun x => ⟨x.1, by
          by_cases h0 : x.1 = 0; · exact Or.inl h0
          · by_cases h1 : x.1 = 1; · exact Or.inr (Or.inl h1)
            · have hlt := x.1.isLt
              have h0' : x.1.1 ≠ 0 := fun h => h0 (Fin.ext h)
              have h1' : x.1.1 ≠ 1 := fun h => h1 (Fin.ext h)
              have hhp : x.1.1 ≠ m + 1 := fun h => x.2.1 (Fin.ext h)
              have htp : x.1.1 ≠ m + 2 := fun h => x.2.2 (Fin.ext h)
              exact Or.inr (Or.inr ⟨⟨x.1.1 - 2, by omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m := congrArg Fin.val h; omega,
                Finset.mem_erase.mpr ⟨fun h => by have hv : x.1.1 - 2 = m - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩⟩,
                show x.1.1 = x.1.1 - 2 + 2 by omega⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hL_eq : (G.lap.submatrix (Subtype.val : {v : {v : G.V // v ≠ G.h} // v.1 ≠ G.t} → _) Subtype.val).det =
        ((G.G.lapMatrix ℤ).submatrix (Subtype.val : {v : G.V // match v with | .inl _ => True | .inr k => k ∈ keepH} → _) Subtype.val).det := by
      have h := Matrix.det_submatrix_equiv_self ef (G.lap.submatrix (Subtype.val : {v : {v : G.V // v ≠ G.h} // v.1 ≠ G.t} → _) Subtype.val)
      exact h.symm
    have hB'_eq : (LHt.submatrix (Subtype.val : {p : Fin (m + 3) // p ≠ 1 ∧ (p = 0 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2)} → _) Subtype.val).det = hkMatB b 1 0 := by
      have h := Matrix.det_submatrix_equiv_self eβ' (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp ∧ x ≠ i1} → _) Subtype.val)
      rw [← hLHt.2.2.1]; exact h
    have hB_eq : (LHt.submatrix (Subtype.val : {p : Fin (m + 3) // p = 0 ∨ p = 1 ∨ ∃ k ∈ keepH, p.1 = k.1 + 2} → _) Subtype.val).det = hkMatB b 1 1 := by
      have h := Matrix.det_submatrix_equiv_self eβ (LHt.submatrix (Subtype.val : {x : Fin (m + 3) // x ≠ hp ∧ x ≠ tp} → _) Subtype.val)
      rw [← hLHt.2.2.2]; exact h
    change G.vec 1 = _
    rw [hv1, hL_eq, hu, hB'_eq, hB_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hkMatB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

private def applyWalkH (m : ℕ) (hm : 2 ≤ m) : List (Fin m → Bool) → TermG → TermG
  | [], T => T
  | b :: bs, T => compH (applyWalkH m hm bs T) m b hm

private lemma applyWalkH_card (m : ℕ) (hm : 2 ≤ m) (w : List (Fin m → Bool)) (T : TermG) :
    Fintype.card (applyWalkH m hm w T).V = Fintype.card T.V + (m + 1) * w.length := by
  induction w with
  | nil => simp only [applyWalkH, List.length_nil, mul_zero, add_zero]; exact Fintype.card_congr (Equiv.refl _)
  | cons b bs ih =>
    change Fintype.card ((applyWalkH m hm bs T).V ⊕ Fin (m + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih, List.length_cons]; ring

private lemma applyWalkH_vec (m : ℕ) (hm : 2 ≤ m) (w : List (Fin m → Bool)) (T : TermG) :
    (applyWalkH m hm w T).vec = (w.map hkMatB).prod.mulVec T.vec := by
  induction w with
  | nil => simp [applyWalkH]
  | cons b bs ih =>
    change (compH (applyWalkH m hm bs T) m b hm).vec = _
    rw [compH_vec, ih, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

end R11H1R1H3Comp


open Classical OMA.R11H1R1H3Proof in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1.H3 := by
  intro m N₁ N₂ d s₀ S₁ S₂ w hm hN₁ hN₂ hd hs₀ hc1 hc2
  let B₁ : TermG := baseBlock (d := d) S₁ hN₁ hs₀
  let B₂ : TermG := baseBlock (d := d) S₂ hN₂ hs₀
  let E₁ : TermG := applyWalkH m hm w B₁
  let t₂L : B₂.V := Sum.inl ⟨0, by omega⟩
  have ht₂L : t₂L ≠ B₂.h := Sum.inl_ne_inr
  have hLR : t₂L ≠ B₂.t := fun hc => by
    have := congrArg Fin.val (Sum.inl.inj hc)
    dsimp [t₂L, B₂, baseBlock] at this; omega
  let Gtot : TermG := glueG E₁ B₂ t₂L ht₂L hLR
  have hcard : Fintype.card Gtot.V = N₁ + (m + 1) * w.length + N₂ + 2 * s₀ - 1 := by
    have hE1 : Fintype.card E₁.V = N₁ + s₀ + (m + 1) * w.length := by
      rw [applyWalkH_card]
      have hB1 : Fintype.card B₁.V = N₁ + s₀ := by
        change Fintype.card (Fin N₁ ⊕ (Fin (s₀ - 1) ⊕ Unit)) = N₁ + s₀
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega
      omega
    have hB2 : Fintype.card B₂.V = N₂ + s₀ := by
      change Fintype.card (Fin N₂ ⊕ (Fin (s₀ - 1) ⊕ Unit)) = N₂ + s₀
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega
    have h1 : Fintype.card {v : E₁.V // v ≠ E₁.h} = Fintype.card E₁.V - 1 := Fintype.card_subtype_compl _
    have h2 : Fintype.card {v : B₂.V // v ≠ B₂.h} = Fintype.card B₂.V - 1 := Fintype.card_subtype_compl _
    have htot : Fintype.card Gtot.V = Fintype.card {v : E₁.V // v ≠ E₁.h} + Fintype.card {v : B₂.V // v ≠ B₂.h} + 1 := by
      change Fintype.card ({v : E₁.V // v ≠ E₁.h} ⊕ ({v : B₂.V // v ≠ B₂.h} ⊕ Unit)) = _
      rw [Fintype.card_sum, Fintype.card_sum, show Fintype.card Unit = 1 from rfl]; omega
    have hE1_pos : 1 ≤ Fintype.card E₁.V := by rw [hE1]; omega
    have hB2_pos : 1 ≤ Fintype.card B₂.V := by rw [hB2]; omega
    omega
  obtain ⟨G, h, t, hht, hτ_eq, hF_eq⟩ := transport_to_fin Gtot _ hcard
  obtain ⟨h100, h101, _, _⟩ := baseBlock_minors (d := d) S₁ hN₁ hs₀ hc1
  obtain ⟨h200, h201, h210, h211⟩ := baseBlock_minors (d := d) S₂ hN₂ hs₀ hc2
  have ⟨hE1_0, hE1_1⟩ := E₁.vec_eq_det
  have ⟨hB1_0, hB1_1⟩ := B₁.vec_eq_det
  have hB1vec : B₁.vec = ![((Matrix.of fun (a b : Fin N₁ ⊕ Fin (s₀ - 1)) =>
      match a, b with
      | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N₁ then 0 else 1)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
      | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ i then -1 else 0
      | .inr k, .inl j => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ j then -1 else 0
      | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N₁ => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ i).card : ℤ) else 0).submatrix
      (Sum.map (fun x : Fin (N₁ - 0 - 0) => ⟨x.1 + 0, by omega⟩) id)
      (Sum.map (fun x : Fin (N₁ - 0 - 0) => ⟨x.1 + 0, by omega⟩) id)).det,
    ((Matrix.of fun (a b : Fin N₁ ⊕ Fin (s₀ - 1)) =>
      match a, b with
      | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N₁ then 0 else 1)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
      | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ i then -1 else 0
      | .inr k, .inl j => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ j then -1 else 0
      | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N₁ => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S₁ i).card : ℤ) else 0).submatrix
      (Sum.map (fun x : Fin (N₁ - 0 - 1) => ⟨x.1 + 0, by omega⟩) id)
      (Sum.map (fun x : Fin (N₁ - 0 - 1) => ⟨x.1 + 0, by omega⟩) id)).det] := by
    ext i; fin_cases i
    · exact hB1_0.trans h100
    · exact hB1_1.trans h101
  have hB1vec_R9 : B₁.vec = ![R9_minor (d := d) S₁ hs₀ 0 0 (by omega), R9_minor (d := d) S₁ hs₀ 0 1 (by omega)] := by
    rw [hB1vec]; ext i; fin_cases i
    · exact baseBlock_minor_eq_R9 (d := d) S₁ hN₁ hs₀ 0 0 (by omega) _ (fun _ _ => rfl)
    · exact baseBlock_minor_eq_R9 (d := d) S₁ hN₁ hs₀ 0 1 (by omega) _ (fun _ _ => rfl)
  have h200_R9 := h200.trans (baseBlock_minor_eq_R9 (d := d) S₂ hN₂ hs₀ 0 0 (by omega) _ (fun _ _ => rfl))
  have h201_R9 := h201.trans (baseBlock_minor_eq_R9 (d := d) S₂ hN₂ hs₀ 0 1 (by omega) _ (fun _ _ => rfl))
  have h210_R9 := h210.trans (baseBlock_minor_eq_R9 (d := d) S₂ hN₂ hs₀ 1 0 (by omega) _ (fun _ _ => rfl))
  have h211_R9 := h211.trans (baseBlock_minor_eq_R9 (d := d) S₂ hN₂ hs₀ 1 1 (by omega) _ (fun _ _ => rfl))
  have hE1v := applyWalkH_vec m hm w B₁
  have hR9_eq : ∀ {N : ℕ} (S : Fin N → Finset (Fin s₀)) (a b : ℕ) (hab : a + b ≤ N),
      R9_minor (d := d) S hs₀ a b hab =
        (((Matrix.of fun (x y : Fin N ⊕ Fin (s₀ - 1)) => match x, y with
          | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1)
              else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
          | .inl i, .inr k => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i then -1 else 0
          | .inr k, .inl i => if (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i then -1 else 0
          | .inr k, .inr e => if k = e then ((Finset.univ.filter fun i : Fin N => (⟨k.1 + 1, by omega⟩ : Fin s₀) ∈ S i).card : ℤ) else 0) :
            Matrix (Fin N ⊕ Fin (s₀ - 1)) (Fin N ⊕ Fin (s₀ - 1)) ℤ).submatrix
          (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)
          (Sum.map (fun x : Fin (N - a - b) => ⟨x.1 + a, by omega⟩) id)).det := by
    intro N S a b hab; dsimp only [R9_minor]
    congr 1; ext u v; rcases u with u | u <;> rcases v with v | v <;> simp only [Matrix.submatrix_apply, Matrix.of_apply, Sum.map_inl, Sum.map_inr, id_eq]
  have hhm_eq : ∀ b : Fin m → Bool, hkMatB b = (
    let adj (i j : Fin (m + 3)) : Bool :=
      if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)
    let L : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
      if i = j then ((Finset.univ.filter (adj i ·)).card : ℤ) else if adj i j then -1 else 0
    let dl {k} (f : Fin k → Fin (m + 3)) := (L.submatrix f f).det
    let s (i : Fin m) : Finset (Fin (m + 3)) :=
      if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
    ![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
      ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]) := fun b => rfl
  refine ⟨G, h, t, hht, ?_, ?_⟩
  · rw [hτ_eq, (Gtot.vec_eq_det).1]
    have hlap := glueG_lap_eq E₁ B₂ t₂L ht₂L hLR
    have hdet := glue_det E₁.lap ⟨E₁.t, E₁.hht.symm⟩ B₂.lap ⟨t₂L, ht₂L⟩
    let eτ : {v : E₁.V // v ≠ E₁.h} ⊕ {v : B₂.V // v ≠ B₂.h} ≃ {v : Gtot.V // v ≠ Gtot.h} :=
      { toFun := fun
          | .inl x => ⟨Sum.inl x, Sum.inl_ne_inr⟩
          | .inr y => ⟨Sum.inr (Sum.inl y), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩
        invFun := fun v => match hv : v.1 with
          | .inl x => Sum.inl x
          | .inr (.inl y) => Sum.inr y
          | .inr (.inr ()) => absurd hv v.2
        left_inv := fun x => by rcases x with x | y <;> rfl
        right_inv := fun v => by rcases v with ⟨x | (y | ⟨⟩), hv⟩ <;> [rfl; rfl; exact absurd rfl hv] }
    rw [← Matrix.det_submatrix_equiv_self eτ Gtot.lap]
    have hlap' : Gtot.lap.submatrix eτ eτ =
        Matrix.fromBlocks (E₁.lap + Matrix.single ⟨E₁.t, E₁.hht.symm⟩ ⟨E₁.t, E₁.hht.symm⟩ 1)
          (Matrix.of fun i j => if i = ⟨E₁.t, E₁.hht.symm⟩ ∧ j = ⟨t₂L, ht₂L⟩ then -1 else 0)
          (Matrix.of fun i j => if i = ⟨t₂L, ht₂L⟩ ∧ j = ⟨E₁.t, E₁.hht.symm⟩ then -1 else 0)
          (B₂.lap + Matrix.single ⟨t₂L, ht₂L⟩ ⟨t₂L, ht₂L⟩ 1) := by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · exact congrFun (congrFun hlap (Sum.inl i)) (Sum.inl j)
      · exact congrFun (congrFun hlap (Sum.inl i)) (Sum.inr j)
      · exact congrFun (congrFun hlap (Sum.inr i)) (Sum.inl j)
      · exact congrFun (congrFun hlap (Sum.inr i)) (Sum.inr j)
    rw [hlap', hdet]
    rw [h200_R9]
    rw [show (B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v ≠ ⟨t₂L, ht₂L⟩} → _) Subtype.val).det =
        (B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).det from by
      let eqv2 : {v : {v : B₂.V // v ≠ B₂.h} // v ≠ ⟨t₂L, ht₂L⟩} ≃ {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ Sum.inl ⟨0, by omega⟩} :=
        { toFun := fun v => ⟨v.1, fun hc => v.2 (Subtype.ext hc)⟩
          invFun := fun v => ⟨v.1, fun hc => v.2 (congrArg Subtype.val hc)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsub2 : (B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).submatrix eqv2 eqv2 = B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v ≠ ⟨t₂L, ht₂L⟩} → _) Subtype.val := rfl
      rw [← hsub2, Matrix.det_submatrix_equiv_self eqv2]]
    rw [h210_R9]
    have hE1_1' : (E₁.lap.submatrix (Subtype.val : {v : {v : E₁.V // v ≠ E₁.h} // v.1 ≠ E₁.t} → _) Subtype.val).det = E₁.vec 1 := hE1_1.symm
    have hE1_0' : E₁.lap.det = E₁.vec 0 := hE1_0.symm
    rw [show (E₁.lap.submatrix (Subtype.val : {v : {v : E₁.V // v ≠ E₁.h} // v ≠ ⟨E₁.t, E₁.hht.symm⟩} → _) Subtype.val).det = E₁.vec 1 from by
      let eqv1 : {v : {v : E₁.V // v ≠ E₁.h} // v ≠ ⟨E₁.t, E₁.hht.symm⟩} ≃ {v : {v : E₁.V // v ≠ E₁.h} // v.1 ≠ E₁.t} :=
        { toFun := fun v => ⟨v.1, fun hc => v.2 (Subtype.ext hc)⟩
          invFun := fun v => ⟨v.1, fun hc => v.2 (congrArg Subtype.val hc)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Matrix.det_submatrix_equiv_self eqv1 (E₁.lap.submatrix Subtype.val Subtype.val)).trans hE1_1']
    rw [hE1_0', hE1v, hB1vec_R9]
    rw [hR9_eq S₁ 0 0 (by omega), hR9_eq S₁ 0 1 (by omega), hR9_eq S₂ 0 0 (by omega), hR9_eq S₂ 1 0 (by omega)]
    rw [show w.map hkMatB = w.map _ from List.map_congr_left fun b _ => hhm_eq b]
    dsimp only
    convert rfl using 5 <;> rfl
  · rw [hF_eq, (Gtot.vec_eq_det).2]
    let V₁ := {v : E₁.V // v ≠ E₁.h}
    let V₂ := {v : B₂.V // v ≠ B₂.h}
    let V₂' := {v : V₂ // v.1 ≠ B₂.t}
    let eR : V₁ ⊕ V₂' ≃ {v : {v : Gtot.V // v ≠ Gtot.h} // v.1 ≠ Gtot.t} :=
      { toFun := fun
          | .inl x => ⟨⟨Sum.inl x, Sum.inl_ne_inr⟩, Sum.inl_ne_inr⟩
          | .inr y => ⟨⟨Sum.inr (Sum.inl y.1), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩,
              fun hc => y.2 (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hc)))⟩
        invFun := fun v => match hv : v.1.1 with
          | .inl x => Sum.inl x
          | .inr (.inl y) => Sum.inr ⟨y, fun hc => v.2 (by
              simp only [hv, Gtot, glueG]; congr 2; exact Subtype.ext hc)⟩
          | .inr (.inr ()) => absurd hv v.1.2
        left_inv := fun x => by rcases x with x | y <;> rfl
        right_inv := fun v => by rcases v with ⟨⟨x | (y | ⟨⟩), hv1⟩, hv2⟩ <;> [rfl; rfl; exact absurd rfl hv1] }
    let t₂L' : V₂' := ⟨⟨t₂L, ht₂L⟩, hLR⟩
    let L₂' : Matrix V₂' V₂' ℤ := B₂.lap.submatrix Subtype.val Subtype.val
    have hlapF : (Gtot.lap.submatrix
        (Subtype.val : {v : {v : Gtot.V // v ≠ Gtot.h} // v.1 ≠ Gtot.t} → _) Subtype.val).submatrix eR eR =
        Matrix.fromBlocks (E₁.lap + Matrix.single ⟨E₁.t, E₁.hht.symm⟩ ⟨E₁.t, E₁.hht.symm⟩ 1)
          (Matrix.of fun i j => if i = ⟨E₁.t, E₁.hht.symm⟩ ∧ j = t₂L' then -1 else 0)
          (Matrix.of fun i j => if i = t₂L' ∧ j = ⟨E₁.t, E₁.hht.symm⟩ then -1 else 0)
          (L₂' + Matrix.single t₂L' t₂L' 1) := by
      have hlap := glueG_lap_eq E₁ B₂ t₂L ht₂L hLR
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · exact congrFun (congrFun hlap (Sum.inl i)) (Sum.inl j)
      · have h : Gtot.lap ⟨Sum.inl i, Sum.inl_ne_inr⟩ ⟨Sum.inr (Sum.inl j.1), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩ =
            if i = ⟨E₁.t, E₁.hht.symm⟩ ∧ j.1 = ⟨t₂L, ht₂L⟩ then -1 else 0 :=
          congrFun (congrFun hlap (Sum.inl i)) (Sum.inr j.1)
        refine h.trans ?_
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        by_cases hc : i = ⟨E₁.t, E₁.hht.symm⟩ ∧ j = t₂L'
        · rw [if_pos hc, if_pos ⟨hc.1, congrArg Subtype.val hc.2⟩]
        · rw [if_neg hc, if_neg (fun ⟨a, b⟩ => hc ⟨a, Subtype.ext b⟩)]
      · have h : Gtot.lap ⟨Sum.inr (Sum.inl i.1), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩ ⟨Sum.inl j, Sum.inl_ne_inr⟩ =
            if i.1 = ⟨t₂L, ht₂L⟩ ∧ j = ⟨E₁.t, E₁.hht.symm⟩ then -1 else 0 :=
          congrFun (congrFun hlap (Sum.inr i.1)) (Sum.inl j)
        refine h.trans ?_
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        by_cases hc : i = t₂L' ∧ j = ⟨E₁.t, E₁.hht.symm⟩
        · rw [if_pos hc, if_pos ⟨congrArg Subtype.val hc.1, hc.2⟩]
        · rw [if_neg hc, if_neg (fun ⟨a, b⟩ => hc ⟨Subtype.ext a, b⟩)]
      · have h : Gtot.lap ⟨Sum.inr (Sum.inl i.1), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩
            ⟨Sum.inr (Sum.inl j.1), fun hc => Sum.inl_ne_inr (Sum.inr.inj hc)⟩ =
            B₂.lap i.1 j.1 + if (⟨t₂L, ht₂L⟩ : V₂) = i.1 ∧ ⟨t₂L, ht₂L⟩ = j.1 then 1 else 0 :=
          congrFun (congrFun hlap (Sum.inr i.1)) (Sum.inr j.1)
        refine h.trans ?_
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.single_apply, L₂', t₂L']
        congr 1
        by_cases hc : (⟨⟨t₂L, ht₂L⟩, hLR⟩ : V₂') = i ∧ (⟨⟨t₂L, ht₂L⟩, hLR⟩ : V₂') = j
        · rw [if_pos hc, if_pos ⟨congrArg Subtype.val hc.1, congrArg Subtype.val hc.2⟩]
        · rw [if_neg hc, if_neg (fun ⟨a, b⟩ => hc ⟨Subtype.ext a, Subtype.ext b⟩)]
    rw [← Matrix.det_submatrix_equiv_self eR _, hlapF, glue_det E₁.lap ⟨E₁.t, E₁.hht.symm⟩ L₂' t₂L']
    have hE1_1' : (E₁.lap.submatrix (Subtype.val : {v : {v : E₁.V // v ≠ E₁.h} // v ≠ ⟨E₁.t, E₁.hht.symm⟩} → _) Subtype.val).det = E₁.vec 1 := by
      let eqv1 : {v : {v : E₁.V // v ≠ E₁.h} // v ≠ ⟨E₁.t, E₁.hht.symm⟩} ≃ {v : {v : E₁.V // v ≠ E₁.h} // v.1 ≠ E₁.t} :=
        { toFun := fun v => ⟨v.1, fun hc => v.2 (Subtype.ext hc)⟩
          invFun := fun v => ⟨v.1, fun hc => v.2 (congrArg Subtype.val hc)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsub : (E₁.lap.submatrix (Subtype.val : {v : {v : E₁.V // v ≠ E₁.h} // v.1 ≠ E₁.t} → _) Subtype.val).submatrix eqv1 eqv1 = E₁.lap.submatrix (Subtype.val : {v : {v : E₁.V // v ≠ E₁.h} // v ≠ ⟨E₁.t, E₁.hht.symm⟩} → _) Subtype.val := rfl
      rw [← hsub, Matrix.det_submatrix_equiv_self eqv1, hE1_1]
    rw [show E₁.lap.det = E₁.vec 0 from hE1_0.symm, hE1_1', hE1v, hB1vec_R9]
    have hL2' : L₂'.det = (B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} → _) Subtype.val).det := rfl
    have hL2'' : (L₂'.submatrix (Subtype.val : {v : V₂' // v ≠ t₂L'} → V₂') Subtype.val).det =
        ((B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} → _) Subtype.val).submatrix
          (Subtype.val : {v : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} // v.1.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).det := by
      let eqv2 : {v : V₂' // v ≠ t₂L'} ≃ {v : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} // v.1.1 ≠ Sum.inl ⟨0, by omega⟩} :=
        { toFun := fun v => ⟨v.1, fun hc => v.2 (Subtype.ext (Subtype.ext hc))⟩
          invFun := fun v => ⟨v.1, fun hc => v.2 (congrArg (fun x : V₂' => x.1.1) hc)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsub2 : ((B₂.lap.submatrix (Subtype.val : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} → _) Subtype.val).submatrix (Subtype.val : {v : {v : {v : B₂.V // v ≠ B₂.h} // v.1 ≠ B₂.t} // v.1.1 ≠ Sum.inl ⟨0, by omega⟩} → _) Subtype.val).submatrix eqv2 eqv2 = L₂'.submatrix (Subtype.val : {v : V₂' // v ≠ t₂L'} → V₂') Subtype.val := rfl
      rw [← hsub2, Matrix.det_submatrix_equiv_self eqv2]
    rw [hL2', hL2'', h201_R9, h211_R9]
    rw [hR9_eq S₁ 0 0 (by omega), hR9_eq S₁ 0 1 (by omega), hR9_eq S₂ 0 1 (by omega), hR9_eq S₂ 1 1 (by omega)]
    rw [show w.map hkMatB = w.map _ from List.map_congr_left fun b _ => hhm_eq b]
    dsimp only
    convert rfl using 5 <;> rfl
