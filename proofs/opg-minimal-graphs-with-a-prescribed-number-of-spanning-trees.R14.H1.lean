import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H1
-- Graph-theoretic realization of the (2r + 2)-vertex Twin-Signed Graph G(H₀; rc, x, σ) + e*
-- with symmetric terminal t*, proved via the weighted Kirchhoff matrix-tree theorem,
-- 1-step Schur complement eliminating t*, and Hadamard block-diagonalization U = [[I, I], [I, -I]].

namespace OMA.R14H1Proof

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


section TwinSigned

open Classical

private lemma det_updateRow_single_self {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V R) (t : V) :
    (Matrix.updateRow L t (Pi.single t (1 : R))).det =
      (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e0 : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let e : V ≃ Fin (n + 1) := e0.trans (Equiv.swap (e0 t) (Fin.last n))
  have het : e t = Fin.last n := by simp [e]
  have hsub : (Matrix.updateRow L t (Pi.single t (1 : R))).det =
      ((Matrix.updateRow L t (Pi.single t (1 : R))).submatrix e.symm e.symm).det :=
    (Matrix.det_submatrix_equiv_self e.symm _).symm
  rw [hsub]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L.submatrix e.symm e.symm
  have hmat : (Matrix.updateRow L t (Pi.single t (1 : R))).submatrix e.symm e.symm =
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
    have hsign : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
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
    have hmat_phi : (Matrix.updateRow A (Fin.last n) (Pi.single (Fin.last n) (1 : R))).submatrix
        (Fin.last n).succAbove (Fin.last n).succAbove =
        (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).submatrix φ φ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, φ, Equiv.coe_fn_mk]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]; rfl
    rw [hmat_phi, Matrix.det_submatrix_equiv_self]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_add_diag_single {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V R) (t : V) :
    (L + Matrix.single t t (1 : R)).det =
      L.det + (L.submatrix (Subtype.val : {v : V // v ≠ t} → V) Subtype.val).det := by
  classical
  have hrow : L + Matrix.single t t (1 : R) = Matrix.updateRow L t (L t + Pi.single t 1) := by
    ext i j
    by_cases hi : i = t
    · subst hi; simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow_ne hi, Matrix.single_apply, Ne.symm hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, det_updateRow_single_self]

private lemma two_mul_det_twin_add_e00 {r : ℕ} (i0 : Fin r) (A B : Matrix (Fin r) (Fin r) ℚ) :
    2 * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) (1 : ℚ)).det =
      (2 * (A + B).det + ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) * (A - B).det +
      (A + B).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det := by
  classical
  let U : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ := Matrix.fromBlocks 1 1 1 (-1)
  have hUU : U * U = (2 : ℚ) • (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ) := by
    dsimp [U]
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hUdet : U.det * U.det = (2 : ℚ) ^ (2 * r) := by
    rw [← Matrix.det_mul, hUU, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_sum, Fintype.card_fin, two_mul]
  let E : Matrix (Fin r) (Fin r) ℚ := Matrix.single i0 i0 (1 : ℚ)
  have hE_eq : Matrix.single (Sum.inl i0 : Fin r ⊕ Fin r) (Sum.inl i0) (1 : ℚ) =
      Matrix.fromBlocks E (0 : Matrix (Fin r) (Fin r) ℚ) 0 0 := by
    ext (i | i) (j | j) <;> simp [E, Matrix.single_apply]
  let D0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ :=
    Matrix.fromBlocks ((2 : ℚ) • (A + B)) 0 0 ((2 : ℚ) • (A - B))
  let W : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ :=
    Matrix.fromBlocks ((2 : ℚ) • (A + B) + E) E E ((2 : ℚ) • (A - B) + E)
  have hW : U * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1) * U = W := by
    rw [hE_eq, Matrix.fromBlocks_add]
    dsimp [U, W]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;> ring
  let v : (Fin r ⊕ Fin r) → ℚ := Pi.single (Sum.inl i0) 1 + Pi.single (Sum.inr i0) 1
  let M1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ :=
    Matrix.updateRow D0 (Sum.inl i0) (D0 (Sum.inl i0) + v)
  have hW_upd : W = Matrix.updateRow M1 (Sum.inr i0) (M1 (Sum.inr i0) + v) := by
    ext (i | i) (j | j)
    · have hne : (Sum.inl i : Fin r ⊕ Fin r) ≠ Sum.inr i0 := Sum.inl_ne_inr
      rw [Matrix.updateRow_ne hne]
      by_cases hi : i = i0
      · subst hi
        simp [W, M1, D0, E, v, Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
      · have hne2 : (Sum.inl i : Fin r ⊕ Fin r) ≠ Sum.inl i0 := fun h => hi (Sum.inl.inj h)
        simp [W, M1, D0, E, Matrix.updateRow_ne hne2, Matrix.single_apply, Ne.symm hi]
    · have hne : (Sum.inl i : Fin r ⊕ Fin r) ≠ Sum.inr i0 := Sum.inl_ne_inr
      rw [Matrix.updateRow_ne hne]
      by_cases hi : i = i0
      · subst hi
        simp [W, M1, D0, E, v, Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
      · have hne2 : (Sum.inl i : Fin r ⊕ Fin r) ≠ Sum.inl i0 := fun h => hi (Sum.inl.inj h)
        simp [W, M1, D0, E, Matrix.updateRow_ne hne2, Matrix.single_apply, Ne.symm hi]
    · by_cases hi : i = i0
      · rw [hi]
        have hne2 : (Sum.inr i0 : Fin r ⊕ Fin r) ≠ Sum.inl i0 := Sum.inr_ne_inl
        simp [W, M1, D0, E, v, Matrix.updateRow_self, Matrix.updateRow_ne hne2,
          Matrix.single_apply, Pi.single_apply, eq_comm]
      · have hne1 : (Sum.inr i : Fin r ⊕ Fin r) ≠ Sum.inr i0 := fun h => hi (Sum.inr.inj h)
        have hne2 : (Sum.inr i : Fin r ⊕ Fin r) ≠ Sum.inl i0 := Sum.inr_ne_inl
        simp [W, M1, D0, E, Matrix.updateRow_ne hne1, Matrix.updateRow_ne hne2,
          Matrix.single_apply, Ne.symm hi]
    · by_cases hi : i = i0
      · rw [hi]
        have hne2 : (Sum.inr i0 : Fin r ⊕ Fin r) ≠ Sum.inl i0 := Sum.inr_ne_inl
        simp [W, M1, D0, E, v, Matrix.updateRow_self, Matrix.updateRow_ne hne2,
          Matrix.single_apply, Pi.single_apply, eq_comm]
      · have hne1 : (Sum.inr i : Fin r ⊕ Fin r) ≠ Sum.inr i0 := fun h => hi (Sum.inr.inj h)
        have hne2 : (Sum.inr i : Fin r ⊕ Fin r) ≠ Sum.inl i0 := Sum.inr_ne_inl
        simp [W, M1, D0, E, Matrix.updateRow_ne hne1, Matrix.updateRow_ne hne2,
          Matrix.single_apply, Ne.symm hi]
  have hM1_swap : Matrix.updateRow M1 (Sum.inr i0) v =
      Matrix.updateRow (Matrix.updateRow D0 (Sum.inr i0) v) (Sum.inl i0)
        ((Matrix.updateRow D0 (Sum.inr i0) v) (Sum.inl i0) + v) := by
    ext u w
    by_cases hu1 : u = Sum.inl i0
    · subst hu1
      simp [M1, Matrix.updateRow_self, Matrix.updateRow_ne Sum.inl_ne_inr]
    · by_cases hu2 : u = Sum.inr i0
      · subst hu2
        simp [M1, Matrix.updateRow_self, Matrix.updateRow_ne Sum.inr_ne_inl]
      · simp [M1, Matrix.updateRow_ne hu1, Matrix.updateRow_ne hu2]
  have hzero : (Matrix.updateRow (Matrix.updateRow D0 (Sum.inr i0) v) (Sum.inl i0) v).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := Sum.inl i0) (j := Sum.inr i0) Sum.inl_ne_inr
    ext w
    simp [Matrix.updateRow_self, Matrix.updateRow_ne Sum.inr_ne_inl]
  have hW_det : W.det =
      D0.det + (Matrix.updateRow D0 (Sum.inl i0) v).det + (Matrix.updateRow D0 (Sum.inr i0) v).det := by
    have hM1_det : M1.det = D0.det + (Matrix.updateRow D0 (Sum.inl i0) v).det := by
      dsimp [M1]; rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    have hsw : (Matrix.updateRow M1 (Sum.inr i0) v).det = (Matrix.updateRow D0 (Sum.inr i0) v).det := by
      rw [hM1_swap, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hzero, add_zero]
    rw [hW_upd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hM1_det, hsw]
  have hcard_sub : Fintype.card {i : Fin r // i ≠ i0} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hD0_det : D0.det = (2 : ℚ) ^ r * (A + B).det * ((2 : ℚ) ^ r * (A - B).det) := by
    dsimp [D0]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
  have hM10_eq : Matrix.updateRow D0 (Sum.inl i0) v =
      Matrix.fromBlocks (Matrix.updateRow ((2 : ℚ) • (A + B)) i0 (Pi.single i0 1)) E 0 ((2 : ℚ) • (A - B)) := by
    ext (i | i) (j | j)
    · by_cases hi : i = i0
      · subst hi; simp [D0, v, Matrix.updateRow_self, Pi.single_apply]
      · simp [D0, Matrix.updateRow_ne hi, Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h))]
    · by_cases hi : i = i0
      · subst hi; simp [D0, E, v, Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
      · simp [D0, E, Matrix.updateRow_ne (fun h => hi (Sum.inl.inj h)), Matrix.single_apply, Ne.symm hi]
    · simp [D0, Matrix.updateRow_ne Sum.inr_ne_inl]
    · simp [D0, Matrix.updateRow_ne Sum.inr_ne_inl]
  have hM10_det : (Matrix.updateRow D0 (Sum.inl i0) v).det =
      (2 : ℚ) ^ (r - 1) * ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det *
        ((2 : ℚ) ^ r * (A - B).det) := by
    rw [hM10_eq, Matrix.det_fromBlocks_zero₂₁, det_updateRow_single_self,
      show ((2 : ℚ) • (A + B)).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val =
        (2 : ℚ) • ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val) from rfl,
      Matrix.det_smul, Matrix.det_smul, hcard_sub, Fintype.card_fin]
  have hM01_eq : Matrix.updateRow D0 (Sum.inr i0) v =
      Matrix.fromBlocks ((2 : ℚ) • (A + B)) 0 E (Matrix.updateRow ((2 : ℚ) • (A - B)) i0 (Pi.single i0 1)) := by
    ext (i | i) (j | j)
    · simp [D0, Matrix.updateRow_ne Sum.inl_ne_inr]
    · simp [D0, Matrix.updateRow_ne Sum.inl_ne_inr]
    · by_cases hi : i = i0
      · subst hi; simp [D0, E, v, Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
      · simp [D0, E, Matrix.updateRow_ne (fun h => hi (Sum.inr.inj h)), Matrix.single_apply, Ne.symm hi]
    · by_cases hi : i = i0
      · subst hi; simp [D0, v, Matrix.updateRow_self, Pi.single_apply]
      · simp [D0, Matrix.updateRow_ne hi, Matrix.updateRow_ne (fun h => hi (Sum.inr.inj h))]
  have hM01_det : (Matrix.updateRow D0 (Sum.inr i0) v).det =
      (2 : ℚ) ^ r * (A + B).det *
        ((2 : ℚ) ^ (r - 1) * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) := by
    rw [hM01_eq, Matrix.det_fromBlocks_zero₁₂, det_updateRow_single_self,
      show ((2 : ℚ) • (A - B)).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val =
        (2 : ℚ) • ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val) from rfl,
      Matrix.det_smul, Matrix.det_smul, hcard_sub, Fintype.card_fin]
  have hLHS : W.det = (2 : ℚ) ^ (2 * r) * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det := by
    rw [← hW, Matrix.det_mul, Matrix.det_mul]
    calc U.det * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det * U.det
        = (U.det * U.det) * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det := by ring
      _ = (2 : ℚ) ^ (2 * r) * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det := by rw [hUdet]
  have hr1 : 1 ≤ r := by have := i0.isLt; omega
  have hpow1 : (2 : ℚ) ^ (2 * r) = (2 : ℚ) ^ (2 * r - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : (2 : ℚ) ^ (r - 1) * (2 : ℚ) ^ r = (2 : ℚ) ^ (2 * r - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow3 : (2 : ℚ) ^ r * (2 : ℚ) ^ r = (2 : ℚ) ^ (2 * r - 1) * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hpow_ne : (2 : ℚ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcomb : (2 : ℚ) ^ (2 * r - 1) *
      (2 * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det) =
      (2 : ℚ) ^ (2 * r - 1) *
      ((2 * (A + B).det + ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) * (A - B).det +
        (A + B).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) := by
    calc (2 : ℚ) ^ (2 * r - 1) * (2 * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det)
        = (2 : ℚ) ^ (2 * r) * (Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1).det := by
          rw [hpow1]; ring
      _ = W.det := hLHS.symm
      _ = D0.det + (Matrix.updateRow D0 (Sum.inl i0) v).det + (Matrix.updateRow D0 (Sum.inr i0) v).det := hW_det
      _ = (2 : ℚ) ^ r * (A + B).det * ((2 : ℚ) ^ r * (A - B).det) +
          (2 : ℚ) ^ (r - 1) * ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det *
            ((2 : ℚ) ^ r * (A - B).det) +
          (2 : ℚ) ^ r * (A + B).det *
            ((2 : ℚ) ^ (r - 1) * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) := by
          rw [hD0_det, hM10_det, hM01_det]
      _ = ((2 : ℚ) ^ r * (2 : ℚ) ^ r) * (A + B).det * (A - B).det +
          ((2 : ℚ) ^ (r - 1) * (2 : ℚ) ^ r) * ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det * (A - B).det +
          ((2 : ℚ) ^ (r - 1) * (2 : ℚ) ^ r) * (A + B).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det := by
          ring
      _ = (2 : ℚ) ^ (2 * r - 1) *
          ((2 * (A + B).det + ((A + B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) * (A - B).det +
            (A + B).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) := by
          rw [hpow3, hpow2]; ring
  exact mul_left_cancel₀ hpow_ne hcomb

private lemma det_schur_twin {r : ℕ} (i0 i1 : Fin r) (A B : Matrix (Fin r) (Fin r) ℚ) :
    let Lt : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ :=
      Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1
    let v : Matrix (Fin r ⊕ Fin r) Unit ℚ :=
      Matrix.of fun u _ => if u = Sum.inl i1 ∨ u = Sum.inr i1 then -1 else 0
    let M : Matrix ((Fin r ⊕ Fin r) ⊕ Unit) ((Fin r ⊕ Fin r) ⊕ Unit) ℚ :=
      Matrix.fromBlocks Lt v vᵀ (Matrix.of fun _ _ => (2 : ℚ))
    let E1 : Matrix (Fin r) (Fin r) ℚ := Matrix.single i1 i1 (1 : ℚ)
    M.det =
      (2 * (A + B - E1).det + ((A + B - E1).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) * (A - B).det +
      (A + B - E1).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det := by
  classical
  intro Lt v M E1
  let P : Matrix ((Fin r ⊕ Fin r) ⊕ Unit) ((Fin r ⊕ Fin r) ⊕ Unit) ℚ :=
    Matrix.fromBlocks 1 (-((1 / 2 : ℚ) • v)) 0 1
  have hPdet : P.det = 1 := by
    dsimp [P]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  let S : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ := Lt - (1 / 2 : ℚ) • (v * vᵀ)
  have hPM : P * M = Matrix.fromBlocks S 0 vᵀ (Matrix.of fun _ _ => (2 : ℚ)) := by
    dsimp [P, M, S]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext u w; simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply]; ring
    · ext u w
      simp [Matrix.mul_apply, Matrix.smul_apply]
      ring
    · ext u w; simp
    · ext u w; simp
  have hMdet : M.det = 2 * S.det := by
    have h1 : (P * M).det = M.det := by rw [Matrix.det_mul, hPdet, one_mul]
    rw [← h1, hPM, Matrix.det_fromBlocks_zero₁₂]
    have h2 : (Matrix.of fun (_ _ : Unit) => (2 : ℚ)).det = 2 := by
      rw [Matrix.det_unique]; rfl
    rw [h2, mul_comm]
  let A' : Matrix (Fin r) (Fin r) ℚ := A - (1 / 2 : ℚ) • E1
  let B' : Matrix (Fin r) (Fin r) ℚ := B - (1 / 2 : ℚ) • E1
  have hS : S = Matrix.fromBlocks A' B' B' A' + Matrix.single (Sum.inl i0) (Sum.inl i0) 1 := by
    ext (i | i) (j | j)
    · simp only [S, Lt, A', E1, v, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.single_apply, Fintype.sum_unique, Sum.inl.injEq, reduceCtorEq, or_false]
      by_cases hi : i = i1
      · by_cases hj : j = i1
        · rw [hi, hj]; simp; ring
        · rw [hi]; simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
    · simp only [S, Lt, B', E1, v, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.single_apply, Fintype.sum_unique, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        or_false, false_or, and_false, ↓reduceIte, add_zero]
      by_cases hi : i = i1
      · by_cases hj : j = i1
        · rw [hi, hj]; simp
        · rw [hi]; simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
    · simp only [S, Lt, B', E1, v, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.single_apply, Fintype.sum_unique, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        or_false, false_or, false_and, ↓reduceIte, add_zero]
      by_cases hi : i = i1
      · by_cases hj : j = i1
        · rw [hi, hj]; simp
        · rw [hi]; simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
    · simp only [S, Lt, A', E1, v, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.single_apply, Fintype.sum_unique, Sum.inr.injEq, reduceCtorEq, false_or,
        false_and, ↓reduceIte, add_zero]
      by_cases hi : i = i1
      · by_cases hj : j = i1
        · rw [hi, hj]; simp
        · rw [hi]; simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
  have hAB_add : A' + B' = A + B - E1 := by
    ext i j; simp [A', B']; ring
  have hAB_sub : A' - B' = A - B := by
    ext i j; simp [A', B']
  rw [hMdet, hS, two_mul_det_twin_add_e00 i0 A' B', hAB_add, hAB_sub]

private def twinAdj {r : ℕ} (hr : 2 ≤ r) (adj0 σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool) :
    ((Fin r ⊕ Fin r) ⊕ Fin 2) → ((Fin r ⊕ Fin r) ⊕ Fin 2) → Prop
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => adj0 i j = true ∧ σ i j = false
  | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => adj0 i j = true ∧ σ i j = false
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => (i = j ∧ x i = true) ∨ (i ≠ j ∧ adj0 i j = true ∧ σ i j = true)
  | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => (i = j ∧ x i = true) ∨ (i ≠ j ∧ adj0 i j = true ∧ σ i j = true)
  | Sum.inl (Sum.inl i), Sum.inr b => if b = 0 then i = ⟨1, by omega⟩ else rc i = true ∨ i = ⟨0, by omega⟩
  | Sum.inr b, Sum.inl (Sum.inl i) => if b = 0 then i = ⟨1, by omega⟩ else rc i = true ∨ i = ⟨0, by omega⟩
  | Sum.inl (Sum.inr i), Sum.inr b => if b = 0 then i = ⟨1, by omega⟩ else rc i = true
  | Sum.inr b, Sum.inl (Sum.inr i) => if b = 0 then i = ⟨1, by omega⟩ else rc i = true
  | Sum.inr _, Sum.inr _ => False

private def twinGraph0 {r : ℕ} (hr : 2 ≤ r) (adj0 σ : Fin r → Fin r → Bool) (rc x : Fin r → Bool)
    (hirr : ∀ i, adj0 i i = false) (hsym : ∀ i j, adj0 i j = adj0 j i) (hσ : ∀ i j, σ i j = σ j i) :
    SimpleGraph ((Fin r ⊕ Fin r) ⊕ Fin 2) where
  Adj := twinAdj hr adj0 σ rc x
  symm := ⟨by
    rintro ((i | i) | b) ((j | j) | c) h
    · exact ⟨by rw [hsym]; exact h.1, by rw [hσ]; exact h.2⟩
    · rcases h with ⟨rfl, hx⟩ | ⟨hne, ha, hs⟩
      · exact Or.inl ⟨rfl, hx⟩
      · exact Or.inr ⟨hne.symm, by rwa [hsym], by rwa [hσ]⟩
    · exact h
    · rcases h with ⟨rfl, hx⟩ | ⟨hne, ha, hs⟩
      · exact Or.inl ⟨rfl, hx⟩
      · exact Or.inr ⟨hne.symm, by rwa [hsym], by rwa [hσ]⟩
    · exact ⟨by rw [hsym]; exact h.1, by rw [hσ]; exact h.2⟩
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro ((i | i) | b) h
    · exact absurd h.1 (by simp [hirr])
    · exact absurd h.1 (by simp [hirr])
    · exact h⟩

private def twinEquiv (r : ℕ) : ((Fin r ⊕ Fin r) ⊕ Fin 2) ≃ Fin (2 * r + 2) where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
    | Sum.inl (Sum.inr i) => ⟨r + i.1, by omega⟩
    | Sum.inr b => ⟨2 * r + b.1, by omega⟩
  invFun v :=
    if h1 : v.1 < r then Sum.inl (Sum.inl ⟨v.1, h1⟩)
    else if h2 : v.1 < 2 * r then Sum.inl (Sum.inr ⟨v.1 - r, by omega⟩)
    else Sum.inr ⟨v.1 - 2 * r, by omega⟩
  left_inv := by
    rintro ((i | i) | b)
    · simp [i.2]
    · have hi := i.2
      simp only [show ¬ (r + i.1 < r) by omega, ↓reduceDIte, show r + i.1 < 2 * r by omega]
      congr 2; apply Fin.ext; simp
    · have hb := b.2
      simp only [show ¬ (2 * r + b.1 < r) by omega, ↓reduceDIte, show ¬ (2 * r + b.1 < 2 * r) by omega]
      congr 1; apply Fin.ext; simp
  right_inv := by
    intro v
    by_cases h1 : v.1 < r
    · simp [h1]
    · by_cases h2 : v.1 < 2 * r
      · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; simp; omega
      · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; simp; omega

end TwinSigned

end OMA.R14H1Proof

open Classical Finset Matrix SimpleGraph OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14.H1 := by
  intro r hr adj0 σ rc x hirr hsym hσ hrc0
  dsimp only
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let deg0 : Fin r → ℤ := fun i => #(Finset.univ.filter (adj0 i ·)) + if rc i then 1 else 0
  let Ls : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => if i = j then deg0 i else if adj0 i j then -1 else 0
  let La : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    if i = j then deg0 i + (if i.1 = 1 then 1 else 0) + (if x i then 2 else 0)
    else if adj0 i j then (if σ i j then 1 else -1) else 0
  let f0 : Fin (r - 1) → Fin r := fun i => ⟨i.1 + 1, by omega⟩
  let f1 : Fin (r - 1) → Fin r := fun i => if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
  let f01 : Fin (r - 2) → Fin r := fun i => ⟨i.1 + 2, by omega⟩
  let G0 : SimpleGraph ((Fin r ⊕ Fin r) ⊕ Fin 2) := OMA.R14H1Proof.twinGraph0 hr adj0 σ rc x hirr hsym hσ
  let eV : ((Fin r ⊕ Fin r) ⊕ Fin 2) ≃ Fin (2 * r + 2) := OMA.R14H1Proof.twinEquiv r
  let G : SimpleGraph (Fin (2 * r + 2)) := G0.map eV.toEmbedding
  let h : Fin (2 * r + 2) := eV (Sum.inr 1)
  let t : Fin (2 * r + 2) := eV (Sum.inr 0)
  have hne : h ≠ t := fun hc => by
    have := eV.injective hc
    simp at this
  refine ⟨G, h, t, hne, ?_⟩
  have htf := OMA.R14H1Proof.tau_f_of_simpleGraph G h t hne
  dsimp only at htf
  -- Transport reduced Laplacians from G to G0 via eV
  let eL : ((Fin r ⊕ Fin r) ⊕ Unit) ≃ {v : Fin (2 * r + 2) // v ≠ h} :=
    { toFun := fun
        | Sum.inl u => ⟨eV (Sum.inl u), fun hc => by have := eV.injective hc; simp at this⟩
        | Sum.inr () => ⟨eV (Sum.inr 0), hne.symm⟩
      invFun := fun v =>
        match eV.symm v.1 with
        | Sum.inl u => Sum.inl u
        | Sum.inr _ => Sum.inr ()
      left_inv := by
        rintro (u | ⟨⟩) <;> simp
      right_inv := by
        intro v
        apply Subtype.ext
        cases hmatch : eV.symm v.1 with
        | inl u =>
          simp only [hmatch]
          exact (eV.symm_apply_eq.mp hmatch).symm
        | inr b =>
          simp only [hmatch]
          have hb : b = 0 := by
            fin_cases b
            · rfl
            · exfalso; apply v.2
              exact (eV.symm_apply_eq.mp hmatch)
          subst hb
          exact (eV.symm_apply_eq.mp hmatch).symm }
  let eLt : (Fin r ⊕ Fin r) ≃ {v : {v : Fin (2 * r + 2) // v ≠ h} // v.1 ≠ t} :=
    { toFun := fun u => ⟨eL (Sum.inl u), fun hc => by
        have := eV.injective hc; simp at this⟩
      invFun := fun v =>
        match eV.symm v.1.1 with
        | Sum.inl u => u
        | Sum.inr _ => Sum.inl i0
      left_inv := fun u => by simp [eL]
      right_inv := fun v => by
        apply Subtype.ext; apply Subtype.ext
        cases hmatch : eV.symm v.1.1 with
        | inl u =>
          simp only [eL, hmatch]
          exact (eV.symm_apply_eq.mp hmatch).symm
        | inr b =>
          exfalso
          fin_cases b
          · exact v.2 (eV.symm_apply_eq.mp hmatch)
          · exact v.1.2 (eV.symm_apply_eq.mp hmatch) }
  -- Define A, B : Matrix (Fin r) (Fin r) ℚ matching the blocks of L_t
  let A : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j =>
    if i = j then (deg0 i : ℚ) + (if x i then 1 else 0) + (if i = i1 then 1 else 0)
    else if adj0 i j = true ∧ σ i j = false then -1 else 0
  let B : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j =>
    if i = j then (if x i then -1 else 0)
    else if adj0 i j = true ∧ σ i j = true then -1 else 0
  let LtQ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ :=
    Matrix.fromBlocks A B B A + Matrix.single (Sum.inl i0) (Sum.inl i0) 1
  let vQ : Matrix (Fin r ⊕ Fin r) Unit ℚ :=
    Matrix.of fun u _ => if u = Sum.inl i1 ∨ u = Sum.inr i1 then -1 else 0
  let MQ : Matrix ((Fin r ⊕ Fin r) ⊕ Unit) ((Fin r ⊕ Fin r) ⊕ Unit) ℚ :=
    Matrix.fromBlocks LtQ vQ vQᵀ (Matrix.of fun _ _ => (2 : ℚ))
  -- Helper: adjacency of G via G0
  have hG_adj : ∀ a b, G.Adj (eV a) (eV b) ↔ G0.Adj a b := by
    intro a b
    simp only [G, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x', y', hxy, hx', hy'⟩
      rw [← eV.injective hx', ← eV.injective hy']; exact hxy
    · intro hab; exact ⟨a, b, hab, rfl, rfl⟩
  -- Degree helper for G at eV a
  have hdeg_G : ∀ a, (G.degree (eV a) : ℚ) = ∑ b : (Fin r ⊕ Fin r) ⊕ Fin 2, if G0.Adj a b then (1 : ℚ) else 0 := by
    intro a
    rw [SimpleGraph.degree_eq_sum_if_adj]
    push_cast
    rw [← Equiv.sum_comp eV]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : G0.Adj a b
    · rw [if_pos ((hG_adj a b).mpr hab), if_pos hab]
    · rw [if_neg (fun hc => hab ((hG_adj a b).mp hc)), if_neg hab]
  -- Sum of adj0 neighbors split by σ
  have hadj_split : ∀ i : Fin r,
      (∑ j : Fin r, if adj0 i j = true ∧ σ i j = false then (1 : ℚ) else 0) +
      (∑ j : Fin r, if (i = j ∧ x i = true) ∨ (i ≠ j ∧ adj0 i j = true ∧ σ i j = true) then (1 : ℚ) else 0) =
      (#(Finset.univ.filter (adj0 i ·)) : ℚ) + (if x i then 1 else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    have hcard_eq : (#(Finset.univ.filter (adj0 i ·)) : ℚ) = ∑ j : Fin r, if adj0 i j = true then (1 : ℚ) else 0 := by
      rw [Finset.sum_boole]
    have hx_eq : (if x i then (1 : ℚ) else 0) = ∑ j : Fin r, if i = j ∧ x i = true then (1 : ℚ) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hcard_eq, hx_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [hirr i]
    · cases ha : adj0 i j <;> cases hs : σ i j <;> simp [hij, ha, hs]
  -- Degree of copy-1 vertex
  have hdeg_inl : ∀ i : Fin r,
      (G.degree (eV (Sum.inl (Sum.inl i))) : ℚ) =
        (deg0 i : ℚ) + (if x i then 1 else 0) + (if i = i1 then 1 else 0) + (if i = i0 then 1 else 0) := by
    intro i
    rw [hdeg_G, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hadj_split i]
    dsimp only [deg0, i0, i1]
    push_cast
    have hrc_split : (if rc i = true ∨ i = ⟨0, by omega⟩ then (1 : ℚ) else 0) =
        (if rc i = true then (1 : ℚ) else 0) + (if i = ⟨0, by omega⟩ then (1 : ℚ) else 0) := by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp [hrc0]
      · simp [hi]
    rw [hrc_split]; ring
  -- Degree of copy-2 vertex
  have hdeg_inr : ∀ i : Fin r,
      (G.degree (eV (Sum.inl (Sum.inr i))) : ℚ) =
        (deg0 i : ℚ) + (if x i then 1 else 0) + (if i = i1 then 1 else 0) := by
    intro i
    rw [hdeg_G, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [add_comm (∑ j : Fin r, _), hadj_split i]
    dsimp only [deg0, i1]
    push_cast; ring
  -- Degree of terminal t* = Sum.inr 0
  have hdeg_t : (G.degree (eV (Sum.inr 0)) : ℚ) = 2 := by
    rw [hdeg_G, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, Fin.isValue, ↓reduceIte]
    simp; norm_num
  -- Match MQ with the reduced Laplacian of G after deleting h
  have hL_match : (((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).map (Int.cast : ℤ → ℚ)).submatrix eL eL = MQ := by
    ext (u | ⟨⟩) (w | ⟨⟩)
    · rcases u with i | i <;> rcases w with j | j
      · -- (inl i, inl j)
        simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
          MQ, Matrix.fromBlocks_apply₁₁, LtQ, Matrix.add_apply, A, Matrix.of_apply, Matrix.single_apply,
          Sum.inl.injEq]
        by_cases hij : i = j
        · subst hij
          have hno : ¬ G.Adj (eV (Sum.inl (Sum.inl i))) (eV (Sum.inl (Sum.inl i))) := G.loopless.irrefl _
          simp only [↓reduceIte, hno, sub_zero, Int.cast_natCast, hdeg_inl i, and_self, eq_comm]
        · have hne_v : eV (Sum.inl (Sum.inl i)) ≠ eV (Sum.inl (Sum.inl j)) := fun hc => hij (Sum.inl.inj (Sum.inl.inj (eV.injective hc)))
          simp only [if_neg hne_v, if_neg hij, Int.cast_sub, Int.cast_zero, zero_sub]
          have hne_pair : ¬ (i0 = i ∧ i0 = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          rw [if_neg hne_pair, add_zero]
          have hadj_iff : G.Adj (eV (Sum.inl (Sum.inl i))) (eV (Sum.inl (Sum.inl j))) ↔ adj0 i j = true ∧ σ i j = false :=
            hG_adj _ _
          by_cases hc : adj0 i j = true ∧ σ i j = false
          · rw [if_pos (hadj_iff.mpr hc), if_pos hc]; norm_num
          · rw [if_neg (fun h' => hc (hadj_iff.mp h')), if_neg hc]; norm_num
      · -- (inl i, inr j)
        simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
          MQ, Matrix.fromBlocks_apply₁₁, LtQ, Matrix.add_apply, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply,
          Matrix.single_apply, reduceCtorEq, and_false, ↓reduceIte, add_zero]
        have hne_v : eV (Sum.inl (Sum.inl i)) ≠ eV (Sum.inl (Sum.inr j)) := fun hc => Sum.inl_ne_inr (Sum.inl.inj (eV.injective hc))
        rw [if_neg hne_v, zero_sub]
        have hadj_iff : G.Adj (eV (Sum.inl (Sum.inl i))) (eV (Sum.inl (Sum.inr j))) ↔
            (i = j ∧ x i = true) ∨ (i ≠ j ∧ adj0 i j = true ∧ σ i j = true) := hG_adj _ _
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          by_cases hx : x i = true
          · rw [if_pos (hadj_iff.mpr (Or.inl ⟨rfl, hx⟩)), if_pos hx]; norm_num
          · rw [if_neg (fun h' => by rcases hadj_iff.mp h' with ⟨_, h''⟩ | ⟨h'', _, _⟩; exact hx h''; exact h'' rfl),
              if_neg hx]; norm_num
        · rw [if_neg hij]
          by_cases hc : adj0 i j = true ∧ σ i j = true
          · rw [if_pos (hadj_iff.mpr (Or.inr ⟨hij, hc⟩)), if_pos hc]; norm_num
          · rw [if_neg (fun h' => by rcases hadj_iff.mp h' with ⟨h'', _⟩ | ⟨_, h''⟩; exact hij h''; exact hc h''),
              if_neg hc]; norm_num
      · -- (inr i, inl j)
        simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
          MQ, Matrix.fromBlocks_apply₁₁, LtQ, Matrix.add_apply, Matrix.fromBlocks_apply₂₁, B, Matrix.of_apply,
          Matrix.single_apply, reduceCtorEq, false_and, ↓reduceIte, add_zero]
        have hne_v : eV (Sum.inl (Sum.inr i)) ≠ eV (Sum.inl (Sum.inl j)) := fun hc => Sum.inr_ne_inl (Sum.inl.inj (eV.injective hc))
        rw [if_neg hne_v, zero_sub]
        have hadj_iff : G.Adj (eV (Sum.inl (Sum.inr i))) (eV (Sum.inl (Sum.inl j))) ↔
            (i = j ∧ x i = true) ∨ (i ≠ j ∧ adj0 i j = true ∧ σ i j = true) := hG_adj _ _
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          by_cases hx : x i = true
          · rw [if_pos (hadj_iff.mpr (Or.inl ⟨rfl, hx⟩)), if_pos hx]; norm_num
          · rw [if_neg (fun h' => by rcases hadj_iff.mp h' with ⟨_, h''⟩ | ⟨h'', _, _⟩; exact hx h''; exact h'' rfl),
              if_neg hx]; norm_num
        · rw [if_neg hij]
          by_cases hc : adj0 i j = true ∧ σ i j = true
          · rw [if_pos (hadj_iff.mpr (Or.inr ⟨hij, hc⟩)), if_pos hc]; norm_num
          · rw [if_neg (fun h' => by rcases hadj_iff.mp h' with ⟨h'', _⟩ | ⟨_, h''⟩; exact hij h''; exact hc h''),
              if_neg hc]; norm_num
      · -- (inr i, inr j)
        simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
          MQ, Matrix.fromBlocks_apply₁₁, LtQ, Matrix.add_apply, Matrix.fromBlocks_apply₂₂, A, Matrix.of_apply,
          Matrix.single_apply, reduceCtorEq, false_and, ↓reduceIte, add_zero]
        by_cases hij : i = j
        · subst hij
          have hno : ¬ G.Adj (eV (Sum.inl (Sum.inr i))) (eV (Sum.inl (Sum.inr i))) := G.loopless.irrefl _
          simp only [↓reduceIte, hno, sub_zero, Int.cast_natCast, hdeg_inr i]
        · have hne_v : eV (Sum.inl (Sum.inr i)) ≠ eV (Sum.inl (Sum.inr j)) := fun hc => hij (Sum.inr.inj (Sum.inl.inj (eV.injective hc)))
          simp only [if_neg hne_v, if_neg hij, Int.cast_sub, Int.cast_zero, zero_sub]
          have hadj_iff : G.Adj (eV (Sum.inl (Sum.inr i))) (eV (Sum.inl (Sum.inr j))) ↔ adj0 i j = true ∧ σ i j = false :=
            hG_adj _ _
          by_cases hc : adj0 i j = true ∧ σ i j = false
          · rw [if_pos (hadj_iff.mpr hc), if_pos hc]; norm_num
          · rw [if_neg (fun h' => hc (hadj_iff.mp h')), if_neg hc]; norm_num
    · -- (inl u, inr ())
      simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
        MQ, Matrix.fromBlocks_apply₁₂, vQ, Matrix.of_apply]
      have hne_v : eV (Sum.inl u) ≠ eV (Sum.inr 0) := fun hc => Sum.inl_ne_inr (eV.injective hc)
      rw [if_neg hne_v, zero_sub]
      rcases u with i | i
      · have hadj_iff : G.Adj (eV (Sum.inl (Sum.inl i))) (eV (Sum.inr 0)) ↔ i = i1 := by
          simpa [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, i1] using hG_adj (Sum.inl (Sum.inl i)) (Sum.inr 0)
        by_cases hi : i = i1
        · rw [if_pos (hadj_iff.mpr hi), if_pos (Or.inl (by simp [hi]))]; norm_num
        · rw [if_neg (fun h' => hi (hadj_iff.mp h')), if_neg (by simp [hi])]; norm_num
      · have hadj_iff : G.Adj (eV (Sum.inl (Sum.inr i))) (eV (Sum.inr 0)) ↔ i = i1 := by
          simpa [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, i1] using hG_adj (Sum.inl (Sum.inr i)) (Sum.inr 0)
        by_cases hi : i = i1
        · rw [if_pos (hadj_iff.mpr hi), if_pos (Or.inr (by simp [hi]))]; norm_num
        · rw [if_neg (fun h' => hi (hadj_iff.mp h')), if_neg (by simp [hi])]; norm_num
    · -- (inr (), inl w)
      simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
        MQ, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, vQ, Matrix.of_apply]
      have hne_v : eV (Sum.inr 0) ≠ eV (Sum.inl w) := fun hc => Sum.inr_ne_inl (eV.injective hc)
      rw [if_neg hne_v, zero_sub]
      rcases w with j | j
      · have hadj_iff : G.Adj (eV (Sum.inr 0)) (eV (Sum.inl (Sum.inl j))) ↔ j = i1 := by
          simpa [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, i1] using hG_adj (Sum.inr 0) (Sum.inl (Sum.inl j))
        by_cases hj : j = i1
        · rw [if_pos (hadj_iff.mpr hj), if_pos (Or.inl (by simp [hj]))]; norm_num
        · rw [if_neg (fun h' => hj (hadj_iff.mp h')), if_neg (by simp [hj])]; norm_num
      · have hadj_iff : G.Adj (eV (Sum.inr 0)) (eV (Sum.inl (Sum.inr j))) ↔ j = i1 := by
          simpa [G0, OMA.R14H1Proof.twinGraph0, OMA.R14H1Proof.twinAdj, i1] using hG_adj (Sum.inr 0) (Sum.inl (Sum.inr j))
        by_cases hj : j = i1
        · rw [if_pos (hadj_iff.mpr hj), if_pos (Or.inr (by simp [hj]))]; norm_num
        · rw [if_neg (fun h' => hj (hadj_iff.mp h')), if_neg (by simp [hj])]; norm_num
    · -- (inr (), inr ())
      simp only [Matrix.submatrix_apply, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, eL, Equiv.coe_fn_mk,
        MQ, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, ↓reduceIte]
      have hno : ¬ G.Adj (eV (Sum.inr 0)) (eV (Sum.inr 0)) := G.loopless.irrefl _
      rw [if_neg hno, sub_zero, Int.cast_natCast, hdeg_t]
  -- Match LtQ with the doubly-reduced Laplacian of G after deleting h and t
  have hLt_match :
      ((((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).submatrix
        (Subtype.val : {v : {v : Fin (2 * r + 2) // v ≠ h} // v.1 ≠ t} → {v : Fin (2 * r + 2) // v ≠ h})
        Subtype.val).map (Int.cast : ℤ → ℚ)).submatrix eLt eLt = LtQ := by
    ext u w
    have h1 := congrFun (congrFun hL_match (Sum.inl u)) (Sum.inl w)
    simpa [eLt, MQ] using h1
  -- Identify A + B - E1 = Ls.map cast, A + B = (Ls + E1).map cast, A - B = La.map cast
  let E1 : Matrix (Fin r) (Fin r) ℚ := Matrix.single i1 i1 (1 : ℚ)
  have hAB_Ls : A + B - E1 = Ls.map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, A, B, E1, Ls, Matrix.of_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi1 : i = i1
      · subst hi1; cases x i1 <;> simp <;> ring
      · cases x i <;> simp [hi1, Ne.symm hi1]
    · have hne_e : ¬ (i1 = i ∧ i1 = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      rw [if_neg hij, if_neg hij, if_neg hij, if_neg hne_e, sub_zero]
      cases ha : adj0 i j <;> cases hs : σ i j <;> simp [ha, hs]
  have hAB_Ls1 : A + B = (Ls + Matrix.single i1 i1 (1 : ℤ)).map (Int.cast : ℤ → ℚ) := by
    ext i j
    have h1 := congrFun (congrFun hAB_Ls i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, E1, Matrix.single_apply] at h1 ⊢
    by_cases hc : i1 = i ∧ i1 = j
    · rcases hc with ⟨rfl, rfl⟩; simp at h1 ⊢; linarith
    · simp [hc] at h1 ⊢; linarith
  have hAB_La : A - B = La.map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, A, B, La, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have h1_iff : i = i1 ↔ i.1 = 1 := by simp [i1, Fin.ext_iff]
      simp only [↓reduceIte]
      by_cases hi1 : i = i1
      · subst hi1
        cases hx : x i1 <;> simp [i1] <;> ring
      · have hi1' : i.1 ≠ 1 := fun hc => hi1 (h1_iff.mpr hc)
        cases hx : x i <;> simp [hi1, hi1'] <;> ring
    · rw [if_neg hij, if_neg hij, if_neg hij]
      cases ha : adj0 i j <;> cases hs : σ i j <;> simp
  -- Relate Subtype.val submatrices to f0, f1, f01
  let eq_f0 : Fin (r - 1) ≃ {i : Fin r // i ≠ i0} :=
    { toFun := fun k => ⟨f0 k, by simp [f0, i0, Fin.ext_iff]⟩
      invFun := fun v => ⟨v.1.1 - 1, by
        have hv : v.1.1 ≠ 0 := fun h0 => v.2 (Fin.ext h0)
        omega⟩
      left_inv := fun k => Fin.ext (by simp [f0])
      right_inv := fun v => Subtype.ext (Fin.ext (by
        have hv : v.1.1 ≠ 0 := fun h0 => v.2 (Fin.ext h0)
        simp [f0]; omega)) }
  let eq_f1 : Fin (r - 1) ≃ {i : Fin r // i ≠ i1} :=
    { toFun := fun k => ⟨f1 k, by
        dsimp only [f1, i1]
        intro hc
        have hval := congrArg Fin.val hc
        split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega⟩
      invFun := fun v => ⟨if v.1.1 = 0 then 0 else v.1.1 - 1, by
        have hv : v.1.1 ≠ 1 := fun h1 => v.2 (Fin.ext h1)
        split_ifs <;> omega⟩
      left_inv := fun k => Fin.ext (by
        dsimp only [f1]
        by_cases hk : k.1 = 0
        · simp [hk]
        · simp [hk])
      right_inv := fun v => Subtype.ext (Fin.ext (by
        have hv : v.1.1 ≠ 1 := fun h1 => v.2 (Fin.ext h1)
        dsimp only [f1]
        by_cases hv0 : v.1.1 = 0
        · simp [hv0]
        · have hv2 : v.1.1 - 1 ≠ 0 := by omega
          simp [hv0, hv2]; omega)) }
  let i1' : {i : Fin r // i ≠ i0} := ⟨i1, hi01.symm⟩
  let eq_f01 : Fin (r - 2) ≃ {v : {i : Fin r // i ≠ i0} // v ≠ i1'} :=
    { toFun := fun k => ⟨⟨f01 k, by simp [f01, i0, Fin.ext_iff]⟩, by
        intro hc; have := congrArg (fun z => z.1.1) hc; simp [f01, i1', i1] at this⟩
      invFun := fun v => ⟨v.1.1.1 - 2, by
        have h0 : v.1.1.1 ≠ 0 := fun hc => v.1.2 (Fin.ext hc)
        have h1 : v.1.1.1 ≠ 1 := fun hc => v.2 (Subtype.ext (Fin.ext hc))
        omega⟩
      left_inv := fun k => Fin.ext (by simp [f01])
      right_inv := fun v => Subtype.ext (Subtype.ext (Fin.ext (by
        have h0 : v.1.1.1 ≠ 0 := fun hc => v.1.2 (Fin.ext hc)
        have h1 : v.1.1.1 ≠ 1 := fun hc => v.2 (Subtype.ext (Fin.ext hc))
        simp [f01]; omega))) }
  have hdet_sub_f0 : ∀ (M : Matrix (Fin r) (Fin r) ℤ),
      ((M.map (Int.cast : ℤ → ℚ)).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det =
        ((M.submatrix f0 f0).det : ℚ) := by
    intro M
    have h1 : ((M.map (Int.cast : ℤ → ℚ)).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).submatrix eq_f0 eq_f0 =
        (M.submatrix f0 f0).map (Int.cast : ℤ → ℚ) := rfl
    rw [← Matrix.det_submatrix_equiv_self eq_f0, h1]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hLs1_det : ((Ls + Matrix.single i1 i1 (1 : ℤ)).det : ℚ) = (Ls.det : ℚ) + ((Ls.submatrix f1 f1).det : ℚ) := by
    rw [OMA.R14H1Proof.det_add_diag_single Ls i1]
    have h1 : (Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i1} → Fin r) Subtype.val).submatrix eq_f1 eq_f1 =
        Ls.submatrix f1 f1 := rfl
    rw [← Matrix.det_submatrix_equiv_self eq_f1, h1]
    push_cast; rfl
  have hLs1_sub_det :
      (((Ls + Matrix.single i1 i1 (1 : ℤ)).map (Int.cast : ℤ → ℚ)).submatrix
        (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det =
        ((Ls.submatrix f0 f0).det : ℚ) + ((Ls.submatrix f01 f01).det : ℚ) := by
    have hsub_add : (Ls + Matrix.single i1 i1 (1 : ℤ)).submatrix
        (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val =
        Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val +
          Matrix.single i1' i1' (1 : ℤ) := by
      ext u w
      simp [Matrix.submatrix_apply, Matrix.single_apply, i1', Subtype.ext_iff]
    let val0 : {i : Fin r // i ≠ i0} → Fin r := Subtype.val
    have hmap : ((Ls + Matrix.single i1 i1 (1 : ℤ)).map (Int.cast : ℤ → ℚ)).submatrix val0 val0 =
        ((Ls + Matrix.single i1 i1 (1 : ℤ)).submatrix val0 val0).map (Int.cast : ℤ → ℚ) := rfl
    change (((Ls + Matrix.single i1 i1 (1 : ℤ)).map (Int.cast : ℤ → ℚ)).submatrix val0 val0).det = _
    rw [hmap,
      show (((Ls + Matrix.single i1 i1 (1 : ℤ)).submatrix val0 val0).map (Int.cast : ℤ → ℚ)).det =
        (((Ls + Matrix.single i1 i1 (1 : ℤ)).submatrix val0 val0).det : ℚ) from
        (RingHom.map_det (Int.castRingHom ℚ) _).symm,
      hsub_add, OMA.R14H1Proof.det_add_diag_single _ i1']
    have hB_eq : (Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det =
        (Ls.submatrix f0 f0).det := by
      have : (Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).submatrix eq_f0 eq_f0 =
          Ls.submatrix f0 f0 := rfl
      rw [← Matrix.det_submatrix_equiv_self eq_f0, this]
    have hD_eq : ((Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).submatrix
        (Subtype.val : {v : {i : Fin r // i ≠ i0} // v ≠ i1'} → {i : Fin r // i ≠ i0}) Subtype.val).det =
        (Ls.submatrix f01 f01).det := by
      have : ((Ls.submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).submatrix
          (Subtype.val : {v : {i : Fin r // i ≠ i0} // v ≠ i1'} → {i : Fin r // i ≠ i0}) Subtype.val).submatrix eq_f01 eq_f01 =
          Ls.submatrix f01 f01 := rfl
      rw [← Matrix.det_submatrix_equiv_self eq_f01, this]
    rw [hB_eq, hD_eq]
    simp
  -- Conclude both identities by casting to ℚ
  constructor
  · apply Int.cast_injective (α := ℚ)
    change ((OMA.R14H1Proof.treeCount G : ℤ) : ℚ) =
      (((2 * Ls.det + (Ls.submatrix f0 f0).det) * La.det + Ls.det * (La.submatrix f0 f0).det : ℤ) : ℚ)
    rw [htf.1,
      show (((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).det : ℚ) =
        (((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).map (Int.cast : ℤ → ℚ)).det from
        RingHom.map_det (Int.castRingHom ℚ) _]
    rw [← Matrix.det_submatrix_equiv_self eL, hL_match, OMA.R14H1Proof.det_schur_twin i0 i1 A B]
    change (2 * (A + B - E1).det + ((A + B - E1).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det) * (A - B).det +
      (A + B - E1).det * ((A - B).submatrix (Subtype.val : {i : Fin r // i ≠ i0} → Fin r) Subtype.val).det = _
    rw [hAB_Ls, hAB_La,
      show (Ls.map (Int.cast : ℤ → ℚ)).det = (Ls.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) Ls).symm,
      show (La.map (Int.cast : ℤ → ℚ)).det = (La.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) La).symm,
      hdet_sub_f0 Ls, hdet_sub_f0 La]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  · apply Int.cast_injective (α := ℚ)
    change ((2 * (OMA.R14H1Proof.forestCount G h t : ℤ) : ℤ) : ℚ) =
      (((2 * Ls.det + (Ls.submatrix f0 f0).det + 2 * (Ls.submatrix f1 f1).det + (Ls.submatrix f01 f01).det) * La.det +
        (Ls.det + (Ls.submatrix f1 f1).det) * (La.submatrix f0 f0).det : ℤ) : ℚ)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [htf.2,
      show ((((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).submatrix
        (Subtype.val : {v : {v : Fin (2 * r + 2) // v ≠ h} // v.1 ≠ t} → {v : Fin (2 * r + 2) // v ≠ h})
        Subtype.val).det : ℚ) =
        ((((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val).submatrix
        (Subtype.val : {v : {v : Fin (2 * r + 2) // v ≠ h} // v.1 ≠ t} → {v : Fin (2 * r + 2) // v ≠ h})
        Subtype.val).map (Int.cast : ℤ → ℚ)).det from
        RingHom.map_det (Int.castRingHom ℚ) _]
    rw [← Matrix.det_submatrix_equiv_self eLt, hLt_match,
      OMA.R14H1Proof.two_mul_det_twin_add_e00 i0 A B, hAB_Ls1, hAB_La,
      show ((Ls + Matrix.single i1 i1 (1 : ℤ)).map (Int.cast : ℤ → ℚ)).det =
          ((Ls + Matrix.single i1 i1 (1 : ℤ)).det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) _).symm,
      show (La.map (Int.cast : ℤ → ℚ)).det = (La.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) La).symm,
      hLs1_det, hLs1_sub_det, hdet_sub_f0 La]
    ring
