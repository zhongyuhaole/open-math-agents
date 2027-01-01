import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H1.R1.H1
-- Elementary 1-step induction proving |(hkCramer m b n).det| = |n| for all m : ℕ,
-- b : Fin m → Bool, and n : ℤ, via the auxiliary matrix hkB (replacing row w with 1 - e_w)
-- and the unified row-splitting lemma (n' = n for bit = false, n' = n - 1 for bit = true).

section R11H1R1H1Helpers

open Finset Matrix

private def cadj (m : ℕ) (b : Fin m → Bool) (i j : Fin (m + 2)) : Bool :=
  if hij : i = j then false
  else let a := min i.1 j.1; let c := max i.1 j.1
  if hc : c = 1 then true
  else let w := if c = 2 then 0 else c - 1
  if b ⟨c - 2, by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
  then decide (a ≠ w) else decide (a = w)

private def wIdx (m : ℕ) : Fin (m + 2) :=
  if hm : m = 0 then ⟨0, by omega⟩ else ⟨m + 1, by omega⟩

private def e01 (m : ℕ) (i : Fin (m + 2)) : ℤ :=
  if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0

private def hkA (m : ℕ) (b : Fin m → Bool) (n : ℤ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  .of fun i j =>
    if i = j then n - #(univ.filter (cadj m b i ·))
    else if cadj m b i j then 1 else 0

private def hkC (m : ℕ) (b : Fin m → Bool) (n : ℤ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  .of fun i j => if j = wIdx m then e01 m i else hkA m b n i j

private def hkB (m : ℕ) (b : Fin m → Bool) (n : ℤ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  .of fun i j =>
    if i = wIdx m then (if j = wIdx m then 0 else 1)
    else hkC m b n i j

private lemma cadj_symm (m : ℕ) (b : Fin m → Bool) (i j : Fin (m + 2)) :
    cadj m b i j = cadj m b j i := by
  unfold cadj
  by_cases h : i = j
  · subst h; simp
  · rw [dif_neg h, dif_neg (Ne.symm h)]
    simp only [min_comm, max_comm]

private lemma cadj_castSucc (m : ℕ) (b : Fin (m + 1) → Bool) (i j : Fin (m + 2)) :
    cadj (m + 1) b i.castSucc j.castSucc = cadj m (fun k => b k.castSucc) i j := by
  unfold cadj
  by_cases h : i = j
  · subst h; simp
  · have h' : i.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
    rw [dif_neg h', dif_neg h]
    rfl

private lemma cadj_castSucc_last (m : ℕ) (b : Fin (m + 1) → Bool) (i : Fin (m + 2)) :
    cadj (m + 1) b i.castSucc (Fin.last (m + 2)) =
      if b (Fin.last m) then decide (i ≠ wIdx m) else decide (i = wIdx m) := by
  unfold cadj
  have hne : i.castSucc ≠ Fin.last (m + 2) := Fin.castSucc_ne_last i
  rw [dif_neg hne]
  have hi_le : i.1 ≤ m + 1 := Nat.lt_succ_iff.mp i.isLt
  have hmin : min i.castSucc.1 (Fin.last (m + 2)).1 = i.1 := Nat.min_eq_left (by simp)
  have hmax : max i.castSucc.1 (Fin.last (m + 2)).1 = m + 2 := Nat.max_eq_right (by simp)
  simp only [hmin, hmax]
  have hc1 : ¬ (m + 2 = 1) := by omega
  rw [dif_neg hc1]
  have hb : (⟨m + 2 - 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hb]
  have hw_eq : (if m + 2 = 2 then 0 else m + 2 - 1) = (wIdx m).1 := by
    unfold wIdx
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), dif_neg hm]; simp
  rw [hw_eq]
  cases b (Fin.last m) <;> simp [Fin.ext_iff]

private lemma sum_e01 (m : ℕ) : ∑ i : Fin (m + 2), e01 m i = 0 := by
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let i1 : Fin (m + 2) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hm1 : i1 ∈ univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ _ hm1]
  have hzero : ∑ i ∈ (univ.erase i0).erase i1, e01 m i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 := (Finset.mem_erase.mp hi).1
    have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hv1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
    simp [e01, hv0, hv1]
  rw [hzero, add_zero]
  simp [e01, i0, i1]

private lemma hkA_col_sum (m : ℕ) (b : Fin m → Bool) (n : ℤ) (j : Fin (m + 2)) :
    ∑ i : Fin (m + 2), hkA m b n i j = n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : hkA m b n j j = n - (#(univ.filter (cadj m b j ·)) : ℤ) := by
    simp [hkA]
  have hoff : ∑ i ∈ univ.erase j, hkA m b n i j = (#(univ.filter (cadj m b j ·)) : ℤ) := by
    have h1 : ∑ i ∈ univ.erase j, hkA m b n i j =
        ∑ i ∈ univ.erase j, if cadj m b j i then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp only [hkA, Matrix.of_apply, if_neg hne, cadj_symm m b i j]
    rw [h1, Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        intro heq; subst heq
        simp [cadj] at h)
  rw [hdiag, hoff]; ring

private lemma det_updateRow_sum_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (r₀ : ι) :
    (M.updateRow r₀ (fun j => ∑ i : ι, M i j)).det = M.det := by
  have hsub : (fun j => ∑ i : ι, M i j) = M r₀ + fun j => ∑ i ∈ univ.erase r₀, M i j := by
    ext j
    exact (Finset.add_sum_erase univ (fun i => M i j) (Finset.mem_univ r₀)).symm
  have hstep : ∀ S : Finset ι, r₀ ∉ S →
      (M.updateRow r₀ (M r₀ + fun j => ∑ i ∈ S, M i j)).det = M.det := by
    intro S hr0
    induction S using Finset.induction_on with
    | empty =>
      have : (M r₀ + fun j => ∑ i ∈ (∅ : Finset ι), M i j) = M r₀ := by ext j; simp
      rw [this, Matrix.updateRow_eq_self]
    | @insert a T ha ih =>
      have hra : r₀ ≠ a := fun h => hr0 (h ▸ Finset.mem_insert_self a T)
      have hrT : r₀ ∉ T := fun h => hr0 (Finset.mem_insert_of_mem h)
      have hsplit : (M r₀ + fun j => ∑ i ∈ insert a T, M i j) =
          (M r₀ + fun j => ∑ i ∈ T, M i j) + M a := by
        ext j; simp only [Pi.add_apply, Finset.sum_insert ha]; ring
      rw [hsplit, Matrix.det_updateRow_add]
      have hzero : (M.updateRow r₀ (M a)).det = 0 := by
        refine Matrix.det_zero_of_row_eq hra ?_
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hra.symm]
      rw [hzero, add_zero, ih hrT]
  rw [hsub]
  exact hstep (univ.erase r₀) (Finset.notMem_erase r₀ univ)

private lemma hkC_det_eq_mul_hkB (m : ℕ) (b : Fin m → Bool) (n : ℤ) :
    (hkC m b n).det = n * (hkB m b n).det := by
  have h1 := det_updateRow_sum_all (hkC m b n) (wIdx m)
  have hsum : (fun j => ∑ i : Fin (m + 2), hkC m b n i j) =
      n • (fun j => if j = wIdx m then (0 : ℤ) else 1) := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = wIdx m
    · subst hj
      simp only [↓reduceIte, mul_zero]
      calc ∑ i : Fin (m + 2), hkC m b n i (wIdx m)
          = ∑ i : Fin (m + 2), e01 m i := Finset.sum_congr rfl fun i _ => by simp [hkC]
        _ = 0 := sum_e01 m
    · simp only [if_neg hj, mul_one]
      calc ∑ i : Fin (m + 2), hkC m b n i j
          = ∑ i : Fin (m + 2), hkA m b n i j := Finset.sum_congr rfl fun i _ => by simp [hkC, hj]
        _ = n := hkA_col_sum m b n j
  rw [hsum, Matrix.det_updateRow_smul] at h1
  rw [← h1]
  congr 2
  ext i j
  by_cases hi : i = wIdx m
  · subst hi; simp [hkB]
  · simp [hkB, hi]

private lemma det_hkA_bordered_zero (m : ℕ) (b : Fin m → Bool) (n' : ℤ) :
    (Matrix.of fun (i j : Fin (m + 3)) =>
      if hj : j = Fin.last (m + 2) then e01 (m + 1) i
      else if hi : i = Fin.last (m + 2) then 1
      else hkA m b n' ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))⟩
                    ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))⟩).det = 0 := by
  set Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
    if hj : j = Fin.last (m + 2) then e01 (m + 1) i
    else if hi : i = Fin.last (m + 2) then 1
    else hkA m b n' ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))⟩
                  ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))⟩
  have hdep : ∑ i : Fin (m + 2), Q i.castSucc = n' • Q (Fin.last (m + 2)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = Fin.last (m + 2)
    · subst hj
      have hlast : Q (Fin.last (m + 2)) (Fin.last (m + 2)) = 0 := by simp [Q, e01]
      rw [hlast, mul_zero]
      have hsum := sum_e01 (m + 1)
      rw [Fin.sum_univ_castSucc] at hsum
      have he_last : e01 (m + 1) (Fin.last (m + 2)) = 0 := by simp [e01]
      rw [he_last, add_zero] at hsum
      calc ∑ i : Fin (m + 2), Q i.castSucc (Fin.last (m + 2))
          = ∑ i : Fin (m + 2), e01 (m + 1) i.castSucc := Finset.sum_congr rfl fun i _ => by simp [Q]
        _ = 0 := hsum
    · have hlast : Q (Fin.last (m + 2)) j = 1 := by simp [Q, hj]
      rw [hlast, mul_one]
      let j' : Fin (m + 2) := ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))⟩
      calc ∑ i : Fin (m + 2), Q i.castSucc j
          = ∑ i : Fin (m + 2), hkA m b n' i j' :=
            Finset.sum_congr rfl fun i _ => by simp [Q, hj, Fin.castSucc_ne_last, j']
        _ = n' := hkA_col_sum m b n' j'
  have hrow_sum_eq_zero : ∀ S : Finset (Fin (m + 3)), Fin.last (m + 2) ∉ S →
      (Q.updateRow (Fin.last (m + 2)) (Q (Fin.last (m + 2)) + fun j => ∑ i ∈ S, Q i j)).det = Q.det := by
    intro S hnot
    induction S using Finset.induction_on with
    | empty =>
      have : (Q (Fin.last (m + 2)) + fun j => ∑ i ∈ (∅ : Finset _), Q i j) = Q (Fin.last (m + 2)) := by
        ext j; simp
      rw [this, Matrix.updateRow_eq_self]
    | @insert a T ha ih =>
      have hne : Fin.last (m + 2) ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a T)
      have hsplit : (Q (Fin.last (m + 2)) + fun j => ∑ i ∈ insert a T, Q i j) =
          (Q (Fin.last (m + 2)) + fun j => ∑ i ∈ T, Q i j) + Q a := by
        ext j; simp only [Pi.add_apply, Finset.sum_insert ha]; ring
      rw [hsplit, Matrix.det_updateRow_add]
      have hz : (Q.updateRow (Fin.last (m + 2)) (Q a)).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm])
      rw [hz, add_zero, ih (fun h => hnot (Finset.mem_insert_of_mem h))]
  have hsum_erase : (fun j => ∑ i ∈ univ.erase (Fin.last (m + 2)), Q i j) =
      n' • Q (Fin.last (m + 2)) := by
    ext j
    have h1 : ∑ i ∈ univ.erase (Fin.last (m + 2)), Q i j = ∑ i : Fin (m + 2), Q i.castSucc j := by
      have h := Finset.add_sum_erase univ (fun i => Q i j) (Finset.mem_univ (Fin.last (m + 2)))
      rw [Fin.sum_univ_castSucc] at h
      linarith
    rw [h1]
    simpa only [Finset.sum_apply] using congrFun hdep j
  by_cases hn' : n' = 0
  · have hz_sum : (fun j => ∑ i ∈ univ.erase (Fin.last (m + 2)), Q i j) = 0 := by
      rw [hsum_erase, hn', zero_smul]
    let r0 : Fin (m + 3) := Fin.castSucc ⟨0, by omega⟩
    have hr0_ne : r0 ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    have hsum0 : (fun j => ∑ i : Fin (m + 3), Q i j) = Q (Fin.last (m + 2)) := by
      ext j
      have h := Finset.add_sum_erase univ (fun i => Q i j) (Finset.mem_univ (Fin.last (m + 2)))
      have hz := congrFun hz_sum j
      simp only [Pi.zero_apply] at hz
      linarith
    have hstep_r0 : ∀ S : Finset (Fin (m + 3)), r0 ∉ S →
        (Q.updateRow r0 (Q r0 + fun j => ∑ i ∈ S, Q i j)).det = Q.det := by
      intro S hnot
      induction S using Finset.induction_on with
      | empty =>
        have : (Q r0 + fun j => ∑ i ∈ (∅ : Finset _), Q i j) = Q r0 := by ext j; simp
        rw [this, Matrix.updateRow_eq_self]
      | @insert a T ha ih =>
        have hne : r0 ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a T)
        have hsplit : (Q r0 + fun j => ∑ i ∈ insert a T, Q i j) =
            (Q r0 + fun j => ∑ i ∈ T, Q i j) + Q a := by
          ext j; simp only [Pi.add_apply, Finset.sum_insert ha]; ring
        rw [hsplit, Matrix.det_updateRow_add]
        have hz : (Q.updateRow r0 (Q a)).det = 0 :=
          Matrix.det_zero_of_row_eq hne (by rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm])
        rw [hz, add_zero, ih (fun h => hnot (Finset.mem_insert_of_mem h))]
    have htot := hstep_r0 ((univ.erase (Fin.last (m + 2))).erase r0)
      (by simp)
    have hrow_z : (Q r0 + fun j => ∑ i ∈ (univ.erase (Fin.last (m + 2))).erase r0, Q i j) = 0 := by
      ext j
      have hmem : r0 ∈ univ.erase (Fin.last (m + 2)) := Finset.mem_erase.mpr ⟨hr0_ne, Finset.mem_univ r0⟩
      have h := Finset.add_sum_erase (univ.erase (Fin.last (m + 2))) (fun i => Q i j) hmem
      have hz := congrFun hz_sum j
      simp only [Pi.zero_apply, Pi.add_apply] at hz ⊢
      linarith
    rw [hrow_z] at htot
    rw [← htot]
    exact Matrix.det_eq_zero_of_row_eq_zero r0 (by simp [Matrix.updateRow_self])
  · have hadd_z : (Q.updateRow (Fin.last (m + 2)) (n' • Q (Fin.last (m + 2)))).det = 0 := by
      rw [← hsum_erase]
      have h0 : (Q.updateRow (Fin.last (m + 2)) (Q (Fin.last (m + 2)) + fun j => ∑ i ∈ univ.erase (Fin.last (m + 2)), Q i j)).det =
          Q.det + (Q.updateRow (Fin.last (m + 2)) (fun j => ∑ i ∈ univ.erase (Fin.last (m + 2)), Q i j)).det := by
        rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
      have h1 := hrow_sum_eq_zero (univ.erase (Fin.last (m + 2))) (Finset.notMem_erase _ _)
      linarith
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self] at hadd_z
    exact (mul_eq_zero.mp hadd_z).resolve_left hn'

private lemma hkB_det_abs_one (m : ℕ) :
    ∀ (b : Fin m → Bool) (n : ℤ), |(hkB m b n).det| = 1 := by
  induction m with
  | zero =>
    intro b n
    have hdet : (hkB 0 b n).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [hkB, hkC, wIdx, e01]
    simp [hdet]
  | succ m ih =>
    intro b n
    let b₀ : Fin m → Bool := fun k => b k.castSucc
    let last : Bool := b (Fin.last m)
    let n' : ℤ := if last then n - 1 else n
    let sgn : ℤ := if last then 1 else -1
    let w : Fin (m + 2) := wIdx m
    let Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
      if hj : j = Fin.last (m + 2) then e01 (m + 1) i
      else if hi : i = Fin.last (m + 2) then 1
      else hkA m b₀ n' ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))⟩
                     ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))⟩
    have hB_eq : hkB (m + 1) b n =
        Q.updateRow w.castSucc (Q w.castSucc + Pi.single w.castSucc sgn) := by
      ext i j
      have hwm : wIdx (m + 1) = Fin.last (m + 2) := Fin.ext (by simp [wIdx])
      by_cases hj : j = Fin.last (m + 2)
      · subst hj
        have hne_w : Fin.last (m + 2) ≠ w.castSucc := (Fin.castSucc_ne_last w).symm
        by_cases hi : i = w.castSucc
        · subst hi
          simp [hkB, hkC, hwm, Q, Matrix.updateRow_self, hne_w, hne_w.symm]
        · by_cases hil : i = Fin.last (m + 2)
          · subst hil
            simp [hkB, hwm, Q, Matrix.updateRow_ne hne_w, e01]
          · simp [hkB, hkC, hwm, Q, Matrix.updateRow_ne hi, hil]
      · let j' : Fin (m + 2) := ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))⟩
        have hjj' : j = j'.castSucc := Fin.ext rfl
        by_cases hil : i = Fin.last (m + 2)
        · subst hil
          simp [hkB, hwm, Q, hj, Matrix.updateRow_ne (Fin.castSucc_ne_last w).symm]
        · let i' : Fin (m + 2) := ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hil (Fin.ext h))⟩
          have hii' : i = i'.castSucc := Fin.ext rfl
          have hdeg : (#(univ.filter (cadj (m + 1) b i'.castSucc ·)) : ℤ) =
              (#(univ.filter (cadj m b₀ i' ·)) : ℤ) +
              (if cadj (m + 1) b i'.castSucc (Fin.last (m + 2)) then (1 : ℤ) else 0) := by
            have hcard : #(univ.filter (cadj (m + 1) b i'.castSucc ·)) =
                #(univ.filter (cadj m b₀ i' ·)) +
                (if cadj (m + 1) b i'.castSucc (Fin.last (m + 2)) then 1 else 0) := by
              rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [cadj_castSucc, b₀]
            exact_mod_cast hcard
          by_cases hiw : i = w.castSucc
          · subst hiw
            have hi'_eq : i' = w := Fin.castSucc_inj.mp hii'.symm
            simp only [Matrix.updateRow_self, Pi.add_apply]
            have hBval : hkB (m + 1) b n w.castSucc j = hkA (m + 1) b n w.castSucc j := by
              simp [hkB, hkC, hwm, hj, Fin.castSucc_ne_last]
            rw [hBval]
            by_cases hjw : j = w.castSucc
            · subst hjw
              have hj'_eq : j' = w := Fin.castSucc_inj.mp hjj'.symm
              have hQval : Q w.castSucc w.castSucc = hkA m b₀ n' w w := by
                dsimp only [Q, Matrix.of_apply]
                rw [dif_neg hj, dif_neg (Fin.castSucc_ne_last w)]
                exact congrArg₂ (hkA m b₀ n') (Fin.ext rfl) (Fin.ext rfl)
              rw [hQval, ← hi'_eq]
              simp only [hkA, Matrix.of_apply, ↓reduceIte, Pi.single_eq_same, hdeg, cadj_castSucc_last]
              rw [hi'_eq]
              cases hlast : last
              · simp [n', sgn, hlast, last, w]; ring
              · simp [n', sgn, hlast, last, w]; ring
            · have hne' : w ≠ j' := fun h => hjw (by rw [hjj', h])
              have hne_cs : w.castSucc ≠ j'.castSucc := fun h => hne' (Fin.castSucc_inj.mp h)
              have hQval : Q w.castSucc j = hkA m b₀ n' w j' := by
                dsimp only [Q, Matrix.of_apply]
                rw [dif_neg hj, dif_neg (Fin.castSucc_ne_last w)]
                exact congrArg₂ (hkA m b₀ n') (Fin.ext rfl) (Fin.ext rfl)
              rw [hQval, Pi.single_eq_of_ne hjw, add_zero, hjj']
              simp only [hkA, Matrix.of_apply, if_neg hne_cs, if_neg hne', cadj_castSucc, b₀]
          · simp only [Matrix.updateRow_ne hiw]
            have hi_l : i ≠ ⟨m + 1 + 1, by omega⟩ := hil
            have hj_l : j ≠ ⟨m + 1 + 1, by omega⟩ := hj
            have hBval : hkB (m + 1) b n i j = hkA (m + 1) b n i j := by
              simp only [hkB, hkC, wIdx, Matrix.of_apply, dif_neg (Nat.succ_ne_zero m),
                if_neg hi_l, if_neg hj_l]
            rw [hBval]
            have hQval : Q i j = hkA m b₀ n' i' j' := by
              dsimp only [Q, Matrix.of_apply]
              rw [dif_neg hj, dif_neg hil]
            rw [hQval]
            by_cases hij : i = j
            · subst hij
              have hi'_ne_w : i' ≠ w := fun h => hiw (by rw [hii', h])
              have hj'_eq : j' = i' := Fin.castSucc_inj.mp (hjj'.symm.trans hii')
              rw [hii', hj'_eq]
              simp only [hkA, Matrix.of_apply, ↓reduceIte, hdeg, cadj_castSucc_last]
              cases hlast : last
              · simp [n', hlast, last]; exact hi'_ne_w
              · simp [n', hlast, last]; rw [if_neg hi'_ne_w]; ring
            · have hne' : i' ≠ j' := fun h => hij (by rw [hii', hjj', h])
              have hne_cs : i'.castSucc ≠ j'.castSucc := fun h => hne' (Fin.castSucc_inj.mp h)
              rw [hii', hjj']
              simp only [hkA, Matrix.of_apply, if_neg hne_cs, if_neg hne', cadj_castSucc, b₀]
    rw [hB_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
      det_hkA_bordered_zero m b₀ n', zero_add]
    rw [Matrix.det_succ_row _ w.castSucc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w.castSucc)]
    have hzero : ∑ j ∈ univ.erase w.castSucc,
        (-1 : ℤ) ^ ((w.castSucc : Fin (m + 3)) + j : ℕ) *
        (Q.updateRow w.castSucc (Pi.single w.castSucc sgn)) w.castSucc j *
        ((Q.updateRow w.castSucc (Pi.single w.castSucc sgn)).submatrix
          w.castSucc.succAbove j.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [hzero, add_zero, Matrix.updateRow_self, Pi.single_eq_same]
    have hsub_abs : |((Q.updateRow w.castSucc (Pi.single w.castSucc sgn)).submatrix
        w.castSucc.succAbove w.castSucc.succAbove).det| = 1 := by
      by_cases hm : m = 0
      · subst hm
        have hdet0 : ((Q.updateRow w.castSucc (Pi.single w.castSucc sgn)).submatrix
            w.castSucc.succAbove w.castSucc.succAbove).det = 1 := by
          rw [Matrix.det_fin_two]
          have h00 : (Q.updateRow w.castSucc (Pi.single w.castSucc sgn))
              (w.castSucc.succAbove 0) (w.castSucc.succAbove 0) = n' - 1 := by
            have hdeg1 : #(univ.filter (cadj 0 b₀ ⟨1, by omega⟩ ·)) = 1 := by
              have hset : univ.filter (cadj 0 b₀ ⟨1, by omega⟩ ·) = {⟨0, by omega⟩} := by
                ext x; fin_cases x <;> simp [cadj]
              rw [hset, Finset.card_singleton]
            simp only [Q, hkA, w, wIdx, Fin.succAbove, Matrix.of_apply]
            simpa using congrArg (fun k : ℕ => n' - (k : ℤ)) hdeg1
          have h01 : (Q.updateRow w.castSucc (Pi.single w.castSucc sgn))
              (w.castSucc.succAbove 0) (w.castSucc.succAbove 1) = -1 := by
            simp [Q, w, wIdx, e01, Fin.succAbove]
          have h10 : (Q.updateRow w.castSucc (Pi.single w.castSucc sgn))
              (w.castSucc.succAbove 1) (w.castSucc.succAbove 0) = 1 := by
            simp [Q, w, wIdx, Fin.succAbove]
          have h11 : (Q.updateRow w.castSucc (Pi.single w.castSucc sgn))
              (w.castSucc.succAbove 1) (w.castSucc.succAbove 1) = 0 := by
            simp [Q, w, wIdx, e01, Fin.succAbove]
          simp only [Matrix.submatrix_apply, h00, h01, h10, h11]; ring
        rw [hdet0]; norm_num
      · have hsub : (Q.updateRow w.castSucc (Pi.single w.castSucc sgn)).submatrix
            w.castSucc.succAbove w.castSucc.succAbove = hkB m b₀ n' := by
          ext i j
          simp only [Matrix.submatrix_apply]
          rw [Matrix.updateRow_ne (Fin.succAbove_ne _ _)]
          have hw_last : wIdx m = Fin.last (m + 1) := by
            apply Fin.ext; simp [wIdx, hm]
          have hw_sa : ∀ u : Fin (m + 1), w.succAbove u = u.castSucc := fun u => by
            change (wIdx m).succAbove u = u.castSucc
            rw [hw_last]; exact congrFun Fin.succAbove_last u
          have hcases : ∀ t : Fin (m + 2), t = Fin.last (m + 1) ∨ ∃ u : Fin (m + 1), t = u.castSucc := fun t =>
            Fin.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) t
          rcases hcases i with rfl | ⟨u, rfl⟩ <;> rcases hcases j with rfl | ⟨v, rfl⟩
          · simp [Q, hkB, hw_last, e01]
          · simp [Q, hkB, hw_last, Fin.castSucc_ne_last]
          · simp [Q, hkB, hkC, hw_last, hw_sa, Fin.castSucc_ne_last, e01]
          · rw [show w.castSucc.succAbove u.castSucc = u.castSucc.castSucc by
                change (wIdx m).castSucc.succAbove u.castSucc = u.castSucc.castSucc
                rw [hw_last]; exact Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
                show w.castSucc.succAbove v.castSucc = v.castSucc.castSucc by
                change (wIdx m).castSucc.succAbove v.castSucc = v.castSucc.castSucc
                rw [hw_last]; exact Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
            simp only [Q, hkB, hkC, hw_last, Matrix.of_apply, dif_neg (Fin.castSucc_ne_last _),
              if_neg (Fin.castSucc_ne_last _)]
            exact congrArg₂ (hkA m b₀ n') (Fin.ext rfl) (Fin.ext rfl)
        rw [hsub]; exact ih b₀ n'
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsgn : |sgn| = 1 := by dsimp [sgn]; cases last <;> norm_num
    rw [hsgn, one_mul, hsub_abs]

end R11H1R1H1Helpers

open Classical in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1.H1 := by
  intro m b n
  have h1 := hkC_det_eq_mul_hkB m b n
  have h2 := hkB_det_abs_one m b n
  change |(hkC m b n).det| = |n|
  rw [h1, abs_mul, h2, mul_one]
