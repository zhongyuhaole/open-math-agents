import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H1_R1
import Mathlib

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2.H3.R4.H1.R1.H1
-- Unimodularity det(hm b) = 1 for all m ≥ 4 and b : Fin m → Bool, combining the prefix-toggle
-- complement-Laplacian determinant theorem (|C(m, b, n).det| = |n|) and Desnanot–Jacobi.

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


private lemma hkC_det_abs_eq (m : ℕ) (b : Fin m → Bool) (n : ℤ) :
    |(hkC m b n).det| = |n| := by
  have h1 := hkC_det_eq_mul_hkB m b n
  have h2 := hkB_det_abs_one m b n
  rw [h1, abs_mul, h2, mul_one]

section R11H1R1H2Helpers

open Finset Matrix Polynomial

/-! ### 1. General 2×2 Desnanot–Jacobi identity over any integral domain -/

private lemma card_erase_two_fin {n : ℕ} (p q : Fin (n + 2)) (hpq : p ≠ q) :
    ((univ.erase p).erase q).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
  rfl

private lemma det_adjugate_two_cols_ne {S : Type*} [CommRing S] [IsDomain S] {n : ℕ}
    (N : Matrix (Fin (n + 2)) (Fin (n + 2)) S) (p q : Fin (n + 2)) (hpq : p ≠ q)
    (hNdet : N.det ≠ 0) :
    (N.submatrix p.succAbove p.succAbove).det * (N.submatrix q.succAbove q.succAbove).det -
    (N.submatrix p.succAbove q.succAbove).det * (N.submatrix q.succAbove p.succAbove).det =
      N.det *
        (N.submatrix (((univ.erase p).erase q).orderEmbOfFin (card_erase_two_fin p q hpq))
          (((univ.erase p).erase q).orderEmbOfFin (card_erase_two_fin p q hpq))).det := by
  let J : Matrix (Fin (n + 2)) (Fin (n + 2)) S := .of fun i j =>
    if j = p then N.adjugate i p
    else if j = q then N.adjugate i q
    else if i = j then 1 else 0
  have hNJ : N * J = .of fun i j =>
    if j = p then (if i = p then N.det else 0)
    else if j = q then (if i = q then N.det else 0)
    else N i j := by
    ext i j
    by_cases hjp : j = p
    · subst hjp
      have h := congrFun (congrFun (Matrix.mul_adjugate N) i) j
      simpa [J, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply] using h
    · by_cases hjq : j = q
      · subst hjq
        have h := congrFun (congrFun (Matrix.mul_adjugate N) i) j
        simpa [J, hjp, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply] using h
      · simp only [Matrix.mul_apply, J, Matrix.of_apply, if_neg hjp, if_neg hjq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, mul_one]
        have hz : ∑ x ∈ univ.erase j, N i x * (if x = j then (1 : S) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1, mul_zero]
        rw [hz, add_zero]
  have hcol_diag : ∀ {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) S) (c : Fin (k + 1)) (d : S),
      (∀ i, A i c = if i = c then d else 0) →
      A.det = d * (A.submatrix c.succAbove c.succAbove).det := by
    intro k A c d hc
    rw [Matrix.det_succ_column A c, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hz : ∑ i ∈ univ.erase c, (-1 : S) ^ ((i : ℕ) + (c : ℕ)) * A i c *
        (A.submatrix i.succAbove c.succAbove).det = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hc i, if_neg (Finset.mem_erase.mp hi).1, mul_zero, zero_mul]
    rw [hz, add_zero, hc c, if_pos rfl, Even.neg_one_pow ⟨c.1, rfl⟩, one_mul]
  have hdet_two : ∀ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) S),
      (∀ i j, j ≠ p → j ≠ q → A i j = if i = j then 1 else 0) →
      A.det = A p p * A q q - A p q * A q p := by
    intro A hA
    let σ : Fin (n + 2) ≃ Fin (n + 2) :=
      (Equiv.swap (1 : Fin (n + 2)) ((Equiv.swap (0 : Fin (n + 2)) p).symm q)).trans
        (Equiv.swap (0 : Fin (n + 2)) p)
    have h0_ne_q : (0 : Fin (n + 2)) ≠ (Equiv.swap (0 : Fin (n + 2)) p).symm q := by
      intro h
      have := congrArg (Equiv.swap (0 : Fin (n + 2)) p) h
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply] at this
      exact hpq this
    have h01_ne : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hσ0 : σ 0 = p := by
      simp only [σ, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h01_ne h0_ne_q, Equiv.swap_apply_left]
    have hσ1 : σ 1 = q := by
      simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
    let B : Matrix (Fin (n + 2)) (Fin (n + 2)) S := A.submatrix σ σ
    have hB_diag : ∀ i j : Fin (n + 2), 2 ≤ j.1 → B i j = if i = j then 1 else 0 := by
      intro i j hj
      have hjp : σ j ≠ p := by
        rw [← hσ0]; intro h; have := congrArg Fin.val (σ.injective h); change j.1 = 0 at this; omega
      have hjq : σ j ≠ q := by
        rw [← hσ1]; intro h; have := congrArg Fin.val (σ.injective h); change j.1 = 1 at this; omega
      simpa [B, σ.injective.eq_iff] using hA (σ i) (σ j) hjp hjq
    have hdrop_rest : ∀ (k : ℕ) (hk : 2 ≤ k) (C : Matrix (Fin k) (Fin k) S),
        (∀ i j : Fin k, 2 ≤ j.1 → C i j = if i = j then 1 else 0) →
        C.det = C ⟨0, by omega⟩ ⟨0, by omega⟩ * C ⟨1, by omega⟩ ⟨1, by omega⟩ -
                C ⟨0, by omega⟩ ⟨1, by omega⟩ * C ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro C _
        exact Matrix.det_fin_two C
      | succ r hr ih =>
        intro C hC
        have hc := hcol_diag C (Fin.last r) 1 (fun i => hC i (Fin.last r) (by simp; omega))
        rw [hc, one_mul]
        have hsub_C : ∀ i j : Fin r, 2 ≤ j.1 →
            C.submatrix (Fin.last r).succAbove (Fin.last r).succAbove i j = if i = j then 1 else 0 := by
          intro i j hj
          simp only [Matrix.submatrix_apply, Fin.succAbove_last]
          simpa [Fin.castSucc_inj] using hC i.castSucc j.castSucc hj
        rw [ih _ hsub_C]
        simp [Matrix.submatrix_apply, Fin.succAbove_last]
    have hdetB := hdrop_rest (n + 2) (by omega) B hB_diag
    have h0eq : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    have h1eq : (⟨1, by omega⟩ : Fin (n + 2)) = 1 := rfl
    rw [h0eq, h1eq] at hdetB
    rw [← Matrix.det_submatrix_equiv_self σ A]
    simpa only [B, Matrix.submatrix_apply, hσ0, hσ1] using hdetB
  have hdetJ : J.det = N.adjugate p p * N.adjugate q q - N.adjugate p q * N.adjugate q p := by
    have h := hdet_two J (fun i j hjp hjq => by simp [J, hjp, hjq])
    simpa [J, hpq.symm] using h
  have hadj_prod : N.adjugate p p * N.adjugate q q - N.adjugate p q * N.adjugate q p =
      (N.submatrix p.succAbove p.succAbove).det * (N.submatrix q.succAbove q.succAbove).det -
      (N.submatrix p.succAbove q.succAbove).det * (N.submatrix q.succAbove p.succAbove).det := by
    have hEntry : ∀ i j : Fin (n + 2),
        N.adjugate i j = (-1 : S) ^ ((i : ℕ) + (j : ℕ)) * (N.submatrix j.succAbove i.succAbove).det := by
      intro i j
      rw [Matrix.adjugate_apply, Matrix.det_succ_row (N.updateRow j (Pi.single i 1)) j]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz : ∑ c ∈ univ.erase i, (-1 : S) ^ ((j : ℕ) + (c : ℕ)) *
          (N.updateRow j (Pi.single i 1)) j c *
          ((N.updateRow j (Pi.single i 1)).submatrix j.succAbove c.succAbove).det = 0 :=
        Finset.sum_eq_zero fun c hc => by
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne (Finset.mem_erase.mp hc).1]
      rw [hz, add_zero, Matrix.updateRow_self, Pi.single_eq_same, mul_one, add_comm]
      congr 2
      ext r c
      simp [Matrix.submatrix_apply]
    rw [hEntry p p, hEntry q q, hEntry p q, hEntry q p]
    have hs1 : (-1 : S) ^ ((p : ℕ) + (p : ℕ)) * (-1 : S) ^ ((q : ℕ) + (q : ℕ)) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨p.1 + q.1, by ring⟩
    have hs2 : (-1 : S) ^ ((p : ℕ) + (q : ℕ)) * (-1 : S) ^ ((q : ℕ) + (p : ℕ)) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨p.1 + q.1, by ring⟩
    linear_combination
      ((N.submatrix p.succAbove p.succAbove).det * (N.submatrix q.succAbove q.succAbove).det) * hs1 -
      ((N.submatrix p.succAbove q.succAbove).det * (N.submatrix q.succAbove p.succAbove).det) * hs2
  let Sset := (univ.erase p).erase q
  let emb := Sset.orderEmbOfFin (card_erase_two_fin p q hpq)
  have hdetNJ : (N * J).det = N.det * N.det * (N.submatrix emb emb).det := by
    let f : Fin (n + 2) → Fin (n + 2) := fun i =>
      if h0 : i.1 = 0 then p
      else if h1 : i.1 = 1 then q
      else emb ⟨i.1 - 2, by omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with hi0 hi1 hj0 hj1 hj0' hj1'
      · exact Fin.ext (by omega)
      · exact absurd hij hpq
      · have hmem : emb ⟨j.1 - 2, by omega⟩ ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
        have : p ∈ Sset := hij ▸ hmem; simp [Sset] at this
      · exact absurd hij.symm hpq
      · exact Fin.ext (by omega)
      · have hmem : emb ⟨j.1 - 2, by omega⟩ ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
        have : q ∈ Sset := hij ▸ hmem; simp [Sset] at this
      · have hmem : emb ⟨i.1 - 2, by omega⟩ ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
        have : p ∈ Sset := hij.symm ▸ hmem; simp [Sset] at this
      · have hmem : emb ⟨i.1 - 2, by omega⟩ ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
        have : q ∈ Sset := hij.symm ▸ hmem; simp [Sset] at this
      · have hv := congrArg Fin.val (emb.injective hij)
        exact Fin.ext (by simp at hv; omega)
    let σ : Fin (n + 2) ≃ Fin (n + 2) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ0 : σ 0 = p := by simp [σ, f]
    have hσ1 : σ 1 = q := by simp [σ, f]
    have hσ_emb : ∀ t : Fin n, σ t.succ.succ = emb t := fun t => by
      have h0 : ¬ (t.1 + 2 = 0) := by omega
      have h1 : ¬ (t.1 + 2 = 1) := by omega
      simp only [σ, Equiv.ofBijective_apply, f, Fin.val_succ, dif_neg h0, dif_neg h1]
      exact congrArg emb (Fin.ext (by simp))
    rw [← Matrix.det_submatrix_equiv_self σ (N * J)]
    have hc0 : ∀ i : Fin (n + 2), ((N * J).submatrix σ σ) i 0 =
        if i = 0 then N.det else 0 := by
      intro i; rw [Matrix.submatrix_apply, hNJ, Matrix.of_apply, hσ0, if_pos rfl]
      by_cases hi : i = 0
      · subst hi; simp [hσ0]
      · have hne : σ i ≠ p := by rw [← hσ0]; exact σ.injective.ne hi
        simp [hi, hne]
    have hpeel0 := hcol_diag ((N * J).submatrix σ σ) 0 N.det hc0
    have hc1 : ∀ i : Fin (n + 1),
        (((N * J).submatrix σ σ).submatrix (0 : Fin (n + 2)).succAbove
          (0 : Fin (n + 2)).succAbove) i 0 =
        if i = 0 then N.det else 0 := by
      intro i; rw [hNJ]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        hσ1, if_neg hpq.symm, ↓reduceIte]
      have heq : σ i.succ = q ↔ i = 0 := by
        rw [← hσ1, σ.injective.eq_iff]
        exact ⟨fun h => Fin.ext (by have := congrArg Fin.val h; change i.1 + 1 = 1 at this; change i.1 = 0; omega),
               fun h => by subst h; rfl⟩
      simp [heq]
    have hpeel1 := hcol_diag _ (0 : Fin (n + 1)) N.det hc1
    rw [hpeel0, hpeel1, ← mul_assoc]
    congr 1
    refine congrArg Matrix.det ?_
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    rw [hNJ]
    have hjp : emb j ≠ p := by
      intro h; have hmem : emb j ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
      rw [h] at hmem; simp [Sset] at hmem
    have hjq : emb j ≠ q := by
      intro h; have hmem : emb j ∈ Sset := Finset.orderEmbOfFin_mem Sset _ _
      rw [h] at hmem; simp [Sset] at hmem
    simp only [hσ_emb, Matrix.of_apply, hjp, hjq, ↓reduceIte]
  have hmul_eq : N.det * J.det = (N * J).det := (Matrix.det_mul N J).symm
  rw [hdetJ, hadj_prod, hdetNJ] at hmul_eq
  exact mul_left_cancel₀ hNdet (by simpa only [mul_assoc] using hmul_eq)

private lemma det_adjugate_two_cols {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (p q : Fin (n + 2)) (hpq : p ≠ q) :
    (M.submatrix p.succAbove p.succAbove).det * (M.submatrix q.succAbove q.succAbove).det -
    (M.submatrix p.succAbove q.succAbove).det * (M.submatrix q.succAbove p.succAbove).det =
      M.det *
        (M.submatrix (((univ.erase p).erase q).orderEmbOfFin (card_erase_two_fin p q hpq))
          (((univ.erase p).erase q).orderEmbOfFin (card_erase_two_fin p q hpq))).det := by
  let MP : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial R) :=
    M.map (Polynomial.C : R →+* Polynomial R) + (Polynomial.X : Polynomial R) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial R))
  have hMP_det_ne : MP.det ≠ 0 := by
    have hcoeff : MP.det.coeff (n + 2) = 1 := by
      rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin (n + 2))))]
      have hdiag_coeff : ((∏ i : Fin (n + 2), MP i i) : Polynomial R).coeff (n + 2) = 1 := by
        have hmonic : (∏ i : Fin (n + 2), MP i i).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => by
            dsimp [MP]
            simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              smul_eq_mul, mul_one, add_comm]
            exact Polynomial.monic_X_add_C (M i i)
        have hdeg : (∏ i : Fin (n + 2), MP i i).natDegree = n + 2 := by
          rw [Polynomial.natDegree_prod _ _ fun i _ => (by
            dsimp [MP]; simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, smul_eq_mul, mul_one, add_comm]
            exact (Polynomial.monic_X_add_C (M i i)).ne_zero)]
          calc ∑ i : Fin (n + 2), (MP i i).natDegree
              = ∑ _i : Fin (n + 2), 1 := Finset.sum_congr rfl fun i _ => by
                dsimp [MP]; simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                  Matrix.one_apply_eq, smul_eq_mul, mul_one, add_comm]
                exact Polynomial.natDegree_X_add_C (M i i)
            _ = n + 2 := by simp
        have hcoef : (∏ i : Fin (n + 2), MP i i).coeff (∏ i : Fin (n + 2), MP i i).natDegree = 1 :=
          hmonic.leadingCoeff
        rwa [hdeg] at hcoef
      have hrest_zero : (∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin (n + 2))),
          Equiv.Perm.sign σ • ∏ i : Fin (n + 2), MP (σ i) i).coeff (n + 2) = 0 := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
        have hlt_n : (∏ i : Fin (n + 2), MP (σ i) i).natDegree < n + 2 := by
          have hex : ∃ i₀ : Fin (n + 2), σ i₀ ≠ i₀ := by
            by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have hprod_deg : (∏ i : Fin (n + 2), MP (σ i) i).natDegree ≤ ∑ i : Fin (n + 2), (MP (σ i) i).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have hle1 : ∀ i : Fin (n + 2), (MP (σ i) i).natDegree ≤ 1 := fun i => by
            dsimp [MP]; by_cases h : σ i = i
            · change (Polynomial.C (M (σ i) i) + Polynomial.X * (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial R)) (σ i) i).natDegree ≤ 1
              rw [h, Matrix.one_apply_eq, mul_one, add_comm]
              exact (Polynomial.natDegree_X_add_C (M i i)).le
            · simp [h, Matrix.one_apply_ne h]
          have h0 : (MP (σ i₀) i₀).natDegree = 0 := by
            dsimp [MP]; simp [hi₀, Matrix.one_apply_ne hi₀]
          have hsum_lt : ∑ i : Fin (n + 2), (MP (σ i) i).natDegree < n + 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0, zero_add]
            calc ∑ i ∈ univ.erase i₀, (MP (σ i) i).natDegree
                ≤ ∑ _i ∈ univ.erase i₀, 1 := Finset.sum_le_sum fun i _ => hle1 i
              _ = n + 1 := by simp [Finset.card_erase_of_mem]
              _ < n + 2 := by omega
          exact lt_of_le_of_lt hprod_deg hsum_lt
        rw [Polynomial.coeff_smul]
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_n]
      rw [Polynomial.coeff_add, hrest_zero, add_zero]
      simpa using hdiag_coeff
    intro hz
    rw [hz, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff.symm
  have hpoly := det_adjugate_two_cols_ne MP p q hpq hMP_det_ne
  have heval := congrArg (Polynomial.eval (0 : R)) hpoly
  have hMP_eval : ∀ (r c : Fin (n + 2)), (MP r c).eval 0 = M r c := fun r c => by
    dsimp [MP]; by_cases h : r = c <;> simp [h, Matrix.one_apply]
  have hsub_eval : ∀ {k : ℕ} (f g : Fin k → Fin (n + 2)),
      (MP.submatrix f g).det.eval 0 = (M.submatrix f g).det := fun f g => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; exact hMP_eval (f i) (g j)
  have hdet_eval : MP.det.eval 0 = M.det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; exact hMP_eval i j
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, hsub_eval, hdet_eval] at heval
  exact heval

/-! ### 2. Cofactor invariance & elementary pair-addition matrix `E01` -/

private lemma det_updateRow_sum_all_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (r₀ : ι) :
    (M.updateRow r₀ (fun j => ∑ i : ι, M i j)).det = M.det := by
  have hsub : (fun j => ∑ i : ι, M i j) = M r₀ + fun j => ∑ i ∈ univ.erase r₀, M i j := by
    ext j; exact (Finset.add_sum_erase univ (fun i => M i j) (Finset.mem_univ r₀)).symm
  have hstep : ∀ S : Finset ι, r₀ ∉ S →
      (M.updateRow r₀ (M r₀ + fun j => ∑ i ∈ S, M i j)).det = M.det := by
    intro S hnot
    induction S using Finset.induction_on with
    | empty =>
      have : (M r₀ + fun j => ∑ i ∈ (∅ : Finset ι), M i j) = M r₀ := by ext j; simp
      rw [this, Matrix.updateRow_eq_self]
    | @insert a T ha ih =>
      have hne : r₀ ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a T)
      have hsplit : (M r₀ + fun j => ∑ i ∈ insert a T, M i j) =
          (M r₀ + fun j => ∑ i ∈ T, M i j) + M a := by
        ext j; simp only [Pi.add_apply, Finset.sum_insert ha]; ring
      rw [hsplit, Matrix.det_updateRow_add]
      have hz : (M.updateRow r₀ (M a)).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm])
      rw [hz, add_zero, ih (fun h => hnot (Finset.mem_insert_of_mem h))]
  rw [hsub]; exact hstep (univ.erase r₀) (Finset.notMem_erase _ _)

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

private def add01 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := .of fun i j =>
  if i = (0 : Fin (n + 2)) ∧ j = (1 : Fin (n + 2)) then 1 else if i = j then 1 else 0

private lemma add01_det (n : ℕ) : (add01 n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [add01]
  · intro i j hji
    have hji' : j < i := hji
    have hne : ¬ (i = (0 : Fin (n + 2)) ∧ j = 1) := fun ⟨hi, _⟩ => by
      subst hi; exact absurd hji' (Fin.not_lt_zero _)
    have hij : i ≠ j := ne_of_gt hji'
    simp only [add01, Matrix.of_apply, if_neg hne, if_neg hij]

private lemma add01_mul_apply {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (i j : Fin (n + 2)) :
    (add01 n * M) i j = if i = 0 then M 0 j + M 1 j else M i j := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  simp only [Matrix.mul_apply, add01, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
    have hm1 : (1 : Fin (n + 2)) ∈ univ.erase (0 : Fin (n + 2)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hz : ∑ x ∈ (univ.erase (0 : Fin (n + 2))).erase 1,
        (if (0 : Fin (n + 2)) = 0 ∧ x = 1 then (1 : ℤ) else if (0 : Fin (n + 2)) = x then 1 else 0) * M x j = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]
    rw [hz, add_zero]; simp [h01]
  · rw [if_neg hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz : ∑ x ∈ univ.erase i,
        (if i = (0 : Fin (n + 2)) ∧ x = 1 then (1 : ℤ) else if i = x then 1 else 0) * M x j = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hi, (Finset.mem_erase.mp hx).1.symm]
    rw [hz, add_zero]; simp [hi]

private lemma mul_add01T_apply {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (i j : Fin (n + 2)) :
    (M * (add01 n).transpose) i j = if j = 0 then M i 0 + M i 1 else M i j := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, add01, Matrix.of_apply]
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
    have hm1 : (1 : Fin (n + 2)) ∈ univ.erase (0 : Fin (n + 2)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hz : ∑ x ∈ (univ.erase (0 : Fin (n + 2))).erase 1,
        M i x * (if (0 : Fin (n + 2)) = 0 ∧ x = 1 then (1 : ℤ) else if (0 : Fin (n + 2)) = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]
    rw [hz, add_zero]; simp [h01]
  · rw [if_neg hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hz : ∑ x ∈ univ.erase j,
        M i x * (if j = (0 : Fin (n + 2)) ∧ x = 1 then (1 : ℤ) else if j = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hj, (Finset.mem_erase.mp hx).1.symm]
    rw [hz, add_zero]; simp [hj]

private lemma add01_conj_apply {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (i j : Fin (n + 2)) :
    (add01 n * M * (add01 n).transpose) i j =
      if i = 0 then (if j = 0 then M 0 0 + M 0 1 + (M 1 0 + M 1 1) else M 0 j + M 1 j)
      else (if j = 0 then M i 0 + M i 1 else M i j) := by
  rw [mul_add01T_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp only [↓reduceIte, add01_mul_apply]; ring
  · subst hi; simp only [↓reduceIte, hj, add01_mul_apply]
  · subst hj; simp only [hi, ↓reduceIte, add01_mul_apply]
  · simp only [hi, hj, ↓reduceIte, add01_mul_apply]

/-! ### 3. Complement-Laplacian identity -/

private lemma cadj_eq_not_adj {m : ℕ} (b : Fin m → Bool)
    (cadj : Fin (m + 2) → Fin (m + 2) → Bool)
    (hcadj : cadj = fun i j =>
      if hij : i = j then false
      else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = 1 then true
      else let w := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
      then decide (a ≠ w) else decide (a = w))
    (adj : Fin (m + 3) → Fin (m + 3) → Bool)
    (hadj : adj = fun i j =>
      if hij : i = j then false
      else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = m + 2 then true
      else if hc1 : c = 1 then false
      else let w' := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
      then decide (a = w') else decide (a ≠ w'))
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    adj i.castSucc j.castSucc = !(cadj i j) := by
  subst hcadj; subst hadj
  have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
  dsimp only
  rw [dif_neg hne, dif_neg hij]
  have hmax_lt : max i.1 j.1 < m + 2 := max_lt i.2 j.2
  have hnm : max i.castSucc.1 j.castSucc.1 ≠ m + 2 := by simp; omega
  rw [dif_neg hnm]
  by_cases hc1 : max i.1 j.1 = 1
  · have hc1' : max i.castSucc.1 j.castSucc.1 = 1 := by simpa using hc1
    rw [dif_pos hc1', dif_pos hc1]; rfl
  · have hc1' : max i.castSucc.1 j.castSucc.1 ≠ 1 := by simpa using hc1
    rw [dif_neg hc1', dif_neg hc1]
    have hidx : (⟨max i.castSucc.1 j.castSucc.1 - 2,
        by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); simp at hnm hc1' ⊢; omega⟩ : Fin m) =
        ⟨max i.1 j.1 - 2,
        by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ :=
      Fin.ext (by simp)
    rw [hidx]
    cases b ⟨max i.1 j.1 - 2, by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false', decide_eq_true_iff]
      simp [Fin.val_castSucc]
    · simp only [↓reduceIte]
      by_cases h : min i.1 j.1 = (if max i.1 j.1 = 2 then 0 else max i.1 j.1 - 1) <;>
        simp [Fin.val_castSucc, h]

end R11H1R1H2Helpers

open Classical Finset Matrix in
private lemma det_hm_eq_one_of_C (m : ℕ) (b : Fin m → Bool) :
    let cadj (i j : Fin (m + 2)) : Bool :=
      if hij : i = j then false
      else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = 1 then true
      else let w := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩
      then decide (a ≠ w) else decide (a = w)
    let w : Fin (m + 2) := if hm : m = 0 then ⟨0, by omega⟩ else ⟨m + 1, by omega⟩
    let C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j =>
      if j = w then (if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0)
      else if i = j then (m + 3 : ℤ) - #(univ.filter (cadj i ·))
      else if cadj i j then 1 else 0
    |C.det| = (m + 3 : ℤ) →
    let adj (i j : Fin (m + 3)) : Bool :=
      if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = m + 2 then true else if hc1 : c = 1 then false else let w' := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w') else decide (a ≠ w')
    let L : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
      if i = j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
    let dl {k} (f : Fin k → Fin (m + 3)) := (L.submatrix f f).det
    let s (i : Fin m) : Finset (Fin (m + 3)) :=
      if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
    Matrix.det (![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
      ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]) = 1 := by
  intro cadj w C hC adj L dl s
  by_cases hm : m = 0
  · subst hm
    have hadj_eq : ∀ i j : Fin 3, adj i j = decide ((i.1 = 2 ∧ j.1 ≠ 2) ∨ (j.1 = 2 ∧ i.1 ≠ 2)) := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    have hL_eq : ∀ i j : Fin 3, L i j =
        if i = j then (if i.1 = 2 then 2 else 1)
        else if (i.1 = 2 ∨ j.1 = 2) then -1 else 0 := by
      intro i j
      dsimp only [L, Matrix.of_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl]
        have hflt : (univ.filter fun x : Fin 3 => adj i x = true) =
            univ.filter fun x : Fin 3 => decide ((i.1 = 2 ∧ x.1 ≠ 2) ∨ (x.1 = 2 ∧ i.1 ≠ 2)) = true :=
          Finset.filter_congr fun x _ => by rw [hadj_eq]
        rw [show (#(univ.filter (adj i ·)) : ℤ) = (#(univ.filter fun x : Fin 3 => decide ((i.1 = 2 ∧ x.1 ≠ 2) ∨ (x.1 = 2 ∧ i.1 ≠ 2)) = true) : ℤ) by
          congr 1; exact congrArg Finset.card (by convert hflt)]
        fin_cases i <;> decide
      · rw [if_neg h, hadj_eq]
        fin_cases i <;> fin_cases j <;> simp_all
    change (Matrix.of ![![dl fun i : Fin 1 => ⟨i.1 + 2, by omega⟩, dl fun i : Fin 2 => ⟨i.1 + 1, by omega⟩],
        ![(Matrix.of fun i j : Fin 0 => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin 1 => ⟨i.1, by omega⟩]]).det = 1
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, dl,
      Matrix.det_fin_zero, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.det_fin_two]
    change L 2 2 * L 0 0 - (L 1 1 * L 2 2 - L 1 2 * L 2 1) * 1 = 1
    rw [hL_eq 2 2, hL_eq 0 0, hL_eq 1 1, hL_eq 1 2, hL_eq 2 1]
    decide
  · have hw_eq : w = Fin.last (m + 1) := by apply Fin.ext; simp [w, hm]
    have hadj_symm : ∀ i j : Fin (m + 3), adj i j = adj j i := fun i j => by
      dsimp only [adj]; by_cases h : i = j
      · subst h; simp
      · rw [dif_neg h, dif_neg (Ne.symm h)]; simp only [min_comm, max_comm]
    have hadj_last : ∀ i : Fin (m + 2), adj i.castSucc (Fin.last (m + 2)) = true := fun i => by
      dsimp only [adj]; rw [dif_neg (Fin.castSucc_ne_last i)]
      have hmax : max i.castSucc.1 (Fin.last (m + 2)).1 = m + 2 := Nat.max_eq_right (by simp)
      simp [hmax]
    have hL_apply : ∀ i j : Fin (m + 3),
        L i j = if i = j then (#(univ.filter (adj i ·)) : ℤ) else if adj i j then -1 else 0 := fun _ _ => rfl
    have hL_symm : ∀ i j : Fin (m + 3), L i j = L j i := fun i j => by
      rw [hL_apply, hL_apply]; by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), hadj_symm]
    have hL_row_sum : ∀ i : Fin (m + 3), ∑ j : Fin (m + 3), L i j = 0 := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : L i i = (#(univ.filter (adj i ·)) : ℤ) := by rw [hL_apply, if_pos rfl]
      have h1 : ∑ j ∈ univ.erase i, - L i j = ∑ j ∈ univ.erase i, if adj i j then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun j hj => by
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [hL_apply, if_neg hne]; split_ifs <;> ring
      have h2 : ∑ j ∈ univ.erase i, (if adj i j then (1 : ℤ) else 0) =
          (#(univ.filter (adj i ·)) : ℤ) := by
        rw [Finset.sum_boole]
        exact_mod_cast congrArg Finset.card (by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨by intro heq; subst heq; simp [adj] at h, h⟩⟩)
      have hoff : ∑ j ∈ univ.erase i, L i j = - (#(univ.filter (adj i ·)) : ℤ) := by
        have hneg : ∑ j ∈ univ.erase i, - L i j = - ∑ j ∈ univ.erase i, L i j :=
          Finset.sum_neg_distrib (fun j => L i j)
        linarith
      rw [hdiag, hoff, add_neg_cancel]
    let L₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := L.submatrix Fin.castSucc Fin.castSucc
    let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j =>
      if i = j then (m + 3 : ℤ) - #(univ.filter (cadj i ·))
      else if cadj i j then 1 else 0
    have hL0_eq_A_sub_1 : ∀ i j : Fin (m + 2), L₀ i j = A i j - 1 := by
      intro i j; by_cases hij : i = j
      · subst hij
        have hdeg : #(univ.filter (adj i.castSucc ·)) + #(univ.filter (cadj i ·)) = m + 2 := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, hadj_last i]
          simp only [↓reduceIte]
          have hsum_eq : ∑ x : Fin (m + 2), ((if adj i.castSucc x.castSucc = true then 1 else 0) +
              (if cadj i x = true then 1 else 0)) = m + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hz : (if adj i.castSucc i.castSucc = true then 1 else 0) +
                (if cadj i i = true then 1 else 0) = 0 := by simp [adj, cadj]
            rw [hz, zero_add]
            calc ∑ x ∈ univ.erase i, ((if adj i.castSucc x.castSucc = true then 1 else 0) +
                    (if cadj i x = true then 1 else 0))
                = ∑ _x ∈ univ.erase i, 1 := Finset.sum_congr rfl fun x hx => by
                  rw [cadj_eq_not_adj b cadj rfl adj rfl i x (Finset.mem_erase.mp hx).1.symm]
                  cases cadj i x <;> simp
              _ = m + 1 := by simp [Finset.card_erase_of_mem]
          rw [Finset.sum_add_distrib] at hsum_eq; omega
        simp only [L₀, A, Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte, hL_apply]
        have hd_z : (#(univ.filter (adj i.castSucc ·)) : ℤ) + (#(univ.filter (cadj i ·)) : ℤ) = m + 2 := by
          exact_mod_cast hdeg
        linarith
      · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp only [L₀, A, Matrix.submatrix_apply, Matrix.of_apply, if_neg hij, hL_apply, if_neg hne]
        rw [cadj_eq_not_adj b cadj rfl adj rfl i j hij]
        cases cadj i j <;> norm_num
    have hL0_col_sum : ∀ j : Fin (m + 2), ∑ i : Fin (m + 2), L₀ i j = 1 := fun j => by
      have h := hL_row_sum j.castSucc; rw [Fin.sum_univ_castSucc] at h
      have hlast : L j.castSucc (Fin.last (m + 2)) = -1 := by
        rw [hL_apply, if_neg (Fin.castSucc_ne_last j), hadj_last j, if_pos rfl]
      have hsym_sum : ∑ i : Fin (m + 2), L₀ i j = ∑ i : Fin (m + 2), L j.castSucc i.castSucc :=
        Finset.sum_congr rfl fun i _ => hL_symm i.castSucc j.castSucc
      rw [hsym_sum]; linarith
    let e01 : Fin (m + 2) → ℤ := fun i => if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    let L₀c : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j => if j = w then e01 i else L₀ i j
    have hsum_e01 : ∑ i : Fin (m + 2), e01 i = 0 := by
      have h01 : (0 : Fin (m + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
      have hm1 : (1 : Fin (m + 2)) ∈ univ.erase (0 : Fin (m + 2)) :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hz : ∑ i ∈ (univ.erase (0 : Fin (m + 2))).erase 1, e01 i = 0 := Finset.sum_eq_zero fun i hi => by
        have hv1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hv0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        dsimp only [e01]; rw [if_neg hv0, if_neg hv1]
      rw [hz, add_zero]
      have h0v : (0 : Fin (m + 2)).1 = 0 := rfl
      have h1v : (1 : Fin (m + 2)).1 = 1 := rfl
      simp [e01, h0v, h1v]
    -- Show C.det = (m + 3) * L₀c.det via P = I + J with det P = m + 3.
    have hC_det_eq : C.det = (m + 3 : ℤ) * L₀c.det := by
      let PZ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j => (if i = j then 1 else 0) + 1
      have hPC : PZ * L₀c = C := by
        ext i j
        simp only [Matrix.mul_apply, PZ, Matrix.of_apply, add_mul, one_mul, Finset.sum_add_distrib]
        have hdiag : ∑ k : Fin (m + 2), (if i = k then (1 : ℤ) else 0) * L₀c k j = L₀c i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hz : ∑ k ∈ univ.erase i, (if i = k then (1 : ℤ) else 0) * L₀c k j = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [if_neg (Finset.mem_erase.mp hk).1.symm, zero_mul]
          simp [hz]
        rw [hdiag]
        by_cases hj : j = w
        · subst hj
          have hs0 : ∑ k : Fin (m + 2), L₀c k w = 0 := by
            calc ∑ k, L₀c k w = ∑ k, e01 k := Finset.sum_congr rfl fun k _ => by simp [L₀c]
              _ = 0 := hsum_e01
          rw [hs0, add_zero]; simp [L₀c, C, e01]
        · have hs1 : ∑ k : Fin (m + 2), L₀c k j = 1 := by
            calc ∑ k, L₀c k j = ∑ k, L₀ k j := Finset.sum_congr rfl fun k _ => by simp [L₀c, hj]
              _ = 1 := hL0_col_sum j
          rw [hs1]; simp only [L₀c, Matrix.of_apply, if_neg hj, hL0_eq_A_sub_1]
          have hCij : C i j = A i j := by simp [C, A, hj]
          rw [hCij]; ring
      have hPZ_det : PZ.det = (m + 3 : ℤ) := by
        have h1 := det_updateRow_sum_all_int PZ 0
        have hsum_row : (fun j : Fin (m + 2) => ∑ i : Fin (m + 2), PZ i j) =
            (m + 3 : ℤ) • (fun _ : Fin (m + 2) => (1 : ℤ)) := by
          ext j; simp only [PZ, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib]
          have : ∑ i : Fin (m + 2), (if i = j then (1 : ℤ) else 0) = 1 := by simp
          rw [this]; simp; ring
        rw [hsum_row, Matrix.det_updateRow_smul] at h1
        let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := PZ.updateRow 0 (fun _ => 1)
        have hstep : ∀ S : Finset (Fin (m + 2)), (0 : Fin (m + 2)) ∉ S →
            (Matrix.of fun i j : Fin (m + 2) =>
              if i = 0 then (1 : ℤ)
              else if i ∈ S then (if i = j then 1 else 0)
              else U i j).det = U.det := by
          intro S hnot
          induction S using Finset.induction_on with
          | empty =>
            congr 1; ext i j
            by_cases h0 : i = 0
            · subst h0; simp [U]
            · simp [h0]
          | @insert a T ha ih =>
            have ha0 : a ≠ 0 := fun h => hnot (h ▸ Finset.mem_insert_self a T)
            let cur : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j =>
              if i = 0 then 1 else if i ∈ T then (if i = j then 1 else 0) else U i j
            have heq_upd : (Matrix.of fun i j : Fin (m + 2) =>
                if i = 0 then (1 : ℤ)
                else if i ∈ insert a T then (if i = j then 1 else 0)
                else U i j) = cur.updateRow a (cur a + (-1 : ℤ) • cur 0) := by
              ext i j
              by_cases hia : i = a
              · subst hia
                simp only [Matrix.of_apply, if_neg ha0, Finset.mem_insert_self, ↓reduceIte,
                  Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cur, if_neg ha,
                  U, Matrix.updateRow_ne ha0, PZ]
                by_cases hij : i = j <;> simp [hij]
              · by_cases hi0 : i = 0
                · subst hi0; simp [cur, Matrix.updateRow_ne ha0.symm]
                · simp [cur, hia, hi0, Matrix.updateRow_ne hia]
            rw [heq_upd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
            have hz : (cur.updateRow a (cur 0)).det = 0 :=
              Matrix.det_zero_of_row_eq ha0 (by rw [Matrix.updateRow_self, Matrix.updateRow_ne ha0.symm])
            rw [hz, mul_zero, add_zero]
            exact ih (fun h => hnot (Finset.mem_insert_of_mem h))
        have hfin := hstep (univ.erase (0 : Fin (m + 2))) (Finset.notMem_erase _ _)
        have htri : (Matrix.of fun i j : Fin (m + 2) =>
            if i = 0 then (1 : ℤ)
            else if i ∈ univ.erase (0 : Fin (m + 2)) then (if i = j then 1 else 0)
            else U i j).det = 1 := by
          rw [Matrix.det_of_isUpperTriangular]
          · calc ∏ i : Fin (m + 2),
                (if i = 0 then (1 : ℤ)
                 else if i ∈ univ.erase (0 : Fin (m + 2)) then (if i = i then 1 else 0)
                 else U i i)
                = ∏ _i : Fin (m + 2), (1 : ℤ) := Finset.prod_congr rfl fun i _ => by
                  by_cases h0 : i = 0 <;> simp [h0]
              _ = 1 := by simp
          · intro i j hji
            have hji' : j < i := hji
            have hi0 : i ≠ 0 := fun h => by subst h; exact absurd hji' (Fin.not_lt_zero _)
            have hij : i ≠ j := ne_of_gt hji'
            simp [hi0, hij]
        rw [htri] at hfin
        rw [← h1, ← hfin, mul_one]
      rw [← hPC, Matrix.det_mul, hPZ_det]
    have hL0c_abs : |L₀c.det| = 1 := by
      rw [hC_det_eq, abs_mul, abs_of_pos (show (0 : ℤ) < m + 3 by omega)] at hC
      nlinarith
    -- Define Lt := add01 m * L₀ * (add01 m)ᵀ and identify |det(Lt_{1̂, ŵ})| = |L₀c.det| = 1.
    let i0 : Fin (m + 2) := 0
    let i1 : Fin (m + 2) := 1
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    have h1w : i1 ≠ w := fun h => by
      have := congrArg Fin.val h; rw [hw_eq] at this
      have h1v : i1.1 = 1 := rfl
      rw [h1v] at this; simp at this; omega
    let Lt : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := add01 m * L₀ * (add01 m).transpose
    have hL0_symm : ∀ i j : Fin (m + 2), L₀ i j = L₀ j i := fun i j => hL_symm i.castSucc j.castSucc
    have hLt_symm : ∀ i j : Fin (m + 2), Lt i j = Lt j i := fun i j => by
      dsimp only [Lt]; rw [add01_conj_apply, add01_conj_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, hL0_symm] <;> ring
    have hoff_abs : |(Lt.submatrix i1.succAbove w.succAbove).det| = 1 := by
      let Lr : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := add01 m * L₀
      let Lrc : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := add01 m * L₀c
      have hLrc_det : Lrc.det = L₀c.det := by rw [Matrix.det_mul, add01_det, one_mul]
      have hcol_w : ∀ i : Fin (m + 2), Lrc i w = if i = i1 then -1 else 0 := by
        intro i; dsimp only [Lrc]; rw [add01_mul_apply]
        by_cases hi : i = 0
        · subst hi
          have h0v : (0 : Fin (m + 2)).1 = 0 := rfl
          have h1v : (1 : Fin (m + 2)).1 = 1 := rfl
          simp only [↓reduceIte, L₀c, Matrix.of_apply, e01, h0v, h1v, i1, h01.symm]
          norm_num
        · by_cases hi1 : i = i1
          · subst hi1; have h1v : i1.1 = 1 := rfl; simp only [L₀c, Matrix.of_apply, e01, h1v, hi, ↓reduceIte]; norm_num
          · have hv0 : i.1 ≠ 0 := fun h => hi (Fin.ext (by change i.1 = 0; exact h))
            have hv1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext (by change i.1 = 1; exact h))
            simp [L₀c, e01, hi, hi1, hv0, hv1]
      have hLrc_exp : |Lrc.det| = |(Lrc.submatrix i1.succAbove w.succAbove).det| := by
        rw [Matrix.det_succ_column Lrc w, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
        have hz : ∑ i ∈ univ.erase i1, (-1 : ℤ) ^ ((i : ℕ) + (w : ℕ)) * Lrc i w *
            (Lrc.submatrix i.succAbove w.succAbove).det = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hcol_w i, if_neg (Finset.mem_erase.mp hi).1, mul_zero, zero_mul]
        rw [hz, add_zero, hcol_w i1, if_pos rfl]; simp [abs_mul]
      have hLrc_eq_Lr : Lrc.submatrix i1.succAbove w.succAbove = Lr.submatrix i1.succAbove w.succAbove := by
        ext i j; simp only [Matrix.submatrix_apply, Lrc, Lr, add01_mul_apply, L₀c, Matrix.of_apply,
          if_neg (Fin.succAbove_ne w j)]
      rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨m', rfl⟩
      have hw_sa : ∀ t : Fin (m' + 2), w.succAbove t = t.castSucc := fun t => by
        rw [hw_eq]; exact congrFun Fin.succAbove_last t
      have hLt_eq_LrEs : Lt.submatrix i1.succAbove w.succAbove =
          (Lr.submatrix i1.succAbove w.succAbove) * (add01 m').transpose := by
        ext i j; simp only [Matrix.submatrix_apply, Lt]
        rw [mul_add01T_apply, mul_add01T_apply]
        by_cases hj : j = 0
        · subst hj
          have hw0 : w.succAbove (0 : Fin (m' + 2)) = (0 : Fin (m' + 3)) := by rw [hw_sa]; rfl
          have hw1 : w.succAbove (1 : Fin (m' + 2)) = (1 : Fin (m' + 3)) := by rw [hw_sa]; rfl
          simp only [↓reduceIte, Matrix.submatrix_apply, hw0, hw1, Lr]
        · have hjc : w.succAbove j ≠ (0 : Fin (m' + 3)) := by
            rw [hw_sa]; intro h; apply hj; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          simp only [if_neg hjc, if_neg hj, Matrix.submatrix_apply, Lr]
      rw [hLt_eq_LrEs, Matrix.det_mul, Matrix.det_transpose, add01_det, mul_one, ← hLrc_eq_Lr,
          ← hLrc_exp, hLrc_det, hL0c_abs]
    -- Apply Desnanot–Jacobi to Lt with p = i1, q = w!
    have hdj := det_adjugate_two_cols Lt i1 w h1w
    have hsym_off : (Lt.submatrix w.succAbove i1.succAbove).det =
        (Lt.submatrix i1.succAbove w.succAbove).det := by
      rw [← Matrix.det_transpose]; congr 1; ext i j; exact hLt_symm _ _
    rw [hsym_off] at hdj
    -- Identify the 4 minors of Lt with the entries of hkMat m b!
    have hLt_det : Lt.det = dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩ := by
      have h1 : Lt.det = L₀.det := by
        simp only [Lt, Matrix.det_mul, Matrix.det_transpose, add01_det, one_mul, mul_one]
      rw [h1]
      have hinv := det_drop_zero_eq_drop_last L hL_symm hL_row_sum
      rw [← hinv]; rfl
    have hLt_w : (Lt.submatrix w.succAbove w.succAbove).det = dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩ := by
      rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨m', rfl⟩
      have hw_sa : ∀ t : Fin (m' + 2), w.succAbove t = t.castSucc := fun t => by
        rw [hw_eq]; exact congrFun Fin.succAbove_last t
      have hmat : Lt.submatrix w.succAbove w.succAbove =
          add01 m' * (L₀.submatrix w.succAbove w.succAbove) * (add01 m').transpose := by
        ext i j; simp only [Matrix.submatrix_apply, Lt]
        rw [add01_conj_apply, add01_conj_apply]
        have h0c : w.succAbove (0 : Fin (m' + 2)) = (0 : Fin (m' + 3)) := by rw [hw_sa]; rfl
        have h1c : w.succAbove (1 : Fin (m' + 2)) = (1 : Fin (m' + 3)) := by rw [hw_sa]; rfl
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj; simp only [↓reduceIte, Matrix.submatrix_apply, h0c, h1c]
        · subst hi; have hjc : w.succAbove j ≠ 0 := by rw [hw_sa]; intro h; apply hj; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          simp only [↓reduceIte, Matrix.submatrix_apply, h0c, h1c, hj, hjc]
        · subst hj; have hic : w.succAbove i ≠ 0 := by rw [hw_sa]; intro h; apply hi; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          simp only [↓reduceIte, Matrix.submatrix_apply, h0c, h1c, hi, hic]
        · have hic : w.succAbove i ≠ 0 := by rw [hw_sa]; intro h; apply hi; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          have hjc : w.succAbove j ≠ 0 := by rw [hw_sa]; intro h; apply hj; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          simp only [hi, hj, hic, hjc, ↓reduceIte, Matrix.submatrix_apply]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, add01_det, one_mul, mul_one]
      congr 1; ext i j; simp only [Matrix.submatrix_apply, L₀, hw_sa]; rfl
    let Lc : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := .of fun i j =>
      ∑ r ∈ (if i.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨i.1 + 1, by omega⟩}),
      ∑ t ∈ (if j.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨j.1 + 1, by omega⟩}),
        L r t
    have hLc_symm : ∀ i j, Lc i j = Lc j i := fun i j => by
      dsimp only [Lc, Matrix.of_apply]
      calc ∑ r ∈ _, ∑ t ∈ _, L r t
          = ∑ t ∈ _, ∑ r ∈ _, L r t := Finset.sum_comm
        _ = ∑ t ∈ _, ∑ r ∈ _, L t r :=
            Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => hL_symm r t
    have hLc_row : ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), Lc i j = 0 := fun i => by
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
      dsimp only [Lc, Matrix.of_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hpart (fun t => L r t)]; exact hL_row_sum r
    have hLt_entry_eq_L : ∀ x y : Fin (m + 2),
        x ≠ i1 → y ≠ i1 →
        Lt x y = ∑ r ∈ (if x.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨x.1, by omega⟩}),
                 ∑ t ∈ (if y.1 = 0 then ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))) else {⟨y.1, by omega⟩}),
                   L r t := by
      intro x y _ _
      dsimp only [Lt]; rw [add01_conj_apply]
      have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3))).card = 2 := by
        rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst hx; subst hy
        simp only [↓reduceIte, Fin.val_zero]
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
        rfl
      · subst hx
        have hyv : y.1 ≠ 0 := fun h => hy (Fin.ext (by change y.1 = 0; exact h))
        simp only [↓reduceIte, hy, hyv, Fin.val_zero, Finset.sum_singleton]
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
        rfl
      · subst hy
        have hxv : x.1 ≠ 0 := fun h => hx (Fin.ext (by change x.1 = 0; exact h))
        simp only [↓reduceIte, hx, hxv, Fin.val_zero, Finset.sum_singleton]
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
        rfl
      · have hxv : x.1 ≠ 0 := fun h => hx (Fin.ext (by change x.1 = 0; exact h))
        have hyv : y.1 ≠ 0 := fun h => hy (Fin.ext (by change y.1 = 0; exact h))
        simp only [hx, hy, hxv, hyv, ↓reduceIte, Finset.sum_singleton]
        rfl
    have hLt_i1 : (Lt.submatrix i1.succAbove i1.succAbove).det = dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩ := by
      have hsa_eq : ∀ t : Fin (m + 1), i1.succAbove t = if t.1 = 0 then i0 else ⟨t.1 + 1, by omega⟩ := fun t => by
        apply Fin.ext
        by_cases h0 : t.1 = 0
        · have hlt : t.castSucc < i1 := by change t.1 < 1; omega
          simp [Fin.succAbove, hlt, h0, i0]
        · have hge : ¬ (t.castSucc < i1) := by change ¬ (t.1 < 1); omega
          simp [Fin.succAbove, hge, h0]
      have hmat : Lt.submatrix i1.succAbove i1.succAbove =
          Lc.submatrix (fun i : Fin (m + 1) => i.castSucc) (fun j : Fin (m + 1) => j.castSucc) := by
        ext i j; simp only [Matrix.submatrix_apply]
        rw [hLt_entry_eq_L _ _ (Fin.succAbove_ne i1 i) (Fin.succAbove_ne i1 j), hsa_eq i, hsa_eq j]
        dsimp only [Lc, Matrix.of_apply]
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj, i0]
      rw [hmat, ← det_drop_zero_eq_drop_last Lc hLc_symm hLc_row]
      congr 1; ext i j; simp [Matrix.submatrix_apply, Lc]
    have hLt_i1w : (Lt.submatrix
        (((univ.erase i1).erase w).orderEmbOfFin (card_erase_two_fin i1 w h1w))
        (((univ.erase i1).erase w).orderEmbOfFin (card_erase_two_fin i1 w h1w))).det =
      (Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det := by
      let g : Fin m → Fin (m + 2) := fun t => if t.1 = 0 then i0 else ⟨t.1 + 1, by omega⟩
      have hg_mem : ∀ t : Fin m, g t ∈ (univ.erase i1).erase w := fun t => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, g, hw_eq]
        by_cases h0 : t.1 = 0
        · simp [h0, i0, i1, Fin.ext_iff]
        · rw [if_neg h0]; exact ⟨fun h => by have hv : t.1 + 1 = m + 1 := congrArg Fin.val h; omega,
            fun h => by have hv : t.1 + 1 = 1 := congrArg Fin.val h; omega⟩
      have hg_mono : StrictMono g := fun x y hxy => by
        have hlt : x.1 < y.1 := hxy
        change (g x).1 < (g y).1
        by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
        · omega
        · simp only [g, hx, hy, ↓reduceIte]; change 0 < y.1 + 1; omega
        · omega
        · simp only [g, hx, hy, ↓reduceIte]; omega
      have hemb_eq : ∀ t : Fin m, (((univ.erase i1).erase w).orderEmbOfFin (card_erase_two_fin i1 w h1w)) t = g t := by
        have h := Finset.orderEmbOfFin_unique (card_erase_two_fin i1 w h1w) hg_mem hg_mono
        intro t; exact congrFun h.symm t
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, hemb_eq, Matrix.of_apply]
      rw [hLt_entry_eq_L _ _ (Finset.mem_erase.mp (Finset.mem_erase.mp (hg_mem i)).2).1
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hg_mem j)).2).1]
      dsimp only [g, s]
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj, i0]
    change (Matrix.of ![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
        ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]).det = 1
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsq : (Lt.submatrix i1.succAbove w.succAbove).det * (Lt.submatrix i1.succAbove w.succAbove).det = 1 := by
      have h1 := abs_mul_abs_self (Lt.submatrix i1.succAbove w.succAbove).det
      rw [hoff_abs] at h1
      linarith
    rw [hLt_i1, hLt_w, hLt_det, hLt_i1w] at hdj
    linarith


open Classical in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H1_R1.H1 := by
  intro m _ hm b
  have hC : |(hkC m b (m + 3 : ℤ)).det| = (m + 3 : ℤ) := by
    have h := hkC_det_abs_eq m b (m + 3 : ℤ)
    rwa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m + 3)] at h
  exact det_hm_eq_one_of_C m b hC
