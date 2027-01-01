import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H2_R1
import Mathlib

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2.H3.R4.H2.R1.H1
-- Exact 2D primitive Ramanujan sum with GL₂(ℤ/qℤ) invariance:
--   ∑_{u ∈ (ℤ/qℤ)²_prim} e((a (M u)₀ + b (M u)₁) / q) = μ(q)
-- for gcd(a, b, q) = 1 and M ∈ M₂(ℤ) with det(M) coprime to all primes p ≤ q.

section R4H2R1H1Helpers

open Finset

private lemma exp_two_pi_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I n

private noncomputable def ψ (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (q : ℂ)))

private lemma exp_int_div_eq_ψ (q : ℕ) [NeZero q] (z : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (q : ℂ))) = ψ q (z : ZMod q) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcast : ((z - ((z : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
  have hz : (z : ℂ) = (((z : ZMod q).val : ℕ) : ℂ) + (q : ℂ) * (t : ℂ) := by
    have : z = ((z : ZMod q).val : ℤ) + (q : ℤ) * t := by omega
    exact_mod_cast this
  dsimp only [ψ]
  have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ((z : ℂ) / (q : ℂ)) =
      2 * ↑Real.pi * Complex.I * ((((z : ZMod q).val : ℕ) : ℂ) / (q : ℂ)) +
      2 * ↑Real.pi * Complex.I * (t : ℂ) := by
    rw [hz]; field_simp [hq_ne]
  rw [harg, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma ψ_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    ψ q (x + y) = ψ q x * ψ q y := by
  have h1 : x + y = (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod q) := by
    push_cast; simp
  rw [h1, ← exp_int_div_eq_ψ]
  dsimp only [ψ]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma isUnit_intCast_of_no_prime_dvd (q : ℕ) [NeZero q] (d : ℤ)
    (h : ∀ p ≤ q, p.Prime → ¬((p : ℤ) ∣ d)) : IsUnit (d : ZMod q) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hcop : Nat.Coprime d.natAbs q := by
    by_contra hnc
    set g := Nat.gcd d.natAbs q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq_pos
    have hg_ne1 : g ≠ 1 := hnc
    set p := g.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
    have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
    have hp_dvd_q : p ∣ q := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
    have hp_le_q : p ≤ q := Nat.le_of_dvd hq_pos hp_dvd_q
    have hp_dvd_abs : p ∣ d.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
    have hp_dvd_d : (p : ℤ) ∣ d := Int.ofNat_dvd_left.mpr hp_dvd_abs
    exact h p hp_le_q hp_prime hp_dvd_d
  have hu : IsUnit ((d.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq d with hd | hd
  · have hcast : (d : ZMod q) = ((d.natAbs : ℕ) : ZMod q) := by
      conv_lhs => rw [hd]
      simp
    rw [hcast]; exact hu
  · have hcast : (d : ZMod q) = -((d.natAbs : ℕ) : ZMod q) := by
      conv_lhs => rw [hd]
      simp
    rw [hcast]; exact hu.neg

private lemma zmod_mulVec_dvd {q : ℕ} [NeZero q] (A : Matrix (Fin 2) (Fin 2) (ZMod q))
    (u : ZMod q × ZMod q) (d : ℕ) (hdq : d ∣ q) (h1 : d ∣ u.1.val) (h2 : d ∣ u.2.val) :
    d ∣ (A 0 0 * u.1 + A 0 1 * u.2).val ∧ d ∣ (A 1 0 * u.1 + A 1 1 * u.2).val := by
  have hrow : ∀ i : Fin 2, d ∣ (A i 0 * u.1 + A i 1 * u.2).val := by
    intro i
    set z : ℤ := (A i 0).val * u.1.val + (A i 1).val * u.2.val
    have hcast : (z : ZMod q) = A i 0 * u.1 + A i 1 * u.2 := by
      dsimp only [z]; push_cast; simp
    have hsub : ((z - ((A i 0 * u.1 + A i 1 * u.2).val : ℤ) : ℤ) : ZMod q) = 0 := by
      push_cast; rw [hcast, ZMod.natCast_zmod_val, sub_self]
    have hq_dvd : (q : ℤ) ∣ z - ((A i 0 * u.1 + A i 1 * u.2).val : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub
    have hd_dvd_q : (d : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hdq
    have hd_dvd_sub : (d : ℤ) ∣ z - ((A i 0 * u.1 + A i 1 * u.2).val : ℤ) :=
      dvd_trans hd_dvd_q hq_dvd
    have hd_dvd_z : (d : ℤ) ∣ z := by
      dsimp only [z]
      exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr h1) _)
        (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr h2) _)
    have hd_dvd_val : (d : ℤ) ∣ ((A i 0 * u.1 + A i 1 * u.2).val : ℤ) := by
      have : ((A i 0 * u.1 + A i 1 * u.2).val : ℤ) = z - (z - ((A i 0 * u.1 + A i 1 * u.2).val : ℤ)) := by ring
      rw [this]; exact dvd_sub hd_dvd_z hd_dvd_sub
    exact Int.ofNat_dvd.mp hd_dvd_val
  exact ⟨hrow 0, hrow 1⟩

private lemma gcd_gcd_eq_one_iff {a b q : ℕ} :
    Nat.gcd (Nat.gcd a b) q = 1 ↔ ∀ d : ℕ, d ∣ q → d ∣ a → d ∣ b → d = 1 := by
  constructor
  · intro h d hdq hda hdb
    have hd1 : d ∣ Nat.gcd (Nat.gcd a b) q := Nat.dvd_gcd (Nat.dvd_gcd hda hdb) hdq
    rw [h] at hd1
    exact Nat.dvd_one.mp hd1
  · intro h
    exact h (Nat.gcd (Nat.gcd a b) q) (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private lemma sum_moebius_divisors_eq_ite (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have hne : n ≠ 0 := hn.ne'
  have hZ : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    have hmul := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hmul
    simpa [ArithmeticFunction.one_apply, hne] using hmul
  rw [← Int.cast_sum, hZ]
  split_ifs <;> simp

private lemma sum_ψ_mul_div (q d : ℕ) [NeZero q] (hdq : d ∣ q) (c : ℤ) :
    ∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => d ∣ x.val), ψ q ((c : ZMod q) * x) =
      if ((q / d : ℕ) : ℤ) ∣ c then ((q / d : ℕ) : ℂ) else 0 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq_pos
  set m := q / d
  have hdm : d * m = q := Nat.mul_div_cancel' hdq
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq_pos hdq) hd_pos
  -- Reindex filter by k ∈ range m via k ↦ ((d * k : ℕ) : ZMod q)
  have hbij : ∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => d ∣ x.val), ψ q ((c : ZMod q) * x) =
      ∑ k ∈ range m, ψ q ((c : ZMod q) * ((d * k : ℕ) : ZMod q)) := by
    symm
    refine Finset.sum_nbij (fun k => ((d * k : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hdk_lt : d * k < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left hk_lt hd_pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hdk_lt]
      exact dvd_mul_right d k
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : d * k₁ < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₁) hd_pos
      have h2 : d * k₂ < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₂) hd_pos
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      exact Nat.eq_of_mul_eq_mul_left hd_pos hval
    · intro x hx
      have hdx : d ∣ x.val := (Finset.mem_filter.mp hx).2
      refine ⟨x.val / d, Finset.mem_range.mpr ?_, ?_⟩
      · have hxlt : x.val < d * m := by rw [hdm]; exact ZMod.val_lt x
        exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by simpa [mul_comm] using hxlt)
      · dsimp only; rw [Nat.mul_div_cancel' hdx, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  rw [hbij]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) / (m : ℂ)))
  have hterm : ∀ k ∈ range m, ψ q ((c : ZMod q) * ((d * k : ℕ) : ZMod q)) = ζ ^ k := by
    intro k _
    have hcast : (c : ZMod q) * ((d * k : ℕ) : ZMod q) = ((c * ((d * k : ℕ) : ℤ) : ℤ) : ZMod q) := by
      push_cast; ring
    rw [hcast, ← exp_int_div_eq_ψ]
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hqC : (q : ℂ) = (d : ℂ) * (m : ℂ) := by exact_mod_cast hdm.symm
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [hqC]; push_cast; field_simp [hdC, hmC]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hdiv
  · obtain ⟨t, ht⟩ := hdiv
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hcC : (c : ℂ) = (m : ℂ) * (t : ℂ) := by exact_mod_cast ht
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [hcC, mul_div_cancel_left₀ _ hmC]
      exact exp_two_pi_I_int t
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hrat : (c : ℂ) / (m : ℂ) = (n : ℂ) := by
        have h' : (2 : ℂ) * ↑Real.pi * Complex.I * ((c : ℂ) / (m : ℂ)) =
            (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) := by
          rw [hn]; ring
        exact mul_left_cancel₀ h2piI h'
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hcm : (c : ℂ) = (m : ℂ) * (n : ℂ) := by
        rw [← hrat]; field_simp [hmC]
      have hcmZ : c = (m : ℤ) * n := by exact_mod_cast hcm
      exact hdiv ⟨n, hcmZ⟩
    rw [geom_sum_eq hζ_ne]
    have hζm : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have harg : (m : ℂ) * (2 * ↑Real.pi * Complex.I * ((c : ℂ) / (m : ℂ))) =
          2 * ↑Real.pi * Complex.I * (c : ℂ) := by field_simp [hmC]
      rw [harg]; exact exp_two_pi_I_int c
    rw [hζm, sub_self, zero_div]

end R4H2R1H1Helpers

open Finset in
open Classical in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H2_R1.H1 := by
  intro q _ a b M hgcd_ab hMdet
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set prim : Finset (ZMod q × ZMod q) :=
    (univ : Finset (ZMod q × ZMod q)).filter fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1
  -- Step 1: Invert M mod q and change variables u ↦ M u on prim
  set Mq : Matrix (Fin 2) (Fin 2) (ZMod q) := M.map Int.cast
  have hdet_eq : Mq.det = (M.det : ZMod q) := by
    simp only [Mq, Matrix.det_fin_two, Matrix.map_apply]
    push_cast; ring
  have hdet_unit : IsUnit Mq.det := by
    rw [hdet_eq]; exact isUnit_intCast_of_no_prime_dvd q M.det hMdet
  set ud : (ZMod q)ˣ := hdet_unit.unit
  have hud_val : (ud : ZMod q) = Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0 := by
    have : (ud : ZMod q) = Mq.det := hdet_unit.unit_spec
    simpa [Matrix.det_fin_two] using this
  set inv_det : ZMod q := ((ud⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hinv_mul : inv_det * (Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0) = 1 := by
    rw [← hud_val]; exact ud.inv_mul
  set Mq_inv : Matrix (Fin 2) (Fin 2) (ZMod q) :=
    Matrix.of ![![inv_det * Mq 1 1, -(inv_det * Mq 0 1)], ![-(inv_det * Mq 1 0), inv_det * Mq 0 0]]
  let f : ZMod q × ZMod q → ZMod q × ZMod q :=
    fun u => (Mq 0 0 * u.1 + Mq 0 1 * u.2, Mq 1 0 * u.1 + Mq 1 1 * u.2)
  let g : ZMod q × ZMod q → ZMod q × ZMod q :=
    fun v => (Mq_inv 0 0 * v.1 + Mq_inv 0 1 * v.2, Mq_inv 1 0 * v.1 + Mq_inv 1 1 * v.2)
  have hgf : ∀ u, g (f u) = u := by
    intro ⟨u0, u1⟩
    ext
    · dsimp only [f, g, Mq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : inv_det * Mq 1 1 * (Mq 0 0 * u0 + Mq 0 1 * u1) +
          -(inv_det * Mq 0 1) * (Mq 1 0 * u0 + Mq 1 1 * u1) =
          (inv_det * (Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0)) * u0 := by ring
      rw [h1, hinv_mul, one_mul]
    · dsimp only [f, g, Mq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : -(inv_det * Mq 1 0) * (Mq 0 0 * u0 + Mq 0 1 * u1) +
          inv_det * Mq 0 0 * (Mq 1 0 * u0 + Mq 1 1 * u1) =
          (inv_det * (Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0)) * u1 := by ring
      rw [h2, hinv_mul, one_mul]
  have hfg : ∀ v, f (g v) = v := by
    intro ⟨v0, v1⟩
    ext
    · dsimp only [f, g, Mq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : Mq 0 0 * (inv_det * Mq 1 1 * v0 + -(inv_det * Mq 0 1) * v1) +
          Mq 0 1 * (-(inv_det * Mq 1 0) * v0 + inv_det * Mq 0 0 * v1) =
          (inv_det * (Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0)) * v0 := by ring
      rw [h1, hinv_mul, one_mul]
    · dsimp only [f, g, Mq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : Mq 1 0 * (inv_det * Mq 1 1 * v0 + -(inv_det * Mq 0 1) * v1) +
          Mq 1 1 * (-(inv_det * Mq 1 0) * v0 + inv_det * Mq 0 0 * v1) =
          (inv_det * (Mq 0 0 * Mq 1 1 - Mq 0 1 * Mq 1 0)) * v1 := by ring
      rw [h2, hinv_mul, one_mul]
  have hf_prim : ∀ u ∈ prim, f u ∈ prim := by
    intro u hu
    have hprim_u : Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1 := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, gcd_gcd_eq_one_iff.mpr fun d hdq h1 h2 => ?_⟩
    have hback := zmod_mulVec_dvd Mq_inv (f u) d hdq h1 h2
    have hgf1 : Mq_inv 0 0 * (f u).1 + Mq_inv 0 1 * (f u).2 = u.1 := congrArg Prod.fst (hgf u)
    have hgf2 : Mq_inv 1 0 * (f u).1 + Mq_inv 1 1 * (f u).2 = u.2 := congrArg Prod.snd (hgf u)
    have h1' : d ∣ u.1.val := by rw [← hgf1]; exact hback.1
    have h2' : d ∣ u.2.val := by rw [← hgf2]; exact hback.2
    exact gcd_gcd_eq_one_iff.mp hprim_u d hdq h1' h2'
  have hg_prim : ∀ v ∈ prim, g v ∈ prim := by
    intro v hv
    have hprim_v : Nat.gcd (Nat.gcd v.1.val v.2.val) q = 1 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, gcd_gcd_eq_one_iff.mpr fun d hdq h1 h2 => ?_⟩
    have hfwd := zmod_mulVec_dvd Mq (g v) d hdq h1 h2
    have hfg1 : Mq 0 0 * (g v).1 + Mq 0 1 * (g v).2 = v.1 := congrArg Prod.fst (hfg v)
    have hfg2 : Mq 1 0 * (g v).1 + Mq 1 1 * (g v).2 = v.2 := congrArg Prod.snd (hfg v)
    have h1' : d ∣ v.1.val := by rw [← hfg1]; exact hfwd.1
    have h2' : d ∣ v.2.val := by rw [← hfg2]; exact hfwd.2
    exact gcd_gcd_eq_one_iff.mp hprim_v d hdq h1' h2'
  have hterm_eq : ∀ u : ZMod q × ZMod q,
      Complex.exp (2 * Real.pi * Complex.I *
        (((a * (M.mulVec ![↑u.1.val, ↑u.2.val] 0) + b * (M.mulVec ![↑u.1.val, ↑u.2.val] 1) : ℤ) : ℂ) / (q : ℂ))) =
      ψ q ((a : ZMod q) * (f u).1 + (b : ZMod q) * (f u).2) := by
    intro u
    rw [exp_int_div_eq_ψ]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      f, Mq, Matrix.map_apply]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have hstep1 : ∑ u ∈ prim,
      Complex.exp (2 * Real.pi * Complex.I *
        (((a * (M.mulVec ![↑u.1.val, ↑u.2.val] 0) + b * (M.mulVec ![↑u.1.val, ↑u.2.val] 1) : ℤ) : ℂ) / (q : ℂ))) =
      ∑ v ∈ prim, ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) := by
    refine Finset.sum_nbij f hf_prim ?_ ?_ ?_
    · intro u₁ _ u₂ _ h; have := congrArg g h; rwa [hgf, hgf] at this
    · intro v hv; exact ⟨g v, hg_prim v hv, hfg v⟩
    · intro u _; exact hterm_eq u
  rw [hstep1]
  -- Step 2: Möbius inversion on prim
  have hmob_inv : ∑ v ∈ prim, ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) =
      ∑ v : ZMod q × ZMod q,
        (∑ d ∈ (Nat.gcd (Nat.gcd v.1.val v.2.val) q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
          ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hgcd_pos : 0 < Nat.gcd (Nat.gcd v.1.val v.2.val) q := Nat.gcd_pos_of_pos_right _ hq_pos
    rw [sum_moebius_divisors_eq_ite _ hgcd_pos]
    split_ifs <;> simp
  rw [hmob_inv]
  have hdiv_filt : ∀ v : ZMod q × ZMod q,
      (Nat.gcd (Nat.gcd v.1.val v.2.val) q).divisors =
      q.divisors.filter (fun d => d ∣ v.1.val ∧ d ∣ v.2.val) := by
    intro v
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, hq_pos.ne',
      (Nat.gcd_pos_of_pos_right _ hq_pos).ne', ne_eq, not_false_eq_true, and_true]
    tauto
  simp_rw [hdiv_filt, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  -- Step 3: Evaluate inner sum for each d ∣ q
  have hinner : ∀ d ∈ q.divisors,
      ∑ v : ZMod q × ZMod q,
        (if d ∣ v.1.val ∧ d ∣ v.2.val then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) =
      if d = q then ((ArithmeticFunction.moebius q : ℤ) : ℂ) else 0 := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hpull : ∑ v : ZMod q × ZMod q,
        (if d ∣ v.1.val ∧ d ∣ v.2.val then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ v ∈ (univ : Finset (ZMod q × ZMod q)).filter (fun v => d ∣ v.1.val ∧ d ∣ v.2.val),
            ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hpull]
    set Ad : Finset (ZMod q) := (univ : Finset (ZMod q)).filter (fun x => d ∣ x.val)
    have hprod : (univ : Finset (ZMod q × ZMod q)).filter (fun v => d ∣ v.1.val ∧ d ∣ v.2.val) = Ad ×ˢ Ad := by
      ext ⟨x, y⟩; simp [Ad]
    rw [hprod]
    have hfact : ∑ v ∈ Ad ×ˢ Ad, ψ q ((a : ZMod q) * v.1 + (b : ZMod q) * v.2) =
        (∑ x ∈ Ad, ψ q ((a : ZMod q) * x)) * (∑ y ∈ Ad, ψ q ((b : ZMod q) * y)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ψ_add q _ _
    rw [hfact, sum_ψ_mul_div q d hdq a, sum_ψ_mul_div q d hdq b]
    by_cases hd_eq : d = q
    · subst hd_eq
      rw [if_pos rfl, Nat.div_self hq_pos]
      simp
    · rw [if_neg hd_eq]
      set m := q / d
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        have hdm : d * m = q := Nat.mul_div_cancel' hdq
        rw [hm1, mul_one] at hdm
        exact hd_eq hdm
      have hm_dvd_q : m ∣ q := Nat.div_dvd_of_dvd hdq
      have hnot_both : ¬(((m : ℤ) ∣ a) ∧ ((m : ℤ) ∣ b)) := by
        rintro ⟨hma, hmb⟩
        have hm_ab : (m : ℤ) ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd hma hmb
        have hm_all : (m : ℤ) ∣ (Int.gcd (Int.gcd a b) q : ℤ) :=
          Int.dvd_coe_gcd hm_ab (Int.ofNat_dvd.mpr hm_dvd_q)
        rw [hgcd_ab] at hm_all
        have hm1 : m ∣ 1 := Int.ofNat_dvd.mp hm_all
        exact hm_ne1 (Nat.dvd_one.mp hm1)
      by_cases hma : ((m : ℤ) ∣ a)
      · have hmb : ¬((m : ℤ) ∣ b) := fun h => hnot_both ⟨hma, h⟩
        rw [if_neg hmb, mul_zero, mul_zero]
      · rw [if_neg hma, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite_eq' q.divisors q]
  rw [if_pos (Nat.mem_divisors.mpr ⟨dvd_refl q, hq_pos.ne'⟩)]
