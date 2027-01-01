import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4
import Mathlib

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2.H3.R4.H2.R1
-- Cleans and reduces R4.H2 (major-arc SL₂(ℤ/qℤ) × ℝ² decoupling) into two decoupled leaves:
--   H1 (elementary, number theory): Exact 2D primitive Ramanujan sum + GL₂(ℤ/qℤ) invariance:
--      ∑_{u ∈ (ℤ/qℤ)²_prim} e((a (M u)₀ + b (M u)₁) / q) = μ(q) for gcd(a,b,q) = 1, p ≤ q ⟹ p ∤ det M.
--   H2 (single-matrix centered decoupling): Eliminates Fin n, Möbius μ(q), q = 1, and huge-k (P ≤ 2^k),
--      leaving pure centered mod-q × Archimedean decoupling for a single matrix M, 2 ≤ q ≤ Q, 2^k < P.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H2_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

open Classical in
/-- Exact 2D primitive Ramanujan sum with `GL₂(ℤ/qℤ)` invariance: for `gcd(a, b, q) = 1` and
`M ∈ M₂(ℤ)` with `det M` coprime to all primes `p ≤ q`, summing `e((a (M u)₀ + b (M u)₁) / q)`
over primitive `u ∈ (ℤ/qℤ)²_prim` equals `μ(q)`. -/
def H1 : Prop :=
∀ (q : ℕ) [NeZero q] (a b : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
Int.gcd (Int.gcd a b) q = 1 → (∀ p ≤ q, p.Prime → ¬((p : ℤ) ∣ M.det)) →
∑ u ∈ (univ : Finset (ZMod q × ZMod q)).filter (fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1),
  Complex.exp (2 * Real.pi * Complex.I *
    (((a * (M.mulVec ![↑u.1.val, ↑u.2.val] 0) + b * (M.mulVec ![↑u.1.val, ↑u.2.val] 1) : ℤ) : ℂ) / (q : ℂ))) =
((ArithmeticFunction.moebius q : ℤ) : ℂ)

open Classical in
/-- Single-matrix centered mod-`q` × Archimedean decoupling on `W₀` for `2 ≤ q ≤ Q` and `2^k < P`,
with `Fin n`, `μ(q)`, `q = 1`, and `P ≤ 2^k` already eliminated. -/
def H2 : Prop :=
∀ (m : ℕ) (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ) (c : ℝ), 4 ≤ m → 0 < c → c < 1 →
(∀ b, (g b).det=1 ∧ ∀ i j, 0 < g b i j ∧ g b i j ≤ ((m+3 : ℕ) : ℤ)^(m+3)) →
(m+1 : ℝ)*Real.log (m+1)/2 ≤ (1/(2 : ℝ)^m)*∑ b, Real.log (g b 0 0 : ℝ) →
(∀ (q : ℕ) [NeZero q] (k : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ),
let G := (univ : Finset (Matrix (Fin 2) _ (ZMod q))).filter (·.det=1); (∀ x ∈ G, |f x| ≤ 1) →
|(1/(2 : ℝ)^(m*k))*∑ w : Fin k → Fin m → Bool, f (((List.ofFn w).map g).prod.map Int.cast)-(1/(G.card : ℝ))*∑ x ∈ G, f x| ≤ (1-c)^k*(q : ℝ)^2) →
∃ (C c' η₁ : ℝ), 0 < C ∧ 0 < c' ∧ c' < 1 ∧ 0 < η₁ ∧ η₁ < 1/16 ∧
∀ (X Q K k R : ℕ) (η : ℝ) (M : Matrix (Fin 2) _ ℤ) (v₀ : Fin 2 → ℤ),
16 ≤ X → 0 < η → η ≤ η₁ → Q=⌊(X : ℝ)^η⌋₊ → K=2^(20000*(Nat.log 2 (Nat.log 2 X+2)+10)^2) → K ≤ Q → 4*K*Q^2 < 4*X → (X : ℝ)^(1/20 : ℝ) ≤ R →
2^k < 4*X → Int.gcd (v₀ 0) (v₀ 1)=1 → (∀ i, 0 < v₀ i ∧ (v₀ i : ℝ) ≤ (X : ℝ)^(1/100 : ℝ)) → (∀ a b, 0 ≤ M a b ∧ (M a b : ℝ) ≤ (X : ℝ)^(91/100 : ℝ)) →
(∀ p ≤ Q, p.Prime → ¬((p : ℤ) ∣ M.det)) →
let v w := ((List.ofFn w).map g).prod.mulVec v₀
let W₀ := (univ : Finset (Fin k → Fin m → Bool)).filter fun w => (R : ℤ) ≤ v w 0 ∧ (R : ℤ) ≤ v w 1
2^(m*k) ≤ 2*W₀.card → let P := 4*X
∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ Q → ∀ (a b : ℤ), Int.gcd (Int.gcd a b) q=1 → ∀ β : ℝ×ℝ, |β.1| ≤ (K : ℝ)/P → |β.2| ≤ (K : ℝ)/P →
let prim := (univ : Finset (ZMod q×ZMod q)).filter fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q=1
let χ (x y : ℤ) : ℂ := Complex.exp (2*Real.pi*Complex.I*(((a*x+b*y : ℤ) : ℂ)/(q : ℂ)))
let avgχ : ℂ := (∑ u ∈ prim, χ (M.mulVec ![↑u.1.val, ↑u.2.val] 0) (M.mulVec ![↑u.1.val, ↑u.2.val] 1))/(prim.card : ℂ)
‖(1/(W₀.card : ℂ))*∑ w ∈ W₀, if M.mulVec (v w) 0 < P ∧ M.mulVec (v w) 1 < P then
  Complex.exp (2*Real.pi*Complex.I*(β.1*(M.mulVec (v w) 0 : ℝ)+β.2*(M.mulVec (v w) 1 : ℝ)))*(χ (M.mulVec (v w) 0) (M.mulVec (v w) 1)-avgχ) else 0‖ ≤ C*(1-c')^k*q^2

section Helpers

private lemma walk_vec_ge_two_pow {m : ℕ} (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ)
    (hg : ∀ b i j, 0 < g b i j) (v₀ : Fin 2 → ℤ) (hv₀ : ∀ i, 0 < v₀ i) :
    ∀ {k : ℕ} (w : Fin k → Fin m → Bool) (i : Fin 2),
      (2 : ℤ) ^ k ≤ ((List.ofFn w).map g).prod.mulVec v₀ i
  | 0, w, i => by
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil, Matrix.one_mulVec, pow_zero]
    exact hv₀ i
  | k + 1, w, i => by
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, pow_succ]
    set u := ((List.ofFn (fun j : Fin k => w j.succ)).map g).prod.mulVec v₀
    have h0 : (2 : ℤ) ^ k ≤ u 0 := walk_vec_ge_two_pow g hg v₀ hv₀ (fun j => w j.succ) 0
    have h1 : (2 : ℤ) ^ k ≤ u 1 := walk_vec_ge_two_pow g hg v₀ hv₀ (fun j => w j.succ) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have ha : 1 ≤ g (w 0) i 0 := hg (w 0) i 0
    have hb : 1 ≤ g (w 0) i 1 := hg (w 0) i 1
    have h2k : (0 : ℤ) ≤ 2 ^ k := by positivity
    have hm0 : (2 : ℤ) ^ k ≤ g (w 0) i 0 * u 0 := by
      calc (2 : ℤ) ^ k = 1 * (2 : ℤ) ^ k := (one_mul _).symm
        _ ≤ g (w 0) i 0 * u 0 := mul_le_mul ha h0 h2k (by linarith)
    have hm1 : (2 : ℤ) ^ k ≤ g (w 0) i 1 * u 1 := by
      calc (2 : ℤ) ^ k = 1 * (2 : ℤ) ^ k := (one_mul _).symm
        _ ≤ g (w 0) i 1 * u 1 := mul_le_mul hb h1 h2k (by linarith)
    linarith

private lemma exp_two_pi_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I n

private lemma prim_card_pos (q : ℕ) [NeZero q] :
    0 < ((univ : Finset (ZMod q × ZMod q)).filter fun u =>
      Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1).card := by
  refine Finset.card_pos.mpr ⟨((1 : ZMod q), (0 : ZMod q)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  by_cases hq : q = 1
  · subst hq; simp
  · have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
    have h1 : (1 : ZMod q).val = 1 := by
      haveI : Fact (1 < q) := ⟨by omega⟩
      exact ZMod.val_one q
    simp [h1]

end Helpers

open Classical in
theorem main : H1 → H2 →
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4.H2 := by
  intro hH1 hH2 m g c hm hc0 hc1 hg hlog heq
  obtain ⟨C, c', η₁, hC, hc'0, hc'1, hη₁0, hη₁1, hmain⟩ := hH2 m g c hm hc0 hc1 hg hlog heq
  refine ⟨C, c', η₁, hC, hc'0, hc'1, hη₁0, hη₁1, ?_⟩
  intro X Q K k n R η M v₀ hX hη0 hη1 hQ hK hKQ hKQX hR hn hgcd_v0 hv0 hM hMdet W₀ hW₀ P μ eR
  intro q _ hqQ a b hgcd_ab r hr1 hr2 pr
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos_n : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_n
  have hW₀_pos_n : 0 < W₀.card := by
    have h2 : 0 < 2 ^ (m * k) := Nat.two_pow_pos (m * k)
    omega
  have hW₀_pos : (0 : ℝ) < (W₀.card : ℝ) := Nat.cast_pos.mpr hW₀_pos_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRHS_nn : 0 ≤ C * (1 - c') ^ k * (q : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg (by linarith) k)) (sq_nonneg _)
  -- Case 1: q = 1 (exact cancellation)
  by_cases hq1 : q = 1
  · subst hq1
    have hpr1 : pr = 1 := by
      have : (univ : Finset (ZMod 1 × ZMod 1)).filter (fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) 1 = 1) = univ := by
        ext u; simp
      dsimp only [pr]; rw [this, Finset.card_univ]
      simp
    have hmob1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    have hsub : eR ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) =
        eR ((r.1.val : ℝ) / P - (a : ℝ) / (1 : ℕ), (r.2.val : ℝ) / P - (b : ℝ) / (1 : ℕ)) := by
      dsimp only [eR]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I *
            (((r.1.val : ℝ) / P : ℝ) * (x : ℕ) + ((r.2.val : ℝ) / P : ℝ) * (y : ℕ)) =
          (2 : ℂ) * ↑Real.pi * Complex.I *
            ((((r.1.val : ℝ) / P - (a : ℝ) / (1 : ℕ) : ℝ) : ℂ) * (x : ℕ) +
              (((r.2.val : ℝ) / P - (b : ℝ) / (1 : ℕ) : ℝ) : ℂ) * (y : ℕ)) +
          2 * ↑Real.pi * Complex.I * ((a * (x : ℤ) + b * (y : ℤ) : ℤ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, exp_two_pi_I_int, mul_one]
    rw [hmob1, hpr1]
    simp only [Int.cast_one, Nat.cast_one, div_one, one_mul, hsub, sub_self, norm_zero]
    simpa using hRHS_nn
  -- Now 2 ≤ q
  have hq2 : 2 ≤ q := by omega
  -- Helper: positive walk vector v w
  let v (w : Fin k → Fin m → Bool) : Fin 2 → ℤ := ((List.ofFn w).map g).prod.mulVec v₀
  have hv_ge : ∀ w i, (2 : ℤ) ^ k ≤ v w i :=
    walk_vec_ge_two_pow g (fun b i j => ((hg b).2 i j).1) v₀ (fun i => (hv0 i).1)
  have hMv_nn : ∀ i w j, 0 ≤ (M i).mulVec (v w) j := fun i w j => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
    have h0 : 0 ≤ v w 0 := (lt_of_lt_of_le h2k_pos (hv_ge w 0)).le
    have h1 : 0 ≤ v w 1 := (lt_of_lt_of_le h2k_pos (hv_ge w 1)).le
    exact add_nonneg (mul_nonneg (hM i j 0).1 h0) (mul_nonneg (hM i j 1).1 h1)
  -- Rewrite eR as average over i : Fin n of single-matrix sums eM i
  let eM (i : Fin n) (β : ℝ × ℝ) : ℂ :=
    (1 / (W₀.card : ℂ)) * ∑ w ∈ W₀,
      if (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P then
        Complex.exp (2 * Real.pi * Complex.I *
          (β.1 * ((M i).mulVec (v w) 0 : ℝ) + β.2 * ((M i).mulVec (v w) 1 : ℝ)))
      else 0
  have heR_eq : ∀ β : ℝ × ℝ, eR β = (1 / (n : ℂ)) * ∑ i : Fin n, eM i β := by
    intro β
    dsimp only [eR, μ]
    have hcard_eq : ∀ x y : ℕ,
        (((univ : Finset (Fin n × (Fin k → Fin m → Bool))).filter fun t =>
            t.2 ∈ W₀ ∧ (M t.1).mulVec (v t.2) = ![↑x, ↑y]).card : ℂ) =
        ∑ i : Fin n, ∑ w ∈ W₀, if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0 := by
      intro x y
      have h1 : ((univ : Finset (Fin n × (Fin k → Fin m → Bool))).filter fun t =>
          t.2 ∈ W₀ ∧ (M t.1).mulVec (v t.2) = ![↑x, ↑y]).card =
          ∑ i : Fin n, ∑ w ∈ W₀, if (M i).mulVec (v w) = ![↑x, ↑y] then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hflt : (univ.filter fun w : Fin k → Fin m → Bool => w ∈ W₀ ∧ (M i).mulVec (v w) = ![↑x, ↑y]) =
            W₀.filter fun w => (M i).mulVec (v w) = ![↑x, ↑y] := by
          ext w; simp
        rw [← Finset.sum_filter, hflt, Finset.sum_filter]
      rw [h1]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    have hrew : ∀ x y : ℕ,
        (((((univ : Finset (Fin n × (Fin k → Fin m → Bool))).filter fun t =>
            t.2 ∈ W₀ ∧ (M t.1).mulVec (v t.2) = ![↑x, ↑y]).card : ℝ) / ((n : ℝ) * (W₀.card : ℝ)) : ℝ) : ℂ) =
        (1 / ((n : ℂ) * (W₀.card : ℂ))) *
          ∑ i : Fin n, ∑ w ∈ W₀, if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0 := by
      intro x y
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Complex.ofReal_natCast, hcard_eq x y, div_eq_mul_inv, mul_comm, one_div]
    have hrew' : ∀ x y : ℕ,
        (((((univ : Finset (Fin n × (Fin k → Fin m → Bool))).filter fun t =>
            t.2 ∈ W₀ ∧ (M t.1).mulVec (((List.ofFn t.2).map g).prod.mulVec v₀) = ![↑x, ↑y]).card : ℝ) /
            ((n : ℝ) * (W₀.card : ℝ)) : ℝ) : ℂ) =
        (1 / ((n : ℂ) * (W₀.card : ℂ))) *
          ∑ i : Fin n, ∑ w ∈ W₀, if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0 := hrew
    simp_rw [hrew', mul_assoc, ← Finset.mul_sum]
    have hswap : ∀ F : ℕ → ℕ → ℂ, (∑ x ∈ range P, ∑ y ∈ range P,
        (∑ i : Fin n, ∑ w ∈ W₀, if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0) * F x y) =
        ∑ i : Fin n, ∑ w ∈ W₀,
          if (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P then
            F ((M i).mulVec (v w) 0).toNat ((M i).mulVec (v w) 1).toNat
          else 0 := by
      intro F
      simp_rw [Finset.sum_mul]
      trans ∑ i : Fin n, ∑ x ∈ range P, ∑ y ∈ range P, ∑ w ∈ W₀,
        (if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0) * F x y
      · calc ∑ x ∈ range P, ∑ y ∈ range P, ∑ i : Fin n, ∑ w ∈ W₀,
              (if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0) * F x y
            = ∑ x ∈ range P, ∑ i : Fin n, ∑ y ∈ range P, ∑ w ∈ W₀,
              (if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0) * F x y :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ x ∈ range P, ∑ y ∈ range P, ∑ w ∈ W₀,
              (if (M i).mulVec (v w) = ![↑x, ↑y] then (1 : ℂ) else 0) * F x y :=
              Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs =>
          arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hnn0 := hMv_nn i w 0
        have hnn1 := hMv_nn i w 1
        by_cases hbox : (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P
        · rw [if_pos hbox]
          set x₀ : ℕ := ((M i).mulVec (v w) 0).toNat
          set y₀ : ℕ := ((M i).mulVec (v w) 1).toNat
          have hx₀_eq : (x₀ : ℤ) = (M i).mulVec (v w) 0 := Int.toNat_of_nonneg hnn0
          have hy₀_eq : (y₀ : ℤ) = (M i).mulVec (v w) 1 := Int.toNat_of_nonneg hnn1
          have hx₀_mem : x₀ ∈ range P := Finset.mem_range.mpr (by omega)
          have hy₀_mem : y₀ ∈ range P := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single y₀]
            · have hvec : (M i).mulVec (v w) = ![↑x₀, ↑y₀] := by
                ext j; fin_cases j <;> simp [hx₀_eq, hy₀_eq]
              rw [if_pos hvec, one_mul]
            · intro y _ hy
              have hne : (M i).mulVec (v w) ≠ ![↑x₀, ↑y] := fun h => hy (by
                have h1 : (M i).mulVec (v w) 1 = (y : ℤ) := by simpa using congrFun h 1
                exact Int.ofNat.inj (by omega))
              rw [if_neg hne, zero_mul]
            · intro h; exact absurd hy₀_mem h
          · intro x _ hx
            refine Finset.sum_eq_zero fun y _ => ?_
            have hne : (M i).mulVec (v w) ≠ ![↑x, ↑y] := fun h => hx (by
              have h0 : (M i).mulVec (v w) 0 = (x : ℤ) := by simpa using congrFun h 0
              exact Int.ofNat.inj (by omega))
            rw [if_neg hne, zero_mul]
          · intro h; exact absurd hx₀_mem h
        · rw [if_neg hbox]
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
          have hxlt : x < P := Finset.mem_range.mp hx
          have hylt : y < P := Finset.mem_range.mp hy
          have hne : (M i).mulVec (v w) ≠ ![↑x, ↑y] := fun h => hbox ⟨by
            have h0 : (M i).mulVec (v w) 0 = (x : ℤ) := by simpa using congrFun h 0
            omega, by
            have h1 : (M i).mulVec (v w) 1 = (y : ℤ) := by simpa using congrFun h 1
            omega⟩
          rw [if_neg hne, zero_mul]
    rw [hswap]
    dsimp only [eM]
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hbox : (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P
    · rw [if_pos hbox, if_pos hbox]
      have hxC : ((((M i).mulVec (v w) 0).toNat : ℕ) : ℂ) = ((M i).mulVec (v w) 0 : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (hMv_nn i w 0)
      have hyC : ((((M i).mulVec (v w) 1).toNat : ℕ) : ℂ) = ((M i).mulVec (v w) 1 : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (hMv_nn i w 1)
      congr 1; push_cast; rw [hxC, hyC]; ring
    · rw [if_neg hbox, if_neg hbox]
  -- Case 2: P ≤ 2 ^ k (every M i * v w has coordinate ≥ P, so eM i = 0 identically)
  by_cases hk_big : P ≤ 2 ^ k
  · have hK_ge2 : 2 ≤ K := by
      rw [hK]
      have hsq : 1 ≤ (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2 := one_le_pow₀ (by omega)
      have hexp : 1 ≤ 20000 * (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2 := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (20000 * (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
    have h2Q : 2 ≤ Q := le_trans hK_ge2 hKQ
    have heM_zero : ∀ i β, eM i β = 0 := by
      intro i β
      dsimp only [eM]
      have hdet_ne : (M i).det ≠ 0 := fun h0 => hMdet i 2 h2Q Nat.prime_two (by rw [h0]; exact dvd_zero _)
      have hrow0 : 1 ≤ M i 0 0 + M i 0 1 := by
        by_contra hlt
        have h00 : M i 0 0 = 0 := by linarith [(hM i 0 0).1, (hM i 0 1).1]
        have h01 : M i 0 1 = 0 := by linarith [(hM i 0 0).1, (hM i 0 1).1]
        apply hdet_ne; rw [Matrix.det_fin_two, h00, h01]; ring
      have hsum0 : ∑ w ∈ W₀,
          (if (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P then
            Complex.exp (2 * Real.pi * Complex.I *
              (β.1 * ((M i).mulVec (v w) 0 : ℝ) + β.2 * ((M i).mulVec (v w) 1 : ℝ)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hgeP : (P : ℤ) ≤ (M i).mulVec (v w) 0 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have h2k_ge : (P : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast hk_big
          have hv0_ge := hv_ge w 0
          have hv1_ge := hv_ge w 1
          have h00 := (hM i 0 0).1
          have h01 := (hM i 0 1).1
          have hsum_ge : (M i 0 0 + M i 0 1) * (2 : ℤ) ^ k ≤ M i 0 0 * v w 0 + M i 0 1 * v w 1 := by
            have := mul_le_mul_of_nonneg_left hv0_ge h00
            have := mul_le_mul_of_nonneg_left hv1_ge h01
            linarith
          have h2k_nn : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by norm_num) k
          have h1 : (2 : ℤ) ^ k ≤ (M i 0 0 + M i 0 1) * (2 : ℤ) ^ k := by
            calc (2 : ℤ) ^ k = 1 * (2 : ℤ) ^ k := (one_mul _).symm
              _ ≤ (M i 0 0 + M i 0 1) * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right hrow0 h2k_nn
          linarith
        rw [if_neg (by omega)]
      rw [hsum0, mul_zero]
    rw [heR_eq, heR_eq]
    simp only [heM_zero, Finset.sum_const_zero, mul_zero, sub_self, norm_zero]
    exact hRHS_nn
  -- Main case: 2 ≤ q ≤ Q and 2^k < 4*X
  have hk_lt : 2 ^ k < 4 * X := by omega
  set β : ℝ × ℝ := ((r.1.val : ℝ) / P - (a : ℝ) / q, (r.2.val : ℝ) / P - (b : ℝ) / q)
  have hβ1 : |β.1| ≤ (K : ℝ) / P := by
    have h1 : |(q : ℝ) * (r.1.val : ℝ) - (a : ℝ) * (P : ℝ)| ≤ (K : ℝ) * (q : ℝ) := by
      exact_mod_cast hr1
    have hrew : β.1 = ((q : ℝ) * (r.1.val : ℝ) - (a : ℝ) * (P : ℝ)) / ((q : ℝ) * (P : ℝ)) := by
      dsimp only [β]; field_simp [hq_pos.ne', hP_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq_pos hP_pos), div_le_iff₀ (mul_pos hq_pos hP_pos)]
    have : (K : ℝ) / P * ((q : ℝ) * P) = (K : ℝ) * (q : ℝ) := by field_simp [hP_pos.ne']
    linarith
  have hβ2 : |β.2| ≤ (K : ℝ) / P := by
    have h1 : |(q : ℝ) * (r.2.val : ℝ) - (b : ℝ) * (P : ℝ)| ≤ (K : ℝ) * (q : ℝ) := by
      exact_mod_cast hr2
    have hrew : β.2 = ((q : ℝ) * (r.2.val : ℝ) - (b : ℝ) * (P : ℝ)) / ((q : ℝ) * (P : ℝ)) := by
      dsimp only [β]; field_simp [hq_pos.ne', hP_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq_pos hP_pos), div_le_iff₀ (mul_pos hq_pos hP_pos)]
    have : (K : ℝ) / P * ((q : ℝ) * P) = (K : ℝ) * (q : ℝ) := by field_simp [hP_pos.ne']
    linarith
  -- Apply triangle inequality over i : Fin n
  rw [heR_eq, heR_eq]
  have hdiff : (1 / (n : ℂ)) * (∑ i : Fin n, eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P)) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * ((1 / (n : ℂ)) * ∑ i : Fin n, eM i β) =
      (1 / (n : ℂ)) * ∑ i : Fin n,
        (eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) - ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * eM i β) := by
    rw [← mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hterm_bd : ∀ i : Fin n,
      ‖eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * eM i β‖ ≤
        C * (1 - c') ^ k * (q : ℝ) ^ 2 := by
    intro i
    have hram := hH1 q a b (M i) hgcd_ab (fun p hp hpr => hMdet i p (le_trans hp hqQ) hpr)
    have hsingle := hmain X Q K k R η (M i) v₀ hX hη0 hη1 hQ hK hKQ hKQX hR hk_lt
      hgcd_v0 hv0 (hM i) (hMdet i) hW₀ q hq2 hqQ a b hgcd_ab β hβ1 hβ2
    -- Rewrite eM i (r/P) - (μ(q)/pr) * eM i β into the exact centered sum in hsingle
    have hrewrite : eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * eM i β =
        (1 / (W₀.card : ℂ)) * ∑ w ∈ W₀,
          if (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P then
            Complex.exp (2 * Real.pi * Complex.I *
              (β.1 * ((M i).mulVec (v w) 0 : ℝ) + β.2 * ((M i).mulVec (v w) 1 : ℝ))) *
            (Complex.exp (2 * Real.pi * Complex.I *
                (((a * ((M i).mulVec (v w) 0) + b * ((M i).mulVec (v w) 1) : ℤ) : ℂ) / (q : ℂ))) -
              (∑ u ∈ (univ : Finset (ZMod q × ZMod q)).filter (fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1),
                Complex.exp (2 * Real.pi * Complex.I *
                  (((a * ((M i).mulVec ![↑u.1.val, ↑u.2.val] 0) + b * ((M i).mulVec ![↑u.1.val, ↑u.2.val] 1) : ℤ) : ℂ) / (q : ℂ)))) /
                (pr : ℂ))
          else 0 := by
      rw [hram]
      dsimp only [eM]
      rw [← mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hbox : (M i).mulVec (v w) 0 < P ∧ (M i).mulVec (v w) 1 < P
      · rw [if_pos hbox, if_pos hbox, if_pos hbox]
        have hexp_split :
            Complex.exp (2 * Real.pi * Complex.I *
              (((r.1.val : ℝ) / P : ℝ) * ((M i).mulVec (v w) 0 : ℝ) +
                ((r.2.val : ℝ) / P : ℝ) * ((M i).mulVec (v w) 1 : ℝ))) =
            Complex.exp (2 * Real.pi * Complex.I *
              (β.1 * ((M i).mulVec (v w) 0 : ℝ) + β.2 * ((M i).mulVec (v w) 1 : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((a * ((M i).mulVec (v w) 0) + b * ((M i).mulVec (v w) 1) : ℤ) : ℂ) / (q : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          dsimp only [β]
          push_cast; field_simp [hq_pos.ne']; ring
        rw [hexp_split]; ring
      · rw [if_neg hbox, if_neg hbox, if_neg hbox]; ring
    rw [hrewrite]
    exact hsingle
  have hinv_n_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
  calc 1 / (n : ℝ) * ‖∑ i : Fin n,
          (eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) -
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * eM i β)‖
      ≤ 1 / (n : ℝ) * ∑ i : Fin n,
          ‖eM i ((r.1.val : ℝ) / P, (r.2.val : ℝ) / P) -
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (pr : ℂ) * eM i β‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv_n_nn
    _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (C * (1 - c') ^ k * (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_bd i) hinv_n_nn
    _ = C * (1 - c') ^ k * (q : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4_H2_R1
