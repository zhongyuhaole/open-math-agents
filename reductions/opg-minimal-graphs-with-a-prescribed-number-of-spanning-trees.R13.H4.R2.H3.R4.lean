import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2
import Mathlib

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2.H3.R4
-- Hub-0 degree slice mixture revision of R13.H4.R2.H3.R3:
--   - H1, H2: identical to R3.
--   - H3: replaces the uniform measure on A₂ with the uniform mixture over hub-0 degree
--         slices m ∈ Icc (2*N₂/5) (3*N₂/5), eliminating the singular Cantor valley for d ≥ 160.
--   - H4: uses the same hub-0 degree slice mixture over Icc (2*N/5) (3*N/5) and adds an
--         explicit cutoff R : ℕ with X ≤ l^N * R * L^(2*s) and W = {w : ∀ i, R ≤ v w i}
--         to prevent the low-q L² blowup.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

open Classical in
/-- Bourgain–Varjú uniform spectral gap for `S_m` on `SL₂(ℤ/qℤ)` (`m ≥ 4`, all `q ≥ 1`),
together with unimodularity, entry positivity/bound, and mean log-growth of `hm`. -/
def H1 : Prop :=
∀ m : ℕ, 4 ≤ m →
let hm (b : Fin m → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
let adj (i j : Fin (m+3)) : Bool := if hij : i=j then false else let a := min i.1 j.1; let c := max i.1 j.1
if hc : c=m+2 then true else if hc1 : c=1 then false else let w := if c=2 then 0 else c-1
if b ⟨c-2, by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w) else decide (a≠w)
let L : Matrix (Fin (m+3)) (Fin (m+3)) ℤ := .of fun i j => if i=j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
let dl {k} (f : Fin k → Fin (m+3)) := (L.submatrix f f).det
let s (i : Fin m) : Finset (Fin (m+3)) := if i.1=0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1+1, by omega⟩}
![![dl fun i : Fin (m+1) => ⟨i.1+2, by omega⟩, dl fun i : Fin (m+2) => ⟨i.1+1, by omega⟩], ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m+1) => ⟨i.1, by omega⟩]]
(∀ b, (hm b).det=1) ∧ (∀ b i j, 0 < hm b i j ∧ hm b i j ≤ ((m+3 : ℕ) : ℤ)^(m+3)) ∧
(1/2 : ℝ)*(m+1)*Real.log (m+1) ≤ (1/(2 : ℝ)^m)*∑ b : Fin m → Bool, Real.log (hm b 0 0 : ℝ) ∧
(∃ b₁ b₂, hm b₁ * hm b₂ ≠ hm b₂ * hm b₁) ∧
∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (q : ℕ) [NeZero q],
let G := (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).filter (·.det=1)
let T (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) g := (1/(2 : ℝ)^m)*∑ b, f (g*(hm b).map Int.cast)
∀ (L : ℕ) f, (∑ g ∈ G, f g=0) → ∑ g ∈ G, (T^[L] f g)^2 ≤ (1-c)^(2*L)*∑ g ∈ G, (f g)^2

open Classical in
/-- Major-arc `SL₂(ℤ/qℤ) × ℝ²` decoupling deduced from the `SL₂(ℤ/qℤ)` walk equidistribution
bound (which `main` derives from `H1`). -/
def H2 : Prop :=
∀ (m : ℕ) (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ) (c : ℝ), 4 ≤ m → 0 < c → c < 1 →
(∀ b, (g b).det=1 ∧ ∀ i j, 0 < g b i j ∧ g b i j ≤ ((m+3 : ℕ) : ℤ)^(m+3)) →
(m+1 : ℝ)*Real.log (m+1)/2 ≤ (1/(2 : ℝ)^m)*∑ b, Real.log (g b 0 0 : ℝ) →
(∀ (q : ℕ) [NeZero q] (k : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ),
let G := (univ : Finset (Matrix (Fin 2) _ (ZMod q))).filter (·.det=1); (∀ x ∈ G, |f x| ≤ 1) →
|(1/(2 : ℝ)^(m*k))*∑ w : Fin k → Fin m → Bool, f (((List.ofFn w).map g).prod.map Int.cast)-(1/(G.card : ℝ))*∑ x ∈ G, f x| ≤ (1-c)^k*(q : ℝ)^2) →
∃ (C c' η₁ : ℝ), 0 < C ∧ 0 < c' ∧ c' < 1 ∧ 0 < η₁ ∧ η₁ < 1/16 ∧
∀ (X Q K k n R : ℕ) (η : ℝ) (M : Fin n → Matrix (Fin 2) _ ℤ) (v₀ : Fin 2 → ℤ),
∀ (hX : 16 ≤ X), 0 < η → η ≤ η₁ → Q=⌊(X : ℝ)^η⌋₊ → K=2^(20000*(Nat.log 2 (Nat.log 2 X+2)+10)^2) → K ≤ Q → 4*K*Q^2 < 4*X → (X : ℝ)^(1/20 : ℝ) ≤ R →
0 < n → Int.gcd (v₀ 0) (v₀ 1)=1 → (∀ i, 0 < v₀ i ∧ (v₀ i : ℝ) ≤ (X : ℝ)^(1/100 : ℝ)) → (∀ i a b, 0 ≤ M i a b ∧ (M i a b : ℝ) ≤ (X : ℝ)^(91/100 : ℝ)) →
(∀ i, ∀ p ≤ Q, p.Prime → ¬((p : ℤ) ∣ (M i).det)) →
let W₀ := (univ : Finset (Fin k → Fin m → Bool)).filter fun w => let v := ((List.ofFn w).map g).prod.mulVec v₀; (R : ℤ) ≤ v 0 ∧ (R : ℤ) ≤ v 1
2^(m*k) ≤ 2*W₀.card → let P := 4*X; letI : NeZero P := ⟨by omega⟩
let μ (x : ℕ×ℕ) : ℝ := (((univ : Finset (Fin n×(Fin k → Fin m → Bool))).filter fun t => t.2 ∈ W₀ ∧ (M t.1).mulVec (((List.ofFn t.2).map g).prod.mulVec v₀)=![↑x.1, ↑x.2]).card : ℝ)/(n*W₀.card)
let eR (β : ℝ×ℝ) := ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ)*Complex.exp (2*Real.pi*Complex.I*(β.1*a+β.2*b))
∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ a b : ℤ, Int.gcd (Int.gcd a b) q=1 → ∀ r : ZMod P×ZMod P, |(q : ℤ)*r.1.val-a*P| ≤ K*q → |(q : ℤ)*r.2.val-b*P| ≤ K*q →
let pr := ((univ : Finset (ZMod q×ZMod q)).filter fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q=1).card
‖eR (r.1.val/P, r.2.val/P)-((ArithmeticFunction.moebius q : ℤ) : ℂ)/(pr : ℂ)*eR (r.1.val/P-a/q, r.2.val/P-b/q)‖ ≤ C*(1-c')^k*q^2

open Classical in
/-- Pure `S₂` minor-arc (`q > X^η` or `|β| > K₀/P`) `L²` Fourier decay for any fixed primitive
vector `v ∈ ℤ²` in the `β ∈ [4/5, 9/10]` regime, under the hub-0 degree slice mixture over
`Icc (2*N₂/5) (3*N₂/5)`. -/
def H3 : Prop :=
∃ d₀:ℕ,∃ η₀:ℝ,5≤d₀∧0<η₀∧η₀<1/4∧∀ d s₀:ℕ,d₀≤d→s₀=2*d→
let A n:=Fin n→Finset (Fin s₀)
let M {N}(S:A N):Matrix (Fin N⊕Fin (s₀-1)) _ ℤ:=.of fun
| .inl i,.inl j=>if i=j then d+(if i.1=0 then 0 else 1)+(if i.1+1=N then 0 else 1) else if i.1+1=j.1∨j.1+1=i.1 then -1 else 0
| .inl i,.inr a|.inr a,.inl i=>if ⟨a.1+1,by omega⟩∈S i then -1 else 0
| .inr a,.inr b=>if a=b then #(univ.filter (⟨a.1+1,by omega⟩∈S ·)) else 0
let D {N} a b (S:A N):=((M S).submatrix (Sum.map (⟨·.1+a,by omega⟩:Fin (N-a-b)→_) id) (Sum.map (⟨·.1+a,by omega⟩:Fin (N-a-b)→_) id)).det
let l:=((d+2:ℝ)+Real.sqrt (d^2+4*d))/2
∀ η:ℝ,0<η→η≤η₀→∃ X₀:ℕ,∀ X (hX:X₀≤X) [NeZero (4*X)],
let lg:=Nat.log 2 X+1;let U:=(Nat.log 2 (Nat.log 2 X+2)+10)^2;let Q:=⌊(X:ℝ)^η⌋₊;let P:=4*X;let K:=2^(1000*U)
let maj:=(univ:Finset (ZMod P×ZMod P)).filter fun r=>∃ q∈Icc 1 Q,∃ a₁ a₂:ℤ,Int.gcd (Int.gcd a₁ a₂) q=1∧|(q:ℤ)*r.1.val-a₁*P|≤K*q∧|(q:ℤ)*r.2.val-a₂*P|≤K*q
let e (f:ℕ×ℕ→ℝ)(r:ZMod P×ZMod P):=∑ a∈range P,∑ b∈range P,(f (a,b):ℂ)*Complex.exp (2*Real.pi*Complex.I*(((r.1.val*a+r.2.val*b:ℕ):ℂ)/P))
∀ (N₂:ℕ)(_:2≤N₂)(v:Fin 2→ℤ),(4/5:ℝ)*Real.log X≤N₂*Real.log l→N₂*Real.log l≤(9/10:ℝ)*Real.log X→
Int.gcd (v 0) (v 1)=1→(X:ℝ)≤l^N₂*v 0*lg^(2*s₀)→(X:ℝ)≤l^N₂*v 1*lg^(2*s₀)→
let I:=Icc (2*N₂/5) (3*N₂/5)
let A₂ m:=(univ:Finset (A N₂)).filter fun S=>(∀ j,#(S j)=d)∧(∀ h:Fin s₀,N₂≤4*#(univ.filter (h∈S ·))∧(h.1=0→#(univ.filter (h∈S ·))=m))∧∀ p≤Q,p.Prime→¬((p:ℤ)∣D 0 1 S*D 1 0 S-D 0 0 S*D 1 1 S)
let ν (q:ℕ×ℕ):ℝ:=(1/(I.card:ℝ))*∑ m∈I,(((A₂ m).filter fun S=>v 0*(D 0 0 S+D 1 0 S)+v 1*D 0 0 S=q.1∧v 0*(D 0 1 S+D 1 1 S)+v 1*D 0 1 S=q.2).card:ℝ)/(A₂ m).card
(1/(P:ℝ)^2)*∑ r∉maj,‖e ν r‖^2≤(lg:ℝ)^(8*s₀)/((X:ℝ)^2*(2:ℝ)^(503*U))

open Classical Real in
/-- Existence of valid `(S₁, S₂, k, R)` parameters in the `β ∈ [4/5, 9/10]` regime using the
uniform mixture over balanced, `Q`-det-coprime hub-0 degree slices `m ∈ Icc (2*N/5) (3*N/5)`,
with bounded primitive `v₀`, cutoff `R` satisfying `X ≤ l^N * R * L^(2*s)`, Bourgain–Varjú
budget, `L²` upper bound, and box-density lower bound. -/
def H4 : Prop :=
∀ δ:ℝ,0<δ→∃ m₀:ℕ,4≤ m₀∧∀ m,m₀≤ m→∀ g:(Fin m→Bool)→Matrix (Fin 2) _ ℤ,
(∀ b,(g b).det=1∧∀ i j,0<g b i j∧g b i j≤(m+3:ℤ)^(m+3))→
(m+1:ℝ)*log (m+1)/2≤(2:ℝ)^(-(m:ℤ))*∑ b,log (g b 0 0:ℝ)→(∃ b₁ b₂,g b₁*g b₂≠g b₂*g b₁)→
∀ d₀ (η₀ C c':ℝ),0<η₀→0<C→0<c'→c'<1→
∃ (d X₀:ℕ)(α c₀ c₁ η:ℝ),d₀≤d∧1≤d∧16≤X₀∧0<α∧0≤c₀∧0<c₁∧0<η∧η≤η₀∧η<1/16∧
let s:=2*d;let F:=Finset (Fin s);let dg {N}(S:Fin N→F) u:=#(univ.filter (u∈S ·))
let M {N}(S:Fin N→F):Matrix (Fin N⊕Fin (s-1)) _ ℤ:=.of fun
| .inl i,.inl j=>if i=j then d+(if i.1=0 then 0 else 1)+(if i.1+1=N then 0 else 1) else if i.1+1=j.1∨j.1+1=i.1 then -1 else 0
| .inl i,.inr a|.inr a,.inl i=>if ⟨a.1+1,by omega⟩∈S i then -1 else 0
| .inr a,.inr b=>if a=b then dg S ⟨a.1+1,by omega⟩ else 0
let D {N} a b S:=let f:=Sum.map (⟨·.1+a,by omega⟩:Fin (N-a-b)→Fin N) id;((M S).submatrix f f).det
let l:=((d+2:ℝ)+√(d^2+4*d))/2
∀ X≥X₀,let L:=Nat.log 2 X+1;let U:=(Nat.log 2 (L+1)+10)^2;let Q:=⌊(X:ℝ)^η⌋₊;let E:=range (4*X);let K:=2^(20000*U);let h:=X/K
let B:=(Ico X (2*X)×ˢE).filter fun q=>let y:=⌊(α+c₀/L)*q.1⌋₊;y≤q.2∧q.2<y+max 1 ⌊c₁*X/L⌋₊∧∀ p≤Q,p.Prime→¬(p∣q.1∧p∣q.2)
α+c₀/L+c₁/L≤1∧K≤Q∧K*Q^2<X∧5≤α*2^(5000*U)∧∃ (n N k R:ℕ)(S₁:Fin n→F),
let v₀:=![D 0 0 S₁,D 0 1 S₁];2≤n∧2≤N∧(∀ i,#(S₁ i)=d)∧Int.gcd (v₀ 0) (v₀ 1)=1∧(∀ i,0<v₀ i∧(v₀ i:ℝ)≤X^(1/100:ℝ))∧
↑(n+(m+1)*k+N+2*s-1)≤δ*log X∧4/5*log X≤N*log l∧N*log l≤9/10*log X∧(X:ℝ)≤l^N*R*L^(2*s)∧
let bm S:=Matrix.of ![![D 0 0 S+D 1 0 S,D 0 0 S],![D 0 1 S+D 1 1 S,D 0 1 S]];let I:=Icc (2*N/5) (3*N/5)
let A j:=univ.filter fun S:Fin N→F=>(∀ i,#(S i)=d)∧(∀ u,N≤4*dg S u∧(u.1=0→dg S u=j))∧∀ p≤Q,p.Prime→¬(↑p∣(bm S).det)
let v w:=((List.ofFn w).map g).prod.mulVec v₀;let W:=univ.filter fun w:Fin k→Fin m→Bool=>∀ i,↑R≤v w i
let μ q:ℝ:=(∑ j∈I,#((A j×ˢW).filter fun t=>(bm t.1).mulVec (v t.2)=![↑q.1,↑q.2])/(#(A j)*#W:ℝ))/#I
(∀ j∈I,0<#(A j)∧∀ S∈A j,∀ i r,0≤bm S i r∧(bm S i r:ℝ)≤X^(91/100:ℝ))∧2^(m*k)≤2*#W∧
2000*Q^7*K^2*(C*(1-c')^k)^2*L^4*2^(500*U)≤1∧
∑ q∈E×ˢE,μ q^2≤L^2/X^2∧∀ x∈B,1000*(2*h+1)^2≤#B*L^2*∑ y∈Icc (x.1-h) (x.1+h)×ˢIcc (x.2-h) (x.2+h),μ y

section Helpers

/-! ### 1. Bourgain–Varjú spectral gap to `L`-step walk equidistribution -/

private lemma matrix_map_intCast_mul {q : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map (Int.cast : ℤ → ZMod q) = A.map (Int.cast : ℤ → ZMod q) * B.map (Int.cast : ℤ → ZMod q) := by
  ext i j; simp [Matrix.mul_apply]

private lemma walk_iter_eq {m q : ℕ} [NeZero q] (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) :
    let T (h : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) (x : Matrix (Fin 2) (Fin 2) (ZMod q)) : ℝ :=
      (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, h (x * (g b).map (Int.cast : ℤ → ZMod q))
    ∀ (L : ℕ) (x : Matrix (Fin 2) (Fin 2) (ZMod q)),
      T^[L] f x = (1 / (2 : ℝ) ^ (m * L)) *
        ∑ w : Fin L → (Fin m → Bool),
          f (x * ((List.ofFn w).map g).prod.map (Int.cast : ℤ → ZMod q)) := by
  intro T L
  induction L with
  | zero =>
    intro x
    simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, div_one, one_mul,
      List.ofFn_zero, List.map_nil, List.prod_nil]
    have hcard : (univ : Finset (Fin 0 → (Fin m → Bool))).card = 1 := by simp
    have hm1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod q) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [sum_const, hcard, one_smul, hm1, mul_one]
  | succ L ih =>
    intro x
    rw [Function.iterate_succ_apply']
    change (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool,
      T^[L] f (x * (g b).map (Int.cast : ℤ → ZMod q)) = _
    simp_rw [ih, ← mul_sum]
    have hpow : (1 / (2 : ℝ) ^ m) * (1 / (2 : ℝ) ^ (m * L)) = 1 / (2 : ℝ) ^ (m * (L + 1)) := by
      rw [one_div_mul_one_div, ← pow_add]; congr 2; ring
    rw [← mul_assoc, hpow]
    congr 1
    rw [← Fintype.sum_prod_type']
    let e : (Fin m → Bool) × (Fin L → Fin m → Bool) ≃ (Fin (L + 1) → Fin m → Bool) :=
      Fin.consEquiv (fun _ => Fin m → Bool)
    refine Fintype.sum_equiv e _ _ (fun p => ?_)
    have hcons : List.ofFn (e p) = p.1 :: List.ofFn p.2 := by
      rw [List.ofFn_succ]; simp [e]
    have hmap : ((List.ofFn (e p)).map g).prod.map (Int.cast : ℤ → ZMod q) =
        (g p.1).map (Int.cast : ℤ → ZMod q) *
          ((List.ofFn p.2).map g).prod.map (Int.cast : ℤ → ZMod q) := by
      rw [hcons, List.map_cons, List.prod_cons, matrix_map_intCast_mul]
    rw [hmap, Matrix.mul_assoc]

private lemma walk_iter_sub_const {m q : ℕ} [NeZero q]
    (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) (a : ℝ) (L : ℕ)
    (x : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    let T (h : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) (y : Matrix (Fin 2) (Fin 2) (ZMod q)) : ℝ :=
      (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, h (y * (g b).map (Int.cast : ℤ → ZMod q))
    T^[L] (fun y => f y - a) x = T^[L] f x - a := by
  intro T
  rw [walk_iter_eq g (fun y => f y - a) L x, walk_iter_eq g f L x, sum_sub_distrib, mul_sub]
  have hcard : (univ : Finset (Fin L → Fin m → Bool)).card = 2 ^ (m * L) := by
    simp [Fintype.card_pi, Fintype.card_bool, pow_mul]
  rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ℝ) ^ (m * L) ≠ 0 := by positivity
  field_simp [hpos]

private lemma bv_equidist {m q : ℕ} [NeZero q]
    (g : (Fin m → Bool) → Matrix (Fin 2) (Fin 2) ℤ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hbv : let G := (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).filter (·.det = 1)
      let T (h : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) (x : Matrix (Fin 2) (Fin 2) (ZMod q)) : ℝ :=
        (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, h (x * (g b).map (Int.cast : ℤ → ZMod q))
      ∀ (L : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ),
        (∑ x ∈ G, f x = 0) → ∑ x ∈ G, (T^[L] f x) ^ 2 ≤ (1 - c) ^ (2 * L) * ∑ x ∈ G, (f x) ^ 2)
    (L : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ)
    (hf : ∀ x ∈ (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).filter (·.det = 1), |f x| ≤ 1) :
    let G := (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).filter (·.det = 1)
    |(1 / (2 : ℝ) ^ (m * L)) * ∑ w : Fin L → Fin m → Bool,
        f (((List.ofFn w).map g).prod.map (Int.cast : ℤ → ZMod q))
      - (1 / (G.card : ℝ)) * ∑ x ∈ G, f x| ≤ (1 - c) ^ L * (q : ℝ) ^ 2 := by
  intro G
  have h1G : (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) ∈ G := by simp [G, Matrix.det_one]
  have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨1, h1G⟩
  set avg : ℝ := (1 / (G.card : ℝ)) * ∑ x ∈ G, f x
  let f₀ : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ := fun x => f x - avg
  have hsum0 : ∑ x ∈ G, f₀ x = 0 := by
    simp only [f₀, sum_sub_distrib, sum_const, nsmul_eq_mul, avg]
    field_simp [hGpos.ne']
    ring
  have hspec := hbv L f₀ hsum0
  set T : (Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ) → Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ :=
    fun h x => (1 / (2 : ℝ) ^ m) * ∑ b : Fin m → Bool, h (x * (g b).map (Int.cast : ℤ → ZMod q))
  have hpt : (T^[L] f₀ 1) ^ 2 ≤ ∑ x ∈ G, (T^[L] f₀ x) ^ 2 :=
    single_le_sum (fun x _ => sq_nonneg _) h1G
  have hl2 : ∑ x ∈ G, (f₀ x) ^ 2 ≤ (G.card : ℝ) := by
    have hexp : ∑ x ∈ G, (f x - avg) ^ 2 = (∑ x ∈ G, (f x) ^ 2) - (G.card : ℝ) * avg ^ 2 := by
      have : ∑ x ∈ G, (f x - avg) ^ 2 = ∑ x ∈ G, ((f x) ^ 2 - 2 * avg * f x + avg ^ 2) :=
        sum_congr rfl fun x _ => by ring
      rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have hsf : ∑ x ∈ G, f x = (G.card : ℝ) * avg := by simp only [avg]; field_simp [hGpos.ne']
      rw [hsf]; ring
    have hbd : ∑ x ∈ G, (f x) ^ 2 ≤ ∑ _x ∈ G, (1 : ℝ) := sum_le_sum fun x hx => by
      have hx' := abs_le.mp (hf x hx); nlinarith
    simp only [f₀, hexp]; simp only [sum_const, nsmul_eq_mul, mul_one] at hbd
    nlinarith [sq_nonneg avg]
  have hGcard : (G.card : ℝ) ≤ (q : ℝ) ^ 4 := by
    have hle : G.card ≤ (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).card := card_filter_le _ _
    have hc : (univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod q))).card = q ^ 4 := by
      rw [card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod q) = q ^ 4
      simp [Fintype.card_pi, ZMod.card]; ring
    rw [hc] at hle; exact_mod_cast hle
  have hsq : (T^[L] f₀ 1) ^ 2 ≤ ((1 - c) ^ L * (q : ℝ) ^ 2) ^ 2 := by
    have hpow : ((1 - c) ^ L * (q : ℝ) ^ 2) ^ 2 = (1 - c) ^ (2 * L) * (q : ℝ) ^ 4 := by ring
    rw [hpow]
    have h1c : 0 ≤ (1 - c) ^ (2 * L) := by positivity
    calc (T^[L] f₀ 1) ^ 2 ≤ ∑ x ∈ G, (T^[L] f₀ x) ^ 2 := hpt
      _ ≤ (1 - c) ^ (2 * L) * ∑ x ∈ G, (f₀ x) ^ 2 := hspec
      _ ≤ (1 - c) ^ (2 * L) * (G.card : ℝ) := mul_le_mul_of_nonneg_left hl2 h1c
      _ ≤ (1 - c) ^ (2 * L) * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hGcard h1c
  have hval : T^[L] f₀ 1 = (1 / (2 : ℝ) ^ (m * L)) * ∑ w : Fin L → Fin m → Bool,
      f (((List.ofFn w).map g).prod.map (Int.cast : ℤ → ZMod q)) - avg := by
    rw [walk_iter_sub_const g f avg L 1, walk_iter_eq g f L 1]; simp only [one_mul]
  rw [← hval]
  exact abs_le_of_sq_le_sq hsq (by positivity)

private lemma sl2_preserves_gcd (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) (v : Fin 2 → ℤ) :
    Int.gcd (A.mulVec v 0) (A.mulVec v 1) = Int.gcd (v 0) (v 1) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have dvd_gcd_of : ∀ (d : ℕ) (a b : ℤ), (d : ℤ) ∣ a → (d : ℤ) ∣ b → d ∣ Int.gcd a b := by
    intro d a b ha hb
    exact Nat.dvd_gcd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb)
  have hd1 : Int.gcd (v 0) (v 1) ∣ Int.gcd (A.mulVec v 0) (A.mulVec v 1) := by
    refine dvd_gcd_of _ _ _ ?_ ?_ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hv0 : v 0 = A 1 1 * A.mulVec v 0 - A 0 1 * A.mulVec v 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc v 0 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * v 0 := by rw [hd, one_mul]
      _ = A 1 1 * (A 0 0 * v 0 + A 0 1 * v 1) - A 0 1 * (A 1 0 * v 0 + A 1 1 * v 1) := by ring
  have hv1 : v 1 = -A 1 0 * A.mulVec v 0 + A 0 0 * A.mulVec v 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc v 1 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * v 1 := by rw [hd, one_mul]
      _ = -A 1 0 * (A 0 0 * v 0 + A 0 1 * v 1) + A 0 0 * (A 1 0 * v 0 + A 1 1 * v 1) := by ring
  have hd2 : Int.gcd (A.mulVec v 0) (A.mulVec v 1) ∣ Int.gcd (v 0) (v 1) := by
    refine dvd_gcd_of _ _ _ ?_ ?_
    · rw [hv0]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [hv1]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  exact Nat.dvd_antisymm hd2 hd1

/-! ### 2. Exact 1D/2D DFT, Inversion, and Parseval on `ZMod P × ZMod P` -/

private noncomputable def e1 (P : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t / (P : ℝ) : ℝ) : ℂ))

private lemma e1_zero (P : ℕ) : e1 P 0 = 1 := by simp [e1]

private lemma e1_add (P : ℕ) (s t : ℝ) : e1 P (s + t) = e1 P s * e1 P t := by
  simp only [e1, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma e1_neg (P : ℕ) (t : ℝ) : e1 P (-t) = star (e1 P t) := by
  simp only [e1, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
  push_cast; ring

private lemma e1_sub (P : ℕ) (s t : ℝ) : e1 P (s - t) = e1 P s * star (e1 P t) := by
  rw [← e1_neg, ← e1_add, sub_eq_add_neg]

private lemma norm_e1 (P : ℕ) (t : ℝ) : ‖e1 P t‖ = 1 := by
  simp only [e1]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ((t / (P : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (t / (P : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_e1_sub_one_le (P : ℕ) (t : ℝ) :
    ‖e1 P t - 1‖ ≤ 2 * Real.pi * |t / (P : ℝ)| := by
  simp only [e1]
  have hrew : (2 : ℂ) * ↑Real.pi * Complex.I * ((t / (P : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (t / (P : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hrew]
  have hθ := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (t / (P : ℝ)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hθ
  exact hθ

private lemma e1_int_mul (P : ℕ) (k : ℤ) : e1 P ((k : ℝ) * (P : ℝ)) = 1 := by
  by_cases hP : P = 0
  · simp [e1, hP]
  · simp only [e1]
    have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP
    rw [show ((k : ℝ) * (P : ℝ) / (P : ℝ)) = (k : ℝ) by field_simp [hPR]]
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e1_mod_int (P : ℕ) (s t : ℝ) (k : ℤ) (h : s = t + (k : ℝ) * (P : ℝ)) :
    e1 P s = e1 P t := by
  rw [h, e1_add, e1_int_mul, mul_one]

private lemma sum_zmod_eq_range {P : ℕ} [NeZero P] {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ r : ZMod P, f r.val = ∑ k ∈ range P, f k := by
  rw [← Fin.sum_univ_eq_sum_range f P]
  refine sum_nbij' (fun r : ZMod P => ⟨r.val, ZMod.val_lt r⟩)
    (fun k : Fin P => (k.1 : ZMod P))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun r _ => by simp)
    (fun k _ => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]))
    (fun _ _ => rfl)

private lemma sum_e1_zmod (P : ℕ) [NeZero P] (a : ZMod P) :
    ∑ r : ZMod P, e1 P ((r.val : ℝ) * (a.val : ℝ)) = if a = 0 then (P : ℂ) else 0 := by
  have hPpos : 0 < P := NeZero.pos P
  have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  by_cases ha : a = 0
  · subst ha; simp [e1]
  · rw [if_neg ha]
    have haval_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
    have haval_lt : a.val < P := ZMod.val_lt a
    let ζ : ℂ := e1 P (a.val : ℝ)
    have hsum : ∑ r : ZMod P, e1 P ((r.val : ℝ) * (a.val : ℝ)) = ∑ k ∈ range P, ζ ^ k := by
      have : ∀ r : ZMod P, e1 P ((r.val : ℝ) * (a.val : ℝ)) = ζ ^ r.val := fun r => by
        simp only [ζ, e1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [this]
      exact sum_zmod_eq_range (fun k => ζ ^ k)
    rw [hsum]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((a.val : ℝ) / (P : ℝ) : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ hpi (by simpa [mul_assoc, mul_comm, mul_left_comm] using hk)
      have h3 : (a.val : ℝ) / (P : ℝ) = (k : ℝ) := by exact_mod_cast h2
      have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
      have h4 : (a.val : ℝ) = (k : ℝ) * (P : ℝ) := (div_eq_iff hPposR.ne').mp h3
      have h5 : (a.val : ℤ) = k * (P : ℤ) := by exact_mod_cast h4
      have hlo : (0 : ℤ) < a.val := by exact_mod_cast haval_pos
      have hhi : (a.val : ℤ) < P := by exact_mod_cast haval_lt
      have hcases : k = 0 ∨ 1 ≤ k ∨ k ≤ -1 := by omega
      rcases hcases with rfl | hk1 | hk1 <;> nlinarith
    have hζP : ζ ^ P = 1 := by
      simp only [ζ, e1, ← Complex.exp_nat_mul]
      have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
      rw [show (P : ℂ) * (2 * ↑Real.pi * Complex.I * (((a.val : ℝ) / (P : ℝ) : ℝ) : ℂ)) =
          (a.val : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hPne]]
      exact Complex.exp_nat_mul_two_pi_mul_I a.val
    rw [geom_sum_eq hζ1, hζP, sub_self, zero_div]

private lemma sum_e1_int_range (P : ℕ) [NeZero P] (t : ℤ) :
    ∑ a ∈ range P, e1 P ((a : ℝ) * (t : ℝ)) = if (P : ℤ) ∣ t then (P : ℂ) else 0 := by
  let z : ZMod P := (t : ZMod P)
  have hz : ∀ a : ZMod P, e1 P ((a.val : ℝ) * (t : ℝ)) = e1 P ((a.val : ℝ) * (z.val : ℝ)) := by
    intro a
    have hmod : (z.val : ℤ) ≡ t [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [z]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hk' : (t : ℝ) - (z.val : ℝ) = (k : ℝ) * (P : ℝ) := by
      exact_mod_cast (by linarith : t - (z.val : ℤ) = k * P)
    refine e1_mod_int P _ _ ((a.val : ℤ) * k) ?_
    push_cast; linear_combination (a.val : ℝ) * hk'
  rw [← sum_zmod_eq_range (P := P) (fun a => e1 P ((a : ℝ) * (t : ℝ))),
    sum_congr rfl (fun a _ => hz a), sum_e1_zmod]
  congr 1; simp [z, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma sum_e1_sub_zmod (P : ℕ) [NeZero P] (x y : ZMod P) :
    ∑ r : ZMod P, e1 P ((r.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) =
      if x = y then (P : ℂ) else 0 := by
  have h : ∀ r : ZMod P, e1 P ((r.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) =
      e1 P ((r.val : ℝ) * ((x - y).val : ℝ)) := by
    intro r
    have hmod : ((x - y).val : ℤ) ≡ (x.val : ℤ) - (y.val : ℤ) [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hk' : ((x.val : ℝ) - (y.val : ℝ)) - ((x - y).val : ℝ) = (k : ℝ) * (P : ℝ) := by
      exact_mod_cast (by linarith : (x.val : ℤ) - (y.val : ℤ) - ((x - y).val : ℤ) = k * P)
    refine e1_mod_int P _ _ ((r.val : ℤ) * k) ?_
    push_cast; linear_combination (r.val : ℝ) * hk'
  simp_rw [h]; rw [sum_e1_zmod]; simp [sub_eq_zero]

private noncomputable def dft2 (P : ℕ) [NeZero P] (f : ZMod P × ZMod P → ℂ) (r : ZMod P × ZMod P) : ℂ :=
  ∑ x : ZMod P × ZMod P, f x * e1 P ((r.1.val : ℝ) * (x.1.val : ℝ) + (r.2.val : ℝ) * (x.2.val : ℝ))

private lemma dft2_eq_sum_range (P : ℕ) [NeZero P] (f : ℕ × ℕ → ℝ) (r : ZMod P × ZMod P) :
    dft2 P (fun x => (f (x.1.val, x.2.val) : ℂ)) r =
      ∑ a ∈ range P, ∑ b ∈ range P,
        (f (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * a + r.2.val * b : ℕ) : ℂ) / P)) := by
  simp only [dft2, Fintype.sum_prod_type]
  trans ∑ x : ZMod P, ∑ b ∈ range P,
      (f (x.val, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * x.val + r.2.val * b : ℕ) : ℂ) / P))
  · refine sum_congr rfl fun x _ => ?_
    rw [← sum_zmod_eq_range (P := P) (fun b => (f (x.val, b) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * x.val + r.2.val * b : ℕ) : ℂ) / P)))]
    refine sum_congr rfl fun y _ => ?_
    simp only [e1]; congr 2; push_cast; ring
  · exact sum_zmod_eq_range (P := P) (fun a => ∑ b ∈ range P,
      (f (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * a + r.2.val * b : ℕ) : ℂ) / P)))

private lemma parseval_zmod2 (P : ℕ) [NeZero P] (f : ZMod P × ZMod P → ℂ) :
    ∑ r : ZMod P × ZMod P, ‖dft2 P f r‖ ^ 2 = (P : ℝ) ^ 2 * ∑ x : ZMod P × ZMod P, ‖f x‖ ^ 2 := by
  have hC : (∑ r : ZMod P × ZMod P, ((‖dft2 P f r‖ ^ 2 : ℝ) : ℂ)) =
      ((P : ℂ) ^ 2) * ∑ x : ZMod P × ZMod P, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm, dft2, star_sum, star_mul', sum_mul, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    trans ∑ y : ZMod P × ZMod P, f x * star (f y) *
        (∑ r : ZMod P × ZMod P, e1 P ((r.1.val : ℝ) * ((x.1.val : ℝ) - (y.1.val : ℝ)) +
          (r.2.val : ℝ) * ((x.2.val : ℝ) - (y.2.val : ℝ))))
    · refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have he : e1 P ((r.1.val : ℝ) * (x.1.val : ℝ) + (r.2.val : ℝ) * (x.2.val : ℝ)) *
          star (e1 P ((r.1.val : ℝ) * (y.1.val : ℝ) + (r.2.val : ℝ) * (y.2.val : ℝ))) =
          e1 P ((r.1.val : ℝ) * ((x.1.val : ℝ) - (y.1.val : ℝ)) +
            (r.2.val : ℝ) * ((x.2.val : ℝ) - (y.2.val : ℝ))) := by
        rw [← e1_sub]; congr 1; ring
      rw [← he]; ring
    · have horth : ∀ y : ZMod P × ZMod P,
          ∑ r : ZMod P × ZMod P, e1 P ((r.1.val : ℝ) * ((x.1.val : ℝ) - (y.1.val : ℝ)) +
            (r.2.val : ℝ) * ((x.2.val : ℝ) - (y.2.val : ℝ))) =
          if x = y then (P : ℂ) ^ 2 else 0 := by
        intro y
        simp_rw [e1_add, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_e1_sub_zmod]
        by_cases h : x = y
        · subst h; simp [sq]
        · rw [if_neg h]
          by_cases h1 : x.1 = y.1
          · have h2 : x.2 ≠ y.2 := fun h2 => h (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
      simp_rw [horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]; ring
  exact_mod_cast hC

private lemma dft2_inv_dft2 (P : ℕ) [NeZero P] (g : ZMod P × ZMod P → ℂ) :
    let h : ZMod P × ZMod P → ℂ := fun x =>
      (1 / (P : ℂ) ^ 2) * ∑ r : ZMod P × ZMod P,
        g r * e1 P (-((r.1.val : ℝ) * (x.1.val : ℝ) + (r.2.val : ℝ) * (x.2.val : ℝ)))
    ∀ r : ZMod P × ZMod P, dft2 P h r = g r := by
  intro h r
  simp only [dft2, h, mul_assoc, ← mul_sum]
  have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos P).ne'
  simp_rw [sum_mul]; rw [sum_comm]
  trans (1 / (P : ℂ) ^ 2) * ∑ s : ZMod P × ZMod P, g s *
      (∑ x : ZMod P × ZMod P, e1 P (((r.1.val : ℝ) - (s.1.val : ℝ)) * (x.1.val : ℝ) +
        ((r.2.val : ℝ) - (s.2.val : ℝ)) * (x.2.val : ℝ)))
  · congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have : e1 P (-((s.1.val : ℝ) * (x.1.val : ℝ) + (s.2.val : ℝ) * (x.2.val : ℝ))) *
        e1 P ((r.1.val : ℝ) * (x.1.val : ℝ) + (r.2.val : ℝ) * (x.2.val : ℝ)) =
        e1 P (((r.1.val : ℝ) - (s.1.val : ℝ)) * (x.1.val : ℝ) +
          ((r.2.val : ℝ) - (s.2.val : ℝ)) * (x.2.val : ℝ)) := by
      rw [← e1_add]; congr 1; ring
    rw [← this]; ring
  · have horth : ∀ s : ZMod P × ZMod P,
        ∑ x : ZMod P × ZMod P, e1 P (((r.1.val : ℝ) - (s.1.val : ℝ)) * (x.1.val : ℝ) +
          ((r.2.val : ℝ) - (s.2.val : ℝ)) * (x.2.val : ℝ)) =
        if r = s then (P : ℂ) ^ 2 else 0 := by
      intro s
      simp_rw [show ∀ x : ZMod P × ZMod P,
          ((r.1.val : ℝ) - (s.1.val : ℝ)) * (x.1.val : ℝ) + ((r.2.val : ℝ) - (s.2.val : ℝ)) * (x.2.val : ℝ) =
          (x.1.val : ℝ) * ((r.1.val : ℝ) - (s.1.val : ℝ)) + (x.2.val : ℝ) * ((r.2.val : ℝ) - (s.2.val : ℝ))
          from fun _ => by ring]
      simp_rw [e1_add, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_e1_sub_zmod]
      by_cases heq : r = s
      · subst heq; simp [sq]
      · rw [if_neg heq]
        by_cases h1 : r.1 = s.1
        · have h2 : r.2 ≠ s.2 := fun h2 => heq (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
    simp_rw [horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    field_simp [hPne]

/-! ### 3. Primitive vectors `primCard` and Ramanujan sums -/

private def primCard (q : ℕ) [NeZero q] : ℕ :=
  ((univ : Finset (ZMod q × ZMod q)).filter fun u => Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1).card

private lemma moebius_sum_divisors (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then 1 else 0 := by
  have heq := congr_fun (congr_arg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at heq
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at heq
  have hrew : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d))) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    refine sum_congr rfl fun d hd => ?_
    have hdq := (Nat.mem_divisors.mp hd).1
    have hpos : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (Nat.pos_of_dvd_of_pos hdq (by omega))).ne'
    simp [ArithmeticFunction.zeta_apply, hpos]
  rw [hrew] at heq
  exact heq

private lemma moebius_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ',
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime]
    · rw [ArithmeticFunction.moebius_apply_prime (hS a (mem_insert_self a S)),
        ih (fun p hp => hS p (mem_insert_of_mem hp))]
    · exact Nat.Coprime.prod_right fun p hp =>
        ((Nat.coprime_primes (hS a (mem_insert_self a S)) (hS p (mem_insert_of_mem hp))).mpr
          (fun h => ha (h ▸ hp)))

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha]
    have hap : a.Prime := hS a (mem_insert_self a S)
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hap (hSp p hp)).mpr (fun h => ha (h ▸ hp))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hap.squarefree, ih hSp⟩

private lemma sum_moebius_div_sq (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have h1 : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ q.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
    symm
    refine sum_subset (filter_subset _ _) fun d hd hnd => ?_
    have hns : ¬ Squarefree d := fun hs => hnd (mem_filter.mpr ⟨hd, hs⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  rw [h1]
  have h2 : ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) =
      ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (-(1 / (p : ℝ) ^ 2)) := by
    rw [show (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
        ∏ p ∈ q.primeFactors, (-(1 / (p : ℝ) ^ 2) + 1) from prod_congr rfl fun _ _ => by ring,
      prod_add]
    refine sum_congr rfl fun S _ => by simp
  rw [h2]
  refine sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_powerset]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 (by omega)
  · intro S hS
    rw [mem_powerset] at hS
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (prod_dvd_prod_of_subset _ _ _ hS)
      (Nat.prod_primeFactors_dvd q), by omega⟩,
      squarefree_prod_primes S (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro S hS
    rw [mem_powerset] at hS
    exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))
  · intro d hd
    have hsf := (mem_filter.mp hd).2
    have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
    conv_lhs => rw [hd_eq]
    rw [moebius_prod_primes d.primeFactors hpr]
    rw [prod_neg, show (∏ p ∈ d.primeFactors, (1 / (p : ℝ) ^ 2)) = 1 / ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) ^ 2 by
      simp [Nat.cast_prod, prod_pow]]
    push_cast; ring

private lemma primCard_eq_prod (q : ℕ) (hq : 1 ≤ q) :
    letI : NeZero q := ⟨by omega⟩
    (primCard q : ℝ) = (q : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  letI : NeZero q := ⟨by omega⟩
  have hcnt : (primCard q : ℤ) = ∑ d ∈ q.divisors, ArithmeticFunction.moebius d * (((q / d) ^ 2 : ℕ) : ℤ) := by
    have h1 : (primCard q : ℤ) =
        ∑ u : ZMod q × ZMod q,
          if Nat.gcd (Nat.gcd u.1.val u.2.val) q = 1 then (1 : ℤ) else 0 := by
      simp [primCard, sum_boole]
    rw [h1]
    trans ∑ u : ZMod q × ZMod q, ∑ d ∈ q.divisors,
        if d ∣ u.1.val ∧ d ∣ u.2.val then ArithmeticFunction.moebius d else 0
    · refine sum_congr rfl fun u _ => ?_
      have hgpos : 1 ≤ Nat.gcd (Nat.gcd u.1.val u.2.val) q :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      rw [← moebius_sum_divisors _ hgpos, ← sum_filter]
      congr 1; ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨hd, _⟩; exact ⟨⟨hd.2, by omega⟩, hd.1⟩
      · rintro ⟨⟨hdq, _⟩, hdu⟩; exact ⟨⟨hdu, hdq⟩, by omega⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_d : ((univ : Finset (ZMod q)).filter fun x => d ∣ x.val).card = q / d := by
        have hinj : Function.Injective (fun k : Fin (q / d) => ((k.1 * d : ℕ) : ZMod q)) := by
          intro a b hab
          have hlt1 : a.1 * d < q := by
            have := Nat.mul_lt_mul_of_pos_right a.2 hdpos; rwa [Nat.div_mul_cancel hdq] at this
          have hlt2 : b.1 * d < q := by
            have := Nat.mul_lt_mul_of_pos_right b.2 hdpos; rwa [Nat.div_mul_cancel hdq] at this
          have hval := congr_arg ZMod.val hab
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hdpos hval)
        have hset : ((univ : Finset (ZMod q)).filter fun x => d ∣ x.val) =
            univ.image (fun k : Fin (q / d) => ((k.1 * d : ℕ) : ZMod q)) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · rintro ⟨k, hk⟩
            have hklt : k < q / d := by
              have hxlt : x.val < q := ZMod.val_lt x
              rw [hk, mul_comm] at hxlt
              rw [mul_comm] at hxlt
              exact Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_div_cancel' hdq])
            exact ⟨⟨k, hklt⟩, by rw [mul_comm, ← hk, ZMod.natCast_zmod_val]⟩
          · rintro ⟨k, rfl⟩
            have hlt : k.1 * d < q := by
              have := Nat.mul_lt_mul_of_pos_right k.2 hdpos; rwa [Nat.div_mul_cancel hdq] at this
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_left d k.1
        rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hpair : ((univ : Finset (ZMod q × ZMod q)).filter fun u => d ∣ u.1.val ∧ d ∣ u.2.val) =
          (((univ : Finset (ZMod q)).filter fun x => d ∣ x.val) ×ˢ
            ((univ : Finset (ZMod q)).filter fun x => d ∣ x.val)) := by ext u; simp
      rw [hpair, card_product, hcard_d, sq]
  have hcast : (primCard q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (((q / d) ^ 2 : ℕ) : ℝ) := by
    have := congr_arg (fun z : ℤ => (z : ℝ)) hcnt
    rw [Int.cast_natCast, Int.cast_sum] at this
    rw [this]; refine sum_congr rfl fun d _ => ?_
    rw [Int.cast_mul, Int.cast_natCast]
  rw [hcast, ← sum_moebius_div_sq q hq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdq (by omega)).ne'
  rw [Nat.cast_pow, Nat.cast_div hdq hdne]; ring

private lemma primCard_ge (q : ℕ) (hq : 1 ≤ q) :
    letI : NeZero q := ⟨by omega⟩
    q ^ 2 ≤ 2 * primCard q := by
  letI : NeZero q := ⟨by omega⟩
  have hmul := primCard_eq_prod q hq
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    let S := q.primeFactors.filter (fun p => 5 ≤ p)
    have hsum_tail : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 / 6 := by
      have hsub : S ⊆ (Icc 2 (q + 2)).image (fun k => 2 * k + 1) := by
        intro p hp
        have hp' := mem_filter.mp hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
        have hp5 : 5 ≤ p := hp'.2
        have hpodd : p % 2 = 1 := by
          rcases hprime.eq_two_or_odd with rfl | ho
          · omega
          · exact ho
        have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp'.1)
        exact mem_image.mpr ⟨p / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have h1 : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤
          ∑ k ∈ Icc 2 (q + 2), (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
        calc ∑ p ∈ S, (1 / (p : ℝ) ^ 2)
            ≤ ∑ p ∈ (Icc 2 (q + 2)).image (fun k : ℕ => 2 * k + 1), (1 / (p : ℝ) ^ 2) :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Icc 2 (q + 2), (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
              rw [sum_image (f := fun p : ℕ => 1 / (p : ℝ) ^ 2) (fun a _ b _ hab => by omega)]
      have h2 : ∑ k ∈ Icc 2 (q + 2), (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
          ∑ k ∈ Ico 2 (q + 3), (1 / (2 * ((2 * k - 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) := by
        have heq_set : Icc 2 (q + 2) = Ico 2 (q + 3) := by ext k; simp; omega
        rw [heq_set]
        refine sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
        have hpos1 : (0 : ℝ) < (2 * k - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
        have hpos2 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
        have hdiff : ((2 * k + 1 : ℕ) : ℝ) - ((2 * k - 1 : ℕ) : ℝ) = 2 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; ring
        have hmul_le : ((2 * k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith
        have hrew : 1 / (2 * ((2 * k - 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) =
            1 / (((2 * k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']; linarith
        rw [hrew]; exact one_div_le_one_div_of_le (by positivity) hmul_le
      have htele : ∀ n : ℕ, 2 ≤ n →
          ∑ k ∈ Ico 2 n, (1 / (2 * ((2 * k - 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) =
          1 / 6 - 1 / (2 * ((2 * n - 1 : ℕ) : ℝ)) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp; norm_num
        | succ n hn ih =>
          rw [sum_Ico_succ_top (by omega : 2 ≤ n), ih]
          have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          rw [this]; ring
      have h3 := htele (q + 3) (by omega)
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((2 * (q + 3) - 1 : ℕ) : ℝ)) by positivity]
    have hbernoulli : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ T, 0 ≤ f x ∧ f x ≤ 1) →
        1 - ∑ x ∈ T, f x ≤ ∏ x ∈ T, (1 - f x) := by
      intro T f hf
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [sum_insert ha, prod_insert ha]
        have ha01 := hf a (mem_insert_self a T)
        have hih := ih (fun x hx => hf x (mem_insert_of_mem hx))
        have hsum_nn : 0 ≤ ∑ x ∈ T, f x := sum_nonneg fun x hx => (hf x (mem_insert_of_mem hx)).1
        nlinarith
    have htail : (5 / 6 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
      have hb := hbernoulli S (fun p => 1 / (p : ℝ) ^ 2) (fun p hp => by
        have hp5 : 5 ≤ p := (mem_filter.mp hp).2
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        nlinarith)
      linarith
    have hsplit : ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) =
        (∏ p ∈ q.primeFactors.filter (fun p => p < 5), (1 - 1 / (p : ℝ) ^ 2)) *
        (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) := by
      rw [← prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 5)]
      congr 2; ext p; simp [S, not_lt]
    rw [hsplit]
    have hsmall : (2 / 3 : ℝ) ≤ ∏ p ∈ q.primeFactors.filter (fun p => p < 5), (1 - 1 / (p : ℝ) ^ 2) := by
      have hsub : q.primeFactors.filter (fun p => p < 5) ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp
        have hp' := mem_filter.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hp'.1
        have hp2 := hprime.two_le; have hp5 := hp'.2
        have hcases : p = 2 ∨ p = 3 := by
          have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exfalso; norm_num at hprime
        rcases hcases with rfl | rfl <;> simp
      have hge : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ) ^ 2) ≤
          ∏ p ∈ q.primeFactors.filter (fun p => p < 5), (1 - 1 / (p : ℝ) ^ 2) := by
        have : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ) ^ 2) =
            (∏ p ∈ q.primeFactors.filter (fun p => p < 5), (1 - 1 / (p : ℝ) ^ 2)) *
            (∏ p ∈ ({2, 3} : Finset ℕ) \ (q.primeFactors.filter (fun p => p < 5)), (1 - 1 / (p : ℝ) ^ 2)) := by
          rw [mul_comm, prod_sdiff hsub]
        rw [this]
        have h1 : 0 ≤ ∏ p ∈ q.primeFactors.filter (fun p => p < 5), (1 - 1 / (p : ℝ) ^ 2) :=
          prod_nonneg fun p hp => by
            have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
            have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
            have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith
        have h2 : ∏ p ∈ ({2, 3} : Finset ℕ) \ (q.primeFactors.filter (fun p => p < 5)), (1 - 1 / (p : ℝ) ^ 2) ≤ 1 :=
          prod_le_one (fun p hp => by
            have hp23 : p ∈ ({2, 3} : Finset ℕ) := (mem_sdiff.mp hp).1
            simp only [mem_insert, mem_singleton] at hp23
            rcases hp23 with rfl | rfl <;> norm_num)
            (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity])
        nlinarith
      have h23 : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ) ^ 2) = 2 / 3 := by norm_num
      linarith
    nlinarith
  have hreal : (q : ℝ) ^ 2 ≤ 2 * (primCard q : ℝ) := by
    rw [hmul]; nlinarith [sq_nonneg (q : ℝ)]
  exact_mod_cast hreal

private lemma primCard_pos (q : ℕ) (hq : 1 ≤ q) :
    letI : NeZero q := ⟨by omega⟩
    0 < primCard q := by
  letI : NeZero q := ⟨by omega⟩
  have h := primCard_ge q hq
  have : 0 < q ^ 2 := by positivity
  omega

private lemma ramanujan_sum_prim (q : ℕ) (hq : 1 ≤ q) (x : ℕ × ℕ)
    (hx : ∀ p ≤ q, p.Prime → ¬(p ∣ x.1 ∧ p ∣ x.2)) :
    (∑ a ∈ range q, ∑ b ∈ range q,
      if Nat.gcd (Nat.gcd a b) q = 1 then e1 q (-((a : ℝ) * (x.1 : ℝ) + (b : ℝ) * (x.2 : ℝ))) else 0) =
      (ArithmeticFunction.moebius q : ℂ) := by
  letI : NeZero q := ⟨by omega⟩
  trans ∑ a ∈ range q, ∑ b ∈ range q, ∑ d ∈ q.divisors,
      if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) *
        e1 q (-((a : ℝ) * (x.1 : ℝ) + (b : ℝ) * (x.2 : ℝ))) else 0
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have hgpos : 1 ≤ Nat.gcd (Nat.gcd a b) q := Nat.gcd_pos_of_pos_right _ (by omega)
    have hm : (if Nat.gcd (Nat.gcd a b) q = 1 then (1 : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd (Nat.gcd a b) q).divisors, (ArithmeticFunction.moebius d : ℂ) := by
      exact_mod_cast (moebius_sum_divisors _ hgpos).symm
    calc (if Nat.gcd (Nat.gcd a b) q = 1 then e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) else 0)
        = (if Nat.gcd (Nat.gcd a b) q = 1 then (1 : ℂ) else 0) * e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) := by
          split_ifs <;> simp
      _ = (∑ d ∈ (Nat.gcd (Nat.gcd a b) q).divisors, (ArithmeticFunction.moebius d : ℂ)) *
            e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) := by rw [hm]
      _ = ∑ d ∈ (Nat.gcd (Nat.gcd a b) q).divisors,
            (ArithmeticFunction.moebius d : ℂ) * e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) := sum_mul _ _ _
      _ = ∑ d ∈ q.divisors, if d ∣ a ∧ d ∣ b then
            (ArithmeticFunction.moebius d : ℂ) * e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) else 0 := by
          rw [← sum_filter]; congr 1; ext d
          simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨hd, _⟩; exact ⟨⟨hd.2, by omega⟩, hd.1⟩
          · rintro ⟨⟨hdq, _⟩, hdab⟩; exact ⟨⟨hdab, hdq⟩, by omega⟩
  · have hswap : (∑ a ∈ range q, ∑ b ∈ range q, ∑ d ∈ q.divisors,
        if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) *
          e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) else 0) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (∑ a ∈ range q, if d ∣ a then e1 q (-((a : ℝ) * x.1)) else 0) *
          (∑ b ∈ range q, if d ∣ b then e1 q (-((b : ℝ) * x.2)) else 0) := by
      conv_lhs => arg 2; ext a; rw [sum_comm]
      rw [sum_comm (s := range q) (t := q.divisors)]
      refine sum_congr rfl fun d _ => ?_
      have hfac : (∑ a ∈ range q, ∑ b ∈ range q,
          if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) *
            e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) else 0) =
          (ArithmeticFunction.moebius d : ℂ) *
            ((∑ a ∈ range q, if d ∣ a then e1 q (-((a : ℝ) * x.1)) else 0) *
             (∑ b ∈ range q, if d ∣ b then e1 q (-((b : ℝ) * x.2)) else 0)) := by
        rw [sum_mul]; simp_rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        by_cases hda : d ∣ a
        · simp only [if_pos hda, true_and]
          refine sum_congr rfl fun b _ => ?_
          by_cases hdb : d ∣ b
          · rw [if_pos hdb, if_pos ⟨hda, hdb⟩]
            have : -((a : ℝ) * x.1 + (b : ℝ) * x.2) = -((a : ℝ) * x.1) + -((b : ℝ) * x.2) := by ring
            rw [this, e1_add, mul_comm (ArithmeticFunction.moebius d : ℂ), mul_assoc]
          · simp [hdb]
        · simp [hda]
      rw [hfac, mul_assoc]
    rw [hswap]
    have hinner : ∀ (d : ℕ) (hd : d ∈ q.divisors) (y : ℕ),
        (∑ a ∈ range q, if d ∣ a then e1 q (-((a : ℝ) * (y : ℝ))) else 0) =
          if (q / d) ∣ y then ((q / d : ℕ) : ℂ) else 0 := by
      intro d hd y
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
      have hq'pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hdpos
      letI : NeZero (q / d) := ⟨hq'pos.ne'⟩
      rw [← sum_filter]
      have hbij : ∑ a ∈ (range q).filter (d ∣ ·), e1 q (-((a : ℝ) * (y : ℝ))) =
          ∑ k ∈ range (q / d), e1 (q / d) ((k : ℝ) * ((-(y : ℤ) : ℤ) : ℝ)) := by
        refine sum_nbij' (fun a => a / d) (fun k => k * d) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          have ⟨halt, hda⟩ := mem_filter.mp ha
          rw [mem_range] at halt ⊢
          have hmul : a / d * d < q / d * d := by
            rw [Nat.div_mul_cancel hda, Nat.div_mul_cancel hdq]; exact halt
          exact Nat.lt_of_mul_lt_mul_right hmul
        · intro k hk
          rw [mem_range] at hk
          refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_left d k⟩
          have := Nat.mul_lt_mul_of_pos_right hk hdpos; rwa [Nat.div_mul_cancel hdq] at this
        · intro a ha; exact Nat.div_mul_cancel (mem_filter.mp ha).2
        · intro k _; exact Nat.mul_div_cancel k hdpos
        · intro a ha
          have hda := (mem_filter.mp ha).2
          have hqeq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hdq).symm
          have haeq : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hda).symm
          have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
          simp only [e1]; congr 2
          apply Complex.ofReal_inj.mpr
          rw [haeq, hqeq]; push_cast; field_simp [hdne]
      rw [hbij, sum_e1_int_range (q / d) (-(y : ℤ))]
      congr 1; simp only [dvd_neg]
      exact propext Int.natCast_dvd_natCast
    have hterm : ∀ d ∈ q.divisors,
        (ArithmeticFunction.moebius d : ℂ) *
          (∑ a ∈ range q, if d ∣ a then e1 q (-((a : ℝ) * x.1)) else 0) *
          (∑ b ∈ range q, if d ∣ b then e1 q (-((b : ℝ) * x.2)) else 0) =
        if d = q then (ArithmeticFunction.moebius q : ℂ) else 0 := by
      intro d hd
      rw [hinner d hd x.1, hinner d hd x.2]
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
      have hqd_le : q / d ≤ q := Nat.div_le_self q d
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hdpos
      by_cases heq : d = q
      · subst heq; simp [Nat.div_self hdpos, one_dvd]
      · rw [if_neg heq]
        have hgt : 1 < q / d := by
          by_contra hle; push Not at hle
          have h1 : q / d = 1 := by omega
          have := Nat.div_mul_cancel hdq; rw [h1, one_mul] at this; exact heq this
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : q / d ≠ 1)
        have hple : p ≤ q := le_trans (Nat.le_of_dvd hqd_pos hpd) hqd_le
        have hnot : ¬((q / d) ∣ x.1 ∧ (q / d) ∣ x.2) := fun ⟨h1, h2⟩ =>
          hx p hple hp ⟨dvd_trans hpd h1, dvd_trans hpd h2⟩
        by_cases h1 : (q / d) ∣ x.1
        · have h2 : ¬(q / d) ∣ x.2 := fun h2 => hnot ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    rw [sum_congr rfl hterm, sum_ite_eq' q.divisors q (fun _ => (ArithmeticFunction.moebius q : ℂ)),
      if_pos (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩)]

/-! ### 4. Exact 1D Fejér kernel identity and bounds -/

private noncomputable def fejerG (P K : ℕ) (z : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ j ∈ range K, e1 P ((j : ℝ) * z)‖ ^ 2

private lemma fejerG_nonneg (P K : ℕ) (z : ℝ) : 0 ≤ fejerG P K z := by
  unfold fejerG; positivity

private lemma fejerG_eq_sum (P K : ℕ) (hK : 1 ≤ K) (z : ℝ) :
    (fejerG P K z : ℂ) =
      ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
        ((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * z) := by
  have hnorm : ((‖∑ j ∈ range K, e1 P ((j : ℝ) * z)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range K, ∑ l ∈ range K, e1 P ((((j : ℤ) - (l : ℤ)) : ℝ) * z) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      star_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← e1_sub]; congr 1; push_cast; ring
  have hfeq : (fejerG P K z : ℂ) =
      (1 / (K : ℂ)) * ∑ j ∈ range K, ∑ l ∈ range K, e1 P ((((j : ℤ) - (l : ℤ)) : ℝ) * z) := by
    simp only [fejerG, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, hnorm]
  rw [hfeq, mul_sum]
  conv_lhs => arg 2; ext j; rw [mul_sum]
  have hcnt : ∀ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
      (((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u).card : ℝ) =
        (K : ℝ) - |(u : ℝ)| := by
    intro u hu
    have ⟨hlo, hhi⟩ := mem_Icc.mp hu
    have hnat : ((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u).card =
        K - u.natAbs := by
      by_cases hu0 : 0 ≤ u
      · have heq : ((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u) =
            (range (K - u.natAbs)).image (fun l => (l + u.natAbs, l)) := by
          ext ⟨j, l⟩; simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hl⟩, hdiff⟩; exact ⟨l, by omega, by omega, rfl⟩
          · rintro ⟨l', hl', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_range]
      · have heq : ((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u) =
            (range (K - u.natAbs)).image (fun j => (j, j + u.natAbs)) := by
          ext ⟨j, l⟩; simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hl⟩, hdiff⟩; exact ⟨j, by omega, rfl, by omega⟩
          · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_range]
    rw [hnat, Nat.cast_sub (by omega : u.natAbs ≤ K)]
    congr 1
    have := congr_arg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs u)
    simpa [Int.cast_abs] using this
  have hgroup : (∑ j ∈ range K, ∑ l ∈ range K, (1 / (K : ℂ)) * e1 P ((((j : ℤ) - (l : ℤ)) : ℝ) * z)) =
      ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
        (1 / (K : ℂ)) * ((((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u).card : ℂ) *
          e1 P ((u : ℝ) * z)) := by
    rw [← sum_product']
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Icc (-(K - 1 : ℤ)) (K - 1 : ℤ))]
    · refine sum_congr rfl fun u _ => ?_
      have hterm_eq : ∀ p ∈ (range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = u),
          (1 / (K : ℂ)) * e1 P ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * z) =
          (1 / (K : ℂ)) * e1 P ((u : ℝ) * z) := fun p hp => by
        have := (mem_filter.mp hp).2
        rw [show ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = (u : ℝ) by exact_mod_cast this]
      rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]; ring
    · intro p hp
      have ⟨h1, h2⟩ := mem_product.mp hp; rw [mem_range] at h1 h2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hgroup]
  refine sum_congr rfl fun u hu => ?_
  have hc := hcnt u hu
  have hcC : (((range K ×ˢ range K).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = u).card : ℂ) =
      (((K : ℝ) - |(u : ℝ)| : ℝ) : ℂ) := by exact_mod_cast hc
  rw [hcC, ← mul_assoc]; congr 1
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  push_cast; field_simp [hKc]

private lemma norm_exp_I_sub_one_eq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · push_cast; ring
    · push_cast; simp
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * ((-(θ / 2) : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hfac, hsin, norm_mul, norm_mul, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (θ / 2)
  rw [h1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma fejerG_eq_sin (P K : ℕ) (hP : 1 ≤ P) (hK : 1 ≤ K) (z : ℝ)
    (hz : ∀ k : ℤ, z ≠ (k : ℝ) * (P : ℝ)) :
    fejerG P K z = (1 / (K : ℝ)) * (Real.sin (Real.pi * (K : ℝ) * z / P) /
      Real.sin (Real.pi * z / P)) ^ 2 := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  let ζ : ℂ := e1 P z
  have hsum : ∑ j ∈ range K, e1 P ((j : ℝ) * z) = ∑ j ∈ range K, ζ ^ j :=
    sum_congr rfl fun j _ => by simp only [ζ, e1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ1 : ζ ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((z / (P : ℝ) : ℝ) : ℂ) = (k : ℂ) :=
      mul_left_cancel₀ hpi (by simpa [mul_assoc, mul_comm, mul_left_comm] using hk)
    have h3 : z / (P : ℝ) = (k : ℝ) := by exact_mod_cast h2
    exact hz k ((div_eq_iff hPpos.ne').mp h3)
  rw [fejerG, hsum, geom_sum_eq hζ1, norm_div]
  have hn1 : ‖ζ ^ K - 1‖ = 2 * |Real.sin (Real.pi * (K : ℝ) * z / P)| := by
    have : ζ ^ K = Complex.exp (Complex.I * ((2 * Real.pi * (K : ℝ) * z / P : ℝ) : ℂ)) := by
      simp only [ζ, e1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, norm_exp_I_sub_one_eq]; congr 2; ring
  have hn2 : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * z / P)| := by
    have : ζ = Complex.exp (Complex.I * ((2 * Real.pi * z / P : ℝ) : ℂ)) := by
      simp only [ζ, e1]; congr 1; push_cast; ring
    rw [this, norm_exp_I_sub_one_eq]; congr 2; ring
  rw [hn1, hn2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_pow, sq_abs, sq_abs, ← div_pow]

private lemma fejerG_lower (P K : ℕ) (hP : 1 ≤ P) (hK : 1 ≤ K) (z : ℝ)
    (hz : |z| ≤ (P : ℝ) / (4 * (K : ℝ))) :
    (4 / Real.pi ^ 2) * (K : ℝ) ≤ fejerG P K z := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : (4 / Real.pi ^ 2 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.two_le_pi]
  by_cases h0 : z = 0
  · subst h0
    simp only [fejerG, mul_zero, e1_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    have : (1 / (K : ℝ)) * (K : ℝ) ^ 2 = (K : ℝ) := by field_simp [hKpos.ne']
    rw [this]; nlinarith
  · have hno : ∀ k : ℤ, z ≠ (k : ℝ) * (P : ℝ) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; exact h0 hk
      · have hkab : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hPz : (P : ℝ) ≤ |z| := by rw [hk, abs_mul, abs_of_pos hPpos]; nlinarith
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hlt : (P : ℝ) / (4 * (K : ℝ)) < (P : ℝ) := div_lt_self hPpos (by linarith)
        linarith
    rw [fejerG_eq_sin P K hP hK z hno]
    have hθ1 : |Real.pi * (K : ℝ) * z / P| ≤ Real.pi / 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hKpos, abs_of_pos hPpos]
      calc Real.pi * (K : ℝ) * |z| / P ≤ Real.pi * (K : ℝ) * (P / (4 * K)) / P := by gcongr
        _ = Real.pi / 4 := by field_simp [hKpos.ne', hPpos.ne']
    have hsin_lb : (2 / Real.pi) * |Real.pi * (K : ℝ) * z / P| ≤ |Real.sin (Real.pi * (K : ℝ) * z / P)| := by
      set u := Real.pi * (K : ℝ) * z / P
      by_cases hu : 0 ≤ u
      · have hu' : u ≤ Real.pi / 2 := by linarith [abs_of_nonneg hu ▸ hθ1]
        rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith))]
        exact Real.mul_le_sin hu hu'
      · push Not at hu
        have hu' : -u ≤ Real.pi / 2 := by linarith [abs_of_neg hu ▸ hθ1]
        have hneg := Real.mul_le_sin (x := -u) (by linarith) hu'
        rw [Real.sin_neg] at hneg
        rw [abs_of_neg hu, abs_of_neg (by
          have : 0 < Real.sin (-u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith)]
        exact hneg
    have hsin_ub : |Real.sin (Real.pi * z / P)| ≤ |Real.pi * z / P| := Real.abs_sin_le_abs
    have hpos_d : 0 < |Real.sin (Real.pi * z / P)| := by
      rw [abs_pos]
      have hbd : |Real.pi * z / P| ≤ Real.pi / 4 := by
        rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hPpos]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have : |z| ≤ (P : ℝ) / 4 := le_trans hz (div_le_div_of_nonneg_left hPpos.le (by positivity) (by linarith))
        calc Real.pi * |z| / P ≤ Real.pi * (P / 4) / P := by gcongr
          _ = Real.pi / 4 := by field_simp [hPpos.ne']
      intro hs
      set v := Real.pi * z / P
      by_cases hv : 0 ≤ v
      · have hvpos : 0 < v := lt_of_le_of_ne hv fun hv0 => h0 (by
          have h1 : Real.pi * z = 0 := by
            rcases div_eq_zero_iff.mp hv0.symm with h | h <;> [exact h; linarith]
          exact (mul_eq_zero.mp h1).resolve_left hpi.ne')
        linarith [Real.sin_pos_of_pos_of_lt_pi hvpos (by linarith [abs_of_nonneg hv ▸ hbd])]
      · push Not at hv
        have : 0 < Real.sin (-v) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_of_neg hv ▸ hbd])
        rw [Real.sin_neg] at this; linarith
    have hratio : (2 / Real.pi) * (K : ℝ) ≤ |Real.sin (Real.pi * (K : ℝ) * z / P)| / |Real.sin (Real.pi * z / P)| := by
      calc (2 / Real.pi) * (K : ℝ)
          = ((2 / Real.pi) * |Real.pi * (K : ℝ) * z / P|) / |Real.pi * z / P| := by
            have hne : |Real.pi * z / P| ≠ 0 := by positivity
            have : |Real.pi * (K : ℝ) * z / P| = (K : ℝ) * |Real.pi * z / P| := by
              rw [show Real.pi * (K : ℝ) * z / P = (K : ℝ) * (Real.pi * z / P) by ring,
                abs_mul, abs_of_pos hKpos]
            rw [this]; field_simp [hne]
        _ ≤ |Real.sin (Real.pi * (K : ℝ) * z / P)| / |Real.pi * z / P| := by gcongr
        _ ≤ |Real.sin (Real.pi * (K : ℝ) * z / P)| / |Real.sin (Real.pi * z / P)| := by gcongr
    have hsq : ((2 / Real.pi) * (K : ℝ)) ^ 2 ≤
        (Real.sin (Real.pi * (K : ℝ) * z / P) / Real.sin (Real.pi * z / P)) ^ 2 := by
      rw [← sq_abs (Real.sin _ / Real.sin _), abs_div]
      exact pow_le_pow_left₀ (by positivity) hratio 2
    calc (4 / Real.pi ^ 2) * (K : ℝ) = (1 / (K : ℝ)) * ((2 / Real.pi) * (K : ℝ)) ^ 2 := by
          field_simp [hKpos.ne']; ring
      _ ≤ (1 / (K : ℝ)) * (Real.sin (Real.pi * (K : ℝ) * z / P) / Real.sin (Real.pi * z / P)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma fejerG_upper (P K : ℕ) (hP : 1 ≤ P) (hK : 1 ≤ K) (z : ℝ)
    (hz0 : 0 < |z|) (hz : |z| ≤ (P : ℝ) / 2) :
    fejerG P K z ≤ (P : ℝ) ^ 2 / (4 * (K : ℝ) * z ^ 2) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hno : ∀ k : ℤ, z ≠ (k : ℝ) * (P : ℝ) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; simp [hk] at hz0
    · have hkab : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have : (P : ℝ) ≤ |z| := by rw [hk, abs_mul, abs_of_pos hPpos]; nlinarith
      linarith
  rw [fejerG_eq_sin P K hP hK z hno]
  have hθ : |Real.pi * z / P| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hPpos]
    calc Real.pi * |z| / P ≤ Real.pi * (P / 2) / P := by gcongr
      _ = Real.pi / 2 := by field_simp [hPpos.ne']
  have hsin_lb : 2 * |z| / P ≤ |Real.sin (Real.pi * z / P)| := by
    set u := Real.pi * z / P
    have hl : (2 / Real.pi) * |u| ≤ |Real.sin u| := by
      by_cases hu : 0 ≤ u
      · have hu' : u ≤ Real.pi / 2 := by linarith [abs_of_nonneg hu ▸ hθ]
        rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith))]
        exact Real.mul_le_sin hu hu'
      · push Not at hu
        have hu' : -u ≤ Real.pi / 2 := by linarith [abs_of_neg hu ▸ hθ]
        have hneg := Real.mul_le_sin (x := -u) (by linarith) hu'
        rw [abs_of_neg hu, abs_of_neg (by
          have : 0 < Real.sin (-u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith)]
        rwa [Real.sin_neg] at hneg
    calc 2 * |z| / P = (2 / Real.pi) * |Real.pi * z / P| := by
          rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hPpos]; field_simp [hpi.ne']
      _ ≤ |Real.sin (Real.pi * z / P)| := hl
  have hsin_ub : |Real.sin (Real.pi * (K : ℝ) * z / P)| ≤ 1 := Real.abs_sin_le_one _
  have hsq : (Real.sin (Real.pi * (K : ℝ) * z / P) / Real.sin (Real.pi * z / P)) ^ 2 ≤
      ((P : ℝ) / (2 * |z|)) ^ 2 := by
    rw [← sq_abs (Real.sin _ / Real.sin _), abs_div]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc |Real.sin (Real.pi * (K : ℝ) * z / P)| / |Real.sin (Real.pi * z / P)|
        ≤ 1 / |Real.sin (Real.pi * z / P)| := by gcongr
      _ ≤ 1 / (2 * |z| / P) := one_div_le_one_div_of_le (by positivity) hsin_lb
      _ = P / (2 * |z|) := by field_simp [hPpos.ne', hz0.ne']
  calc (1 / (K : ℝ)) * (Real.sin (Real.pi * (K : ℝ) * z / P) / Real.sin (Real.pi * z / P)) ^ 2
      ≤ (1 / (K : ℝ)) * ((P : ℝ) / (2 * |z|)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (P : ℝ) ^ 2 / (4 * (K : ℝ) * z ^ 2) := by
        rw [div_pow, mul_pow, sq_abs]; field_simp [hKpos.ne', (show z ≠ 0 from by intro h; simp [h] at hz0)]; ring

private lemma fejerG_l2_le (P K : ℕ) [NeZero P] (hK : 1 ≤ K) (hKP : 2 * K ≤ P) :
    ∑ z : ZMod P, (fejerG P K (z.val : ℝ) / (P : ℝ)) ^ 2 ≤ (2 * (K : ℝ)) / (P : ℝ) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  let w : ZMod P → ℂ := fun u =>
    if u.val < K then ((1 - (u.val : ℝ) / (K : ℝ) : ℝ) : ℂ)
    else if P - K < u.val then ((1 - ((P - u.val : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ)
    else 0
  have hG_eq : ∀ z : ZMod P, (fejerG P K (z.val : ℝ) : ℂ) =
      ∑ u : ZMod P, w u * e1 P ((u.val : ℝ) * (z.val : ℝ)) := by
    intro z
    rw [fejerG_eq_sum P K hK (z.val : ℝ)]
    have hsplit : Icc (-(K - 1 : ℤ)) (K - 1 : ℤ) =
        Icc (0 : ℤ) (K - 1 : ℤ) ∪ Ico (-(K - 1 : ℤ)) 0 := by
      ext u; simp; omega
    have hdisj : Disjoint (Icc (0 : ℤ) (K - 1 : ℤ)) (Ico (-(K - 1 : ℤ)) 0) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    let S1 := (univ : Finset (ZMod P)).filter (fun u => u.val < K)
    let S2 := (univ : Finset (ZMod P)).filter (fun u => P - K < u.val)
    have hdisjS : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hpart1 : (∑ u ∈ Icc (0 : ℤ) (K - 1 : ℤ),
          ((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * z.val)) =
        ∑ u ∈ S1, w u * e1 P ((u.val : ℝ) * z.val) := by
      refine sum_nbij' (fun u : ℤ => (u : ZMod P)) (fun u : ZMod P => (u.val : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [mem_Icc] at hu
        have hltK : u.toNat < K := (Int.toNat_lt hu.1).mpr (by omega)
        have hlt : u.toNat < P := lt_of_lt_of_le hltK (by omega)
        have hcast : (u : ZMod P) = (u.toNat : ZMod P) := by
          have : u = (u.toNat : ℤ) := (Int.toNat_of_nonneg hu.1).symm
          conv_lhs => rw [this]
          exact Int.cast_natCast u.toNat
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact hltK
      · intro u hu; have := (mem_filter.mp hu).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u hu; simp only [mem_Icc] at hu
        have hltK : u.toNat < K := (Int.toNat_lt hu.1).mpr (by omega)
        have hlt : u.toNat < P := lt_of_lt_of_le hltK (by omega)
        have hcast : (u : ZMod P) = (u.toNat : ZMod P) := by
          have : u = (u.toNat : ℤ) := (Int.toNat_of_nonneg hu.1).symm
          conv_lhs => rw [this]
          exact Int.cast_natCast u.toNat
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact Int.toNat_of_nonneg hu.1
      · intro u _; simp
      · intro u hu; simp only [mem_Icc] at hu
        have hltK : u.toNat < K := (Int.toNat_lt hu.1).mpr (by omega)
        have hlt : u.toNat < P := lt_of_lt_of_le hltK (by omega)
        have hcast : (u : ZMod P) = (u.toNat : ZMod P) := by
          have : u = (u.toNat : ℤ) := (Int.toNat_of_nonneg hu.1).symm
          conv_lhs => rw [this]
          exact Int.cast_natCast u.toNat
        have hv : (u : ZMod P).val = u.toNat := by
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
        have hvalr : (((u : ZMod P).val : ℕ) : ℝ) = (u : ℝ) := by
          rw [hv]; exact_mod_cast Int.toNat_of_nonneg hu.1
        simp only [w, hv, if_pos hltK, abs_of_nonneg hu0]
        rw [← hv, hvalr]
    have hpart2 : (∑ u ∈ Ico (-(K - 1 : ℤ)) 0,
          ((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * z.val)) =
        ∑ u ∈ S2, w u * e1 P ((u.val : ℝ) * z.val) := by
      refine sum_nbij' (fun u : ℤ => (u : ZMod P)) (fun u : ZMod P => (u.val : ℤ) - P) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [mem_Ico] at hu
        have hpos : (u + P).toNat < P := by omega
        have hv : (u : ZMod P).val = (u + P).toNat := by
          rw [show (u : ZMod P) = ((u + P).toNat : ZMod P) by
            have : u = ((u + P).toNat : ℤ) - P := by omega
            rw [this]; simp, ZMod.val_natCast, Nat.mod_eq_of_lt hpos]
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · intro u hu; have := (mem_filter.mp hu).2; have := ZMod.val_lt u; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u hu; simp only [mem_Ico] at hu
        have hpos : (u + P).toNat < P := by omega
        have hv : (u : ZMod P).val = (u + P).toNat := by
          rw [show (u : ZMod P) = ((u + P).toNat : ZMod P) by
            have : u = ((u + P).toNat : ℤ) - P := by omega
            rw [this]; simp, ZMod.val_natCast, Nat.mod_eq_of_lt hpos]
        omega
      · intro u _; simp
      · intro u hu; simp only [mem_Ico] at hu
        have hpos : (u + P).toNat < P := by omega
        have hv : (u : ZMod P).val = (u + P).toNat := by
          rw [show (u : ZMod P) = ((u + P).toNat : ZMod P) by
            have : u = ((u + P).toNat : ℤ) - P := by omega
            rw [this]; simp, ZMod.val_natCast, Nat.mod_eq_of_lt hpos]
        have hlt1 : ¬(u : ZMod P).val < K := by omega
        have hlt2 : P - K < (u : ZMod P).val := by omega
        have hu_neg : (u : ℝ) < 0 := by exact_mod_cast hu.2
        have hsub : ((P - (u : ZMod P).val : ℕ) : ℝ) = -(u : ℝ) := by
          have : ((P - (u : ZMod P).val : ℕ) : ℤ) = -u := by omega
          exact_mod_cast this
        simp only [w, if_neg hlt1, if_pos hlt2, abs_of_neg hu_neg, hsub]
        congr 1
        refine e1_mod_int P _ _ (-(z.val : ℤ)) ?_
        have : ((u : ZMod P).val : ℝ) = (u : ℝ) + (P : ℝ) := by
          have : ((u : ZMod P).val : ℤ) = u + P := by omega
          exact_mod_cast this
        rw [this]; push_cast; ring
    rw [hpart1, hpart2, ← sum_union hdisjS]
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, not_or] at hu
    simp [w, hu.1, hu.2]
  have h1d : ∑ z : ZMod P, (fejerG P K (z.val : ℝ)) ^ 2 = (P : ℝ) * ∑ u : ZMod P, ‖w u‖ ^ 2 := by
    have hC : (∑ z : ZMod P, (((fejerG P K (z.val : ℝ)) ^ 2 : ℝ) : ℂ)) =
        (P : ℂ) * ∑ u : ZMod P, ((‖w u‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := fun x => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hl : ∀ z : ZMod P, (((fejerG P K (z.val : ℝ)) ^ 2 : ℝ) : ℂ) =
          (fejerG P K (z.val : ℝ) : ℂ) * star (fejerG P K (z.val : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]
      simp_rw [hl, hG_eq, star_sum, star_mul', sum_mul, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext u; rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      trans ∑ v : ZMod P, w u * star (w v) *
          (∑ z : ZMod P, e1 P ((z.val : ℝ) * ((u.val : ℝ) - (v.val : ℝ))))
      · refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        have he : e1 P ((u.val : ℝ) * (z.val : ℝ)) * star (e1 P ((v.val : ℝ) * (z.val : ℝ))) =
            e1 P ((z.val : ℝ) * ((u.val : ℝ) - (v.val : ℝ))) := by
          rw [← e1_sub]; congr 1; ring
        rw [← he]; ring
      · simp_rw [sum_e1_sub_zmod, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, hnorm]; ring
    exact_mod_cast hC
  have hw_le : ∑ u : ZMod P, ‖w u‖ ^ 2 ≤ 2 * (K : ℝ) := by
    have hpt : ∀ u : ZMod P, ‖w u‖ ^ 2 ≤ (if u.val < K then (1 : ℝ) else 0) +
        (if P - K < u.val then (1 : ℝ) else 0) := by
      intro u; simp only [w]
      by_cases h1 : u.val < K
      · rw [if_pos h1, if_pos h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hnn : 0 ≤ (u.val : ℝ) / (K : ℝ) := by positivity
        have hle1 : (u.val : ℝ) / (K : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr h1.le
        have h2nn : 0 ≤ if P - K < u.val then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith
      · rw [if_neg h1, if_neg h1, zero_add]
        by_cases h2 : P - K < u.val
        · rw [if_pos h2, if_pos h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hnn : 0 ≤ ((P - u.val : ℕ) : ℝ) / (K : ℝ) := by positivity
          have hle1 : ((P - u.val : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact Nat.cast_le.mpr (by have := ZMod.val_lt u; omega)
          nlinarith
        · rw [if_neg h2, if_neg h2]; norm_num
    calc ∑ u : ZMod P, ‖w u‖ ^ 2
        ≤ ∑ u : ZMod P, ((if u.val < K then (1 : ℝ) else 0) + (if P - K < u.val then (1 : ℝ) else 0)) :=
          sum_le_sum fun u _ => hpt u
      _ = ((univ.filter fun u : ZMod P => u.val < K).card : ℝ) +
          ((univ.filter fun u : ZMod P => P - K < u.val).card : ℝ) := by
          rw [sum_add_distrib, sum_boole, sum_boole]
      _ ≤ (K : ℝ) + (K : ℝ) := by
          have hc1 : (univ.filter fun u : ZMod P => u.val < K).card ≤ K := by
            have hsub : (univ.filter fun u : ZMod P => u.val < K).image ZMod.val ⊆ range K := by
              intro a ha; obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
              exact mem_range.mpr (mem_filter.mp hu).2
            calc (univ.filter fun u : ZMod P => u.val < K).card
                = ((univ.filter fun u : ZMod P => u.val < K).image ZMod.val).card :=
                  (card_image_of_injective _ (fun a b h => ZMod.val_injective P h)).symm
              _ ≤ (range K).card := card_le_card hsub
              _ = K := card_range K
          have hc2 : (univ.filter fun u : ZMod P => P - K < u.val).card ≤ K := by
            have hsub : (univ.filter fun u : ZMod P => P - K < u.val).image ZMod.val ⊆ Ioo (P - K) P := by
              intro a ha; obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
              exact mem_Ioo.mpr ⟨(mem_filter.mp hu).2, ZMod.val_lt u⟩
            calc (univ.filter fun u : ZMod P => P - K < u.val).card
                = ((univ.filter fun u : ZMod P => P - K < u.val).image ZMod.val).card :=
                  (card_image_of_injective _ (fun a b h => ZMod.val_injective P h)).symm
              _ ≤ (Ioo (P - K) P).card := card_le_card hsub
              _ ≤ K := by simp; omega
          exact add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)
      _ = 2 * (K : ℝ) := by ring
  calc ∑ z : ZMod P, (fejerG P K (z.val : ℝ) / (P : ℝ)) ^ 2
      = (1 / (P : ℝ) ^ 2) * ∑ z : ZMod P, (fejerG P K (z.val : ℝ)) ^ 2 := by
        simp_rw [div_pow, ← sum_div]; ring
    _ = (1 / (P : ℝ) ^ 2) * ((P : ℝ) * ∑ u : ZMod P, ‖w u‖ ^ 2) := by rw [h1d]
    _ = (1 / (P : ℝ)) * ∑ u : ZMod P, ‖w u‖ ^ 2 := by field_simp [hPpos.ne']
    _ ≤ (1 / (P : ℝ)) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ = 2 * (K : ℝ) / (P : ℝ) := by ring

private lemma sum_inv_pow4_tail (M N : ℕ) (hM : 1 ≤ M) :
    ∑ t ∈ Icc (M + 1) N, (1 / (t : ℝ) ^ 4) ≤ 1 / (3 * (M : ℝ) ^ 3) := by
  have hterm : ∀ t ∈ Icc (M + 1) N,
      (1 / (t : ℝ) ^ 4) ≤ (1 / 3 : ℝ) * (1 / ((t - 1 : ℕ) : ℝ) ^ 3 - 1 / (t : ℝ) ^ 3) := by
    intro t ht
    have ht2 : 2 ≤ t := by have := (mem_Icc.mp ht).1; omega
    have htm1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have hpos1 : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have hpos2 : (0 : ℝ) < (t : ℝ) := by positivity
    rw [htm1]
    have hrew : (1 / 3 : ℝ) * (1 / ((t : ℝ) - 1) ^ 3 - 1 / (t : ℝ) ^ 3) - 1 / (t : ℝ) ^ 4 =
        (6 * (t : ℝ) ^ 2 - 8 * (t : ℝ) + 3) / (3 * ((t : ℝ) - 1) ^ 3 * (t : ℝ) ^ 4) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    have hnum : 0 ≤ 6 * (t : ℝ) ^ 2 - 8 * (t : ℝ) + 3 := by nlinarith
    linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 3 * ((t : ℝ) - 1) ^ 3 * (t : ℝ) ^ 4)]
  have htele : ∀ n : ℕ, M ≤ n →
      ∑ t ∈ Icc (M + 1) n, (1 / ((t - 1 : ℕ) : ℝ) ^ 3 - 1 / (t : ℝ) ^ 3) =
      1 / (M : ℝ) ^ 3 - 1 / (n : ℝ) ^ 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have : Icc (M + 1) (n + 1) = insert (n + 1) (Icc (M + 1) n) := by ext t; simp; omega
      rw [this, sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel]; ring
  by_cases hMN : M ≤ N
  · calc ∑ t ∈ Icc (M + 1) N, (1 / (t : ℝ) ^ 4)
        ≤ (1 / 3 : ℝ) * ∑ t ∈ Icc (M + 1) N, (1 / ((t - 1 : ℕ) : ℝ) ^ 3 - 1 / (t : ℝ) ^ 3) := by
          rw [mul_sum]; exact sum_le_sum hterm
      _ = (1 / 3 : ℝ) * (1 / (M : ℝ) ^ 3 - 1 / (N : ℝ) ^ 3) := by rw [htele N hMN]
      _ ≤ (1 / 3 : ℝ) * (1 / (M : ℝ) ^ 3) := by
          gcongr; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 3 by positivity]
      _ = 1 / (3 * (M : ℝ) ^ 3) := by ring
  · have : Icc (M + 1) N = ∅ := by ext t; simp; omega
    rw [this, sum_empty]; positivity

private lemma fejerG_tail_l2_le (P K M : ℕ) [NeZero P] (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMR : (P : ℝ) / (2 * Real.sqrt (Real.sqrt (K : ℝ))) ≤ (M : ℝ)) :
    ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => M < min z.val (P - z.val)),
      (fejerG P K (z.val : ℝ) / (P : ℝ)) ^ 2 ≤
      1 / (3 * (P : ℝ) * (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hqKpos : 0 < Real.sqrt (Real.sqrt (K : ℝ)) := by positivity
  let S := (univ : Finset (ZMod P)).filter (fun z => M < min z.val (P - z.val))
  have hpt : ∀ z ∈ S,
      (fejerG P K (z.val : ℝ) / (P : ℝ)) ^ 2 ≤
      (P : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2 * ((min z.val (P - z.val) : ℕ) : ℝ) ^ 4) := by
    intro z hz
    have hlt := (mem_filter.mp hz).2
    have hzv : z.val < P := ZMod.val_lt z
    set d := min z.val (P - z.val)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd_le : (d : ℝ) ≤ (P : ℝ) / 2 := by
      have : (2 : ℝ) * d ≤ P := by exact_mod_cast (by omega : 2 * d ≤ P)
      linarith
    have hG_eq : fejerG P K (z.val : ℝ) = fejerG P K (d : ℝ) := by
      by_cases h : z.val ≤ P - z.val
      · simp [d, min_eq_left h]
      · rw [show d = P - z.val from min_eq_right (le_of_not_ge h)]
        have he1 : ∀ j : ℕ, e1 P ((j : ℝ) * ((P - z.val : ℕ) : ℝ)) =
            star (e1 P ((j : ℝ) * (z.val : ℝ))) := by
          intro j; rw [← e1_neg]; refine e1_mod_int P _ _ (j : ℤ) ?_
          rw [Nat.cast_sub hzv.le]; push_cast; ring
        simp only [fejerG, he1, ← star_sum, norm_star]
    rw [hG_eq]
    have hub := fejerG_upper P K (NeZero.pos P) hK (d : ℝ) (by rwa [abs_of_pos hd_pos])
      (by rwa [abs_of_pos hd_pos])
    have h1 : fejerG P K (d : ℝ) / (P : ℝ) ≤ (P : ℝ) / (4 * (K : ℝ) * (d : ℝ) ^ 2) := by
      calc fejerG P K (d : ℝ) / (P : ℝ)
          ≤ ((P : ℝ) ^ 2 / (4 * (K : ℝ) * (d : ℝ) ^ 2)) / (P : ℝ) := by gcongr
        _ = (P : ℝ) / (4 * (K : ℝ) * (d : ℝ) ^ 2) := by field_simp [hPpos.ne', hKpos.ne', hd_pos.ne']
    calc (fejerG P K (d : ℝ) / (P : ℝ)) ^ 2
        ≤ ((P : ℝ) / (4 * (K : ℝ) * (d : ℝ) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by have := fejerG_nonneg P K (d : ℝ); positivity) h1 2
      _ = (P : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2 * (d : ℝ) ^ 4) := by ring
  have htwo : ∑ z ∈ S, (1 / ((min z.val (P - z.val) : ℕ) : ℝ) ^ 4) ≤
      2 * ∑ t ∈ Icc (M + 1) (P / 2), (1 / (t : ℝ) ^ 4) := by
    rw [← sum_filter_add_sum_filter_not S (fun z => z.val ≤ P - z.val), two_mul]
    refine add_le_add ?_ ?_
    · have hsub : (S.filter fun z => z.val ≤ P - z.val).image ZMod.val ⊆ Icc (M + 1) (P / 2) := by
        intro t ht; obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
        have ⟨hzS, hle⟩ := mem_filter.mp hz
        have := (mem_filter.mp hzS).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : ∑ z ∈ S.filter (fun z => z.val ≤ P - z.val), (1 / ((min z.val (P - z.val) : ℕ) : ℝ) ^ 4) =
          ∑ t ∈ (S.filter fun z => z.val ≤ P - z.val).image ZMod.val, (1 / (t : ℝ) ^ 4) := by
        rw [sum_image (fun a _ b _ h => ZMod.val_injective P h)]
        exact sum_congr rfl fun z hz => by rw [min_eq_left (mem_filter.mp hz).2]
      rw [heq]; exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    · have hsub : (S.filter fun z => ¬z.val ≤ P - z.val).image (fun z => P - z.val) ⊆ Icc (M + 1) (P / 2) := by
        intro t ht; obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
        have ⟨hzS, hlt⟩ := mem_filter.mp hz
        have := (mem_filter.mp hzS).2; have := ZMod.val_lt z; exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun z : ZMod P => P - z.val) (S.filter fun z => ¬z.val ≤ P - z.val) := by
        intro a _ b _ hab
        have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
        exact ZMod.val_injective P (by have := congr_arg (fun n => n) hab; dsimp at this; omega)
      have heq : ∑ z ∈ S.filter (fun z => ¬z.val ≤ P - z.val), (1 / ((min z.val (P - z.val) : ℕ) : ℝ) ^ 4) =
          ∑ t ∈ (S.filter fun z => ¬z.val ≤ P - z.val).image (fun z => P - z.val), (1 / (t : ℝ) ^ 4) := by
        rw [sum_image hinj]
        exact sum_congr rfl fun z hz => by rw [min_eq_right (le_of_not_ge (mem_filter.mp hz).2)]
      rw [heq]; exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  calc ∑ z ∈ S, (fejerG P K (z.val : ℝ) / (P : ℝ)) ^ 2
      ≤ ((P : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * ∑ z ∈ S, (1 / ((min z.val (P - z.val) : ℕ) : ℝ) ^ 4) := by
        rw [mul_sum]; refine sum_le_sum fun z hz => ?_
        have := hpt z hz; simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    _ ≤ ((P : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * (2 * ∑ t ∈ Icc (M + 1) (P / 2), (1 / (t : ℝ) ^ 4)) := by
        gcongr
    _ ≤ ((P : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * (2 / (3 * (M : ℝ) ^ 3)) := by
        have := sum_inv_pow4_tail M (P / 2) hM
        have : 2 * ∑ t ∈ Icc (M + 1) (P / 2), (1 / (t : ℝ) ^ 4) ≤ 2 / (3 * (M : ℝ) ^ 3) := by
          calc 2 * ∑ t ∈ Icc (M + 1) (P / 2), (1 / (t : ℝ) ^ 4)
              ≤ 2 * (1 / (3 * (M : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left this (by norm_num)
            _ = 2 / (3 * (M : ℝ) ^ 3) := by ring
        gcongr
    _ = (P : ℝ) ^ 2 / (24 * (K : ℝ) ^ 2 * (M : ℝ) ^ 3) := by ring
    _ ≤ 1 / (3 * (P : ℝ) * (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) := by
        have hM3 : (P : ℝ) ^ 3 / (8 * (Real.sqrt (Real.sqrt (K : ℝ))) ^ 3) ≤ (M : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hMR 3
          simpa [div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] using this
        have hq4 : (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 = (K : ℝ) := by
          calc (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4
              = ((Real.sqrt (Real.sqrt (K : ℝ))) ^ 2) ^ 2 := by ring
            _ = (Real.sqrt (K : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = (K : ℝ) := Real.sq_sqrt hKpos.le
        have hden : 3 * (P : ℝ) * (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ)) * (P : ℝ) ^ 2 ≤
            24 * (K : ℝ) ^ 2 * (M : ℝ) ^ 3 := by
          have h1 : 24 * (K : ℝ) ^ 2 * ((P : ℝ) ^ 3 / (8 * (Real.sqrt (Real.sqrt (K : ℝ))) ^ 3)) ≤
              24 * (K : ℝ) ^ 2 * (M : ℝ) ^ 3 := by gcongr
          have h2 : 24 * (K : ℝ) ^ 2 * ((P : ℝ) ^ 3 / (8 * (Real.sqrt (Real.sqrt (K : ℝ))) ^ 3)) =
              3 * (P : ℝ) ^ 3 * (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ)) := by
            have hne : Real.sqrt (Real.sqrt (K : ℝ)) ≠ 0 := hqKpos.ne'
            field_simp [hne]; nlinarith [hq4]
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-! ### 5. Major-arc uniqueness and cardinality -/

private lemma round_shift_bounds (a P q : ℕ) (hq : 1 ≤ q) :
    |(a : ℝ) * P / q - (⌊((a : ℝ) * P / q) + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
  have h1 : (⌊((a : ℝ) * P / q) + 1 / 2⌋ : ℝ) ≤ (a : ℝ) * P / q + 1 / 2 := Int.floor_le _
  have h2 : (a : ℝ) * P / q + 1 / 2 < (⌊((a : ℝ) * P / q) + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma maj_pair_inj {P Q K : ℕ} [NeZero P] (hK : 1 ≤ K) (hsep : 4 * K * Q ^ 2 < P)
    {q₁ q₂ a₁ b₁ a₂ b₂ : ℕ} {u₁ v₁ u₂ v₂ : ℤ}
    (hq₁ : 1 ≤ q₁ ∧ q₁ ≤ Q) (hq₂ : 1 ≤ q₂ ∧ q₂ ≤ Q)
    (ha₁ : a₁ < q₁) (hb₁ : b₁ < q₁) (ha₂ : a₂ < q₂) (hb₂ : b₂ < q₂)
    (hg₁ : Nat.gcd (Nat.gcd a₁ b₁) q₁ = 1) (hg₂ : Nat.gcd (Nat.gcd a₂ b₂) q₂ = 1)
    (hu₁ : |u₁| < K) (hv₁ : |v₁| < K) (hu₂ : |u₂| < K) (hv₂ : |v₂| < K)
    (heq1 : (((⌊(a₁ : ℝ) * P / q₁ + 1 / 2⌋ + u₁ : ℤ) : ZMod P)) =
            (((⌊(a₂ : ℝ) * P / q₂ + 1 / 2⌋ + u₂ : ℤ) : ZMod P)))
    (heq2 : (((⌊(b₁ : ℝ) * P / q₁ + 1 / 2⌋ + v₁ : ℤ) : ZMod P)) =
            (((⌊(b₂ : ℝ) * P / q₂ + 1 / 2⌋ + v₂ : ℤ) : ZMod P))) :
    q₁ = q₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hq₁p : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂p : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hcoord : ∀ (x₁ x₂ : ℕ) (w₁ w₂ : ℤ), x₁ < q₁ → x₂ < q₂ → |w₁| < K → |w₂| < K →
      (((⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ + w₁ : ℤ) : ZMod P)) =
      (((⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ + w₂ : ℤ) : ZMod P)) →
      x₁ * q₂ = x₂ * q₁ ∧ w₁ = w₂ := by
    intro x₁ x₂ w₁ w₂ hx₁ hx₂ hw₁ hw₂ heq
    have hmod : (⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ + w₁) ≡
        (⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ + w₂) [ZMOD P] :=
      (ZMod.intCast_eq_intCast_iff _ _ P).mp heq
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hδ₁ := round_shift_bounds x₁ P q₁ hq₁.1
    have hδ₂ := round_shift_bounds x₂ P q₂ hq₂.1
    have hreal : ((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂) * (P : ℝ) =
        ((w₂ : ℝ) - (w₁ : ℝ) + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋) -
          ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)) * (q₁ : ℝ) * (q₂ : ℝ) := by
      have ht' : (⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ : ℝ) + w₁ =
          (⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ : ℝ) + w₂ - (t : ℝ) * P := by
        exact_mod_cast (by linarith : ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ + w₁ =
          ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ + w₂ - t * P)
      set δ₁ : ℝ := (x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋
      set δ₂ : ℝ := (x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋
      have h1 : (⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ : ℝ) = (x₁ : ℝ) * P / q₁ - δ₁ := by simp only [δ₁]; ring
      have h2 : (⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ : ℝ) = (x₂ : ℝ) * P / q₂ - δ₂ := by simp only [δ₂]; ring
      rw [h1, h2] at ht'
      have hmul := congr_arg (· * ((q₁ : ℝ) * q₂)) ht'
      have hq1ne := hq₁p.ne'; have hq2ne := hq₂p.ne'
      field_simp [hq1ne, hq2ne] at hmul
      linarith
    have hrhs_lt : |((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂)| * (P : ℝ) < (P : ℝ) := by
      have hw₁r : |(w₁ : ℝ)| ≤ (K : ℝ) - 1 := by exact_mod_cast (by omega : |w₁| ≤ (K : ℤ) - 1)
      have hw₂r : |(w₂ : ℝ)| ≤ (K : ℝ) - 1 := by exact_mod_cast (by omega : |w₂| ≤ (K : ℤ) - 1)
      have hfac : |(w₂ : ℝ) - (w₁ : ℝ) + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋) -
          ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)| ≤ 2 * (K : ℝ) := by
        have e1 := abs_sub ((w₂ : ℝ) - w₁ + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋))
          ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)
        have e2 := abs_add_le ((w₂ : ℝ) - w₁) ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋)
        have e3 := abs_sub (w₂ : ℝ) w₁
        linarith
      have hq12 : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h1 : (q₁ : ℝ) ≤ Q := by exact_mod_cast hq₁.2
        have h2 : (q₂ : ℝ) ≤ Q := by exact_mod_cast hq₂.2
        nlinarith
      have hsepR : 4 * (K : ℝ) * (Q : ℝ) ^ 2 < (P : ℝ) := by exact_mod_cast hsep
      have habs_eq : |((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂)| * (P : ℝ) =
          |(w₂ : ℝ) - (w₁ : ℝ) + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋) -
          ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)| * (q₁ : ℝ) * (q₂ : ℝ) := by
        calc |((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂)| * (P : ℝ)
            = |((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂) * (P : ℝ)| := by
              rw [abs_mul, abs_of_pos hPpos]
          _ = |((w₂ : ℝ) - w₁ + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋) -
                ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)) * q₁ * q₂| := by rw [hreal]
          _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hq₁p, abs_of_pos hq₂p]
      rw [habs_eq]
      calc |(w₂ : ℝ) - w₁ + ((x₁ : ℝ) * P / q₁ - ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋) -
              ((x₂ : ℝ) * P / q₂ - ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋)| * q₁ * q₂
          ≤ (2 * (K : ℝ)) * q₁ * q₂ := by
            have := mul_le_mul_of_nonneg_right hfac hq₁p.le
            exact mul_le_mul_of_nonneg_right this hq₂p.le
        _ = 2 * (K : ℝ) * (q₁ * q₂) := by ring
        _ ≤ 2 * (K : ℝ) * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq12 (by positivity)
        _ < 4 * (K : ℝ) * (Q : ℝ) ^ 2 := by
            have hK1 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
            have hQ1 : (0 : ℝ) < (Q : ℝ) ^ 2 := by
              have : 1 ≤ Q := le_trans hq₁.1 hq₁.2
              have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast this
              positivity
            nlinarith
        _ < (P : ℝ) := hsepR
    have hint0 : (x₁ : ℤ) * q₂ - (x₂ : ℤ) * q₁ + t * q₁ * q₂ = 0 := by
      have hlt1 : |((x₁ : ℝ) * q₂ - (x₂ : ℝ) * q₁ + (t : ℝ) * q₁ * q₂)| < 1 := by
        have := (mul_lt_iff_lt_one_left hPpos).mp hrhs_lt
        exact this
      have hlt1z : |(x₁ : ℤ) * q₂ - (x₂ : ℤ) * q₁ + t * q₁ * q₂| < 1 := by exact_mod_cast hlt1
      exact Int.abs_lt_one_iff.mp hlt1z
    have ht0 : t = 0 := by
      have h1 : (0 : ℤ) ≤ x₁ * q₂ ∧ (x₁ : ℤ) * q₂ < q₁ * q₂ :=
        ⟨by positivity, by exact_mod_cast Nat.mul_lt_mul_of_pos_right hx₁ (by omega : 0 < q₂)⟩
      have h2 : (0 : ℤ) ≤ x₂ * q₁ ∧ (x₂ : ℤ) * q₁ < q₁ * q₂ :=
        ⟨by positivity, by
          have := Nat.mul_lt_mul_of_pos_right hx₂ (by omega : 0 < q₁)
          rw [Nat.mul_comm q₂ q₁] at this; exact_mod_cast this⟩
      have hqp : (0 : ℤ) < (q₁ : ℤ) * q₂ :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t * q₁ * q₂ ≤ -(q₁ * q₂) := by
          have := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hqp.le
          linarith
        linarith
      · have : q₁ * q₂ ≤ t * q₁ * q₂ := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega) hqp.le
          linarith
        linarith
    subst ht0
    have hmul_eq : x₁ * q₂ = x₂ * q₁ := by exact_mod_cast (by linarith : (x₁ : ℤ) * q₂ = (x₂ : ℤ) * q₁)
    refine ⟨hmul_eq, ?_⟩
    have hdiv : (x₁ : ℝ) * P / q₁ = (x₂ : ℝ) * P / q₂ := by
      field_simp [hq₁p.ne', hq₂p.ne']
      have : (x₁ : ℝ) * q₂ = (x₂ : ℝ) * q₁ := by exact_mod_cast hmul_eq
      linarith
    have hfl : ⌊(x₁ : ℝ) * P / q₁ + 1 / 2⌋ = ⌊(x₂ : ℝ) * P / q₂ + 1 / 2⌋ := by rw [hdiv]
    omega
  obtain ⟨ha_eq, hu_eq⟩ := hcoord a₁ a₂ u₁ u₂ ha₁ ha₂ hu₁ hu₂ heq1
  obtain ⟨hb_eq, hv_eq⟩ := hcoord b₁ b₂ v₁ v₂ hb₁ hb₂ hv₁ hv₂ heq2
  have hdvd12 : q₁ ∣ q₂ := by
    have h1 : q₁ ∣ Nat.gcd a₁ b₁ * q₂ := by
      rw [← Nat.gcd_mul_right, ha_eq, hb_eq, Nat.gcd_mul_right]; exact dvd_mul_left q₁ _
    exact (Nat.coprime_comm.mp hg₁).dvd_of_dvd_mul_left h1
  have hdvd21 : q₂ ∣ q₁ := by
    have h1 : q₂ ∣ Nat.gcd a₂ b₂ * q₁ := by
      rw [← Nat.gcd_mul_right, ← ha_eq, ← hb_eq, Nat.gcd_mul_right]; exact dvd_mul_left q₂ _
    exact (Nat.coprime_comm.mp hg₂).dvd_of_dvd_mul_left h1
  have hqq : q₁ = q₂ := Nat.dvd_antisymm hdvd12 hdvd21
  subst hqq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) ha_eq,
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hb_eq, hu_eq, hv_eq⟩

open Classical in
private lemma maj_tight_card_le (P Q K₀ : ℕ) [NeZero P] (hK₀ : 1 ≤ K₀) :
    ((univ : Finset (ZMod P × ZMod P)).filter fun r : ZMod P × ZMod P =>
      ∃ q ∈ Icc 1 Q, ∃ a b : ℤ, Int.gcd (Int.gcd a b) q = 1 ∧
        |(q : ℤ) * r.1.val - a * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - b * P| ≤ K₀ * q).card ≤
      4 * Q ^ 3 * (2 * K₀ + 1) ^ 2 := by
  let S : Finset (ZMod P × ZMod P) := (Icc 1 Q).biUnion fun q =>
    ((range q ×ˢ range q) ×ˢ (Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1) ×ˢ Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1))).image
      fun t => ((((⌊(t.1.1 : ℝ) * P / q + 1 / 2⌋ + t.2.1 : ℤ) : ZMod P)),
                (((⌊(t.1.2 : ℝ) * P / q + 1 / 2⌋ + t.2.2 : ℤ) : ZMod P)))
  have hsub : ∀ r ∈ ((univ : Finset (ZMod P × ZMod P)).filter fun r : ZMod P × ZMod P =>
      ∃ q ∈ Icc 1 Q, ∃ a b : ℤ, Int.gcd (Int.gcd a b) q = 1 ∧
        |(q : ℤ) * r.1.val - a * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - b * P| ≤ K₀ * q), r ∈ S := by
    intro r hr
    have hr2 : ∃ q ∈ Icc 1 Q, ∃ a b : ℤ, Int.gcd (Int.gcd a b) q = 1 ∧
        |(q : ℤ) * r.1.val - a * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - b * P| ≤ K₀ * q :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hr |>.2
    obtain ⟨q, hq, a, b, _, ha, hb⟩ := hr2
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    refine mem_biUnion.mpr ⟨q, hq, ?_⟩
    let a' : ℕ := (a % (q : ℤ)).toNat
    let b' : ℕ := (b % (q : ℤ)).toNat
    have ha'_lt : a' < q := by
      have := Int.emod_nonneg a (by omega : (q : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < q); omega
    have hb'_lt : b' < q := by
      have := Int.emod_nonneg b (by omega : (q : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < q); omega
    have ha_div : a = (a' : ℤ) + (a / q) * q := by
      have h1 := Int.emod_add_mul_ediv a q
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (q : ℤ) ≠ 0))
      have ha'eq : (a' : ℤ) = a % (q : ℤ) := h2
      linarith
    have hb_div : b = (b' : ℤ) + (b / q) * q := by
      have h1 := Int.emod_add_mul_ediv b q
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg b (by omega : (q : ℤ) ≠ 0))
      have hb'eq : (b' : ℤ) = b % (q : ℤ) := h2
      linarith
    let u : ℤ := (r.1.val : ℤ) - (a / q) * P - ⌊(a' : ℝ) * P / q + 1 / 2⌋
    let v : ℤ := (r.2.val : ℤ) - (b / q) * P - ⌊(b' : ℝ) * P / q + 1 / 2⌋
    have hu_bd : |u| ≤ (K₀ : ℤ) + 1 := by
      have hδ := round_shift_bounds a' P q hq1
      have h1 : |(r.1.val : ℝ) - (a : ℝ) * P / q| ≤ K₀ := by
        have ha' : |(q : ℝ) * r.1.val - (a : ℝ) * P| ≤ (K₀ : ℝ) * q := by exact_mod_cast ha
        rw [show (r.1.val : ℝ) - (a : ℝ) * P / q = ((q : ℝ) * r.1.val - (a : ℝ) * P) / q by
          field_simp [hqp.ne'], abs_div, abs_of_pos hqp]
        exact (div_le_iff₀ hqp).mpr ha'
      have ha_r : (a : ℝ) * P / q = (a' : ℝ) * P / q + ((a / q : ℤ) : ℝ) * P := by
        have : (a : ℝ) = (a' : ℝ) + ((a / q : ℤ) : ℝ) * q := by exact_mod_cast ha_div
        rw [this]; field_simp [hqp.ne']
      have hu_r : |(u : ℝ)| ≤ (K₀ : ℝ) + 1 / 2 := by
        have : (u : ℝ) = ((r.1.val : ℝ) - (a : ℝ) * P / q) +
            ((a' : ℝ) * P / q - ⌊(a' : ℝ) * P / q + 1 / 2⌋) := by simp only [u]; push_cast; linarith
        rw [this]; linarith [abs_add_le ((r.1.val : ℝ) - (a : ℝ) * P / q)
          ((a' : ℝ) * P / q - ⌊(a' : ℝ) * P / q + 1 / 2⌋)]
      exact abs_le.mpr ⟨by exact_mod_cast (by linarith [(abs_le.mp hu_r).1] : -((K₀ : ℝ) + 1) ≤ u),
        by exact_mod_cast (by linarith [(abs_le.mp hu_r).2] : (u : ℝ) ≤ (K₀ : ℝ) + 1)⟩
    have hv_bd : |v| ≤ (K₀ : ℤ) + 1 := by
      have hδ := round_shift_bounds b' P q hq1
      have h1 : |(r.2.val : ℝ) - (b : ℝ) * P / q| ≤ K₀ := by
        have hb' : |(q : ℝ) * r.2.val - (b : ℝ) * P| ≤ (K₀ : ℝ) * q := by exact_mod_cast hb
        rw [show (r.2.val : ℝ) - (b : ℝ) * P / q = ((q : ℝ) * r.2.val - (b : ℝ) * P) / q by
          field_simp [hqp.ne'], abs_div, abs_of_pos hqp]
        exact (div_le_iff₀ hqp).mpr hb'
      have hb_r : (b : ℝ) * P / q = (b' : ℝ) * P / q + ((b / q : ℤ) : ℝ) * P := by
        have : (b : ℝ) = (b' : ℝ) + ((b / q : ℤ) : ℝ) * q := by exact_mod_cast hb_div
        rw [this]; field_simp [hqp.ne']
      have hv_r : |(v : ℝ)| ≤ (K₀ : ℝ) + 1 / 2 := by
        have : (v : ℝ) = ((r.2.val : ℝ) - (b : ℝ) * P / q) +
            ((b' : ℝ) * P / q - ⌊(b' : ℝ) * P / q + 1 / 2⌋) := by simp only [v]; push_cast; linarith
        rw [this]; linarith [abs_add_le ((r.2.val : ℝ) - (b : ℝ) * P / q)
          ((b' : ℝ) * P / q - ⌊(b' : ℝ) * P / q + 1 / 2⌋)]
      exact abs_le.mpr ⟨by exact_mod_cast (by linarith [(abs_le.mp hv_r).1] : -((K₀ : ℝ) + 1) ≤ v),
        by exact_mod_cast (by linarith [(abs_le.mp hv_r).2] : (v : ℝ) ≤ (K₀ : ℝ) + 1)⟩
    have ⟨hul, huh⟩ := abs_le.mp hu_bd
    have ⟨hvl, hvh⟩ := abs_le.mp hv_bd
    refine mem_image.mpr ⟨((a', b'), (u, v)), mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr ha'_lt, mem_range.mpr hb'_lt⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨by linarith, huh⟩, mem_Icc.mpr ⟨by linarith, hvh⟩⟩⟩, ?_⟩
    apply Prod.ext
    · have : ⌊(a' : ℝ) * P / q + 1 / 2⌋ + u = (r.1.val : ℤ) - (a / q) * P := by simp only [u]; ring
      change ((⌊(a' : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ZMod P) = r.1
      rw [this]; push_cast; simp
    · have : ⌊(b' : ℝ) * P / q + 1 / 2⌋ + v = (r.2.val : ℤ) - (b / q) * P := by simp only [v]; ring
      change ((⌊(b' : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ZMod P) = r.2
      rw [this]; push_cast; simp
  calc _ ≤ S.card := card_le_card hsub
    _ ≤ ∑ q ∈ Icc 1 Q,
          (((range q ×ˢ range q) ×ˢ (Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1) ×ˢ Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1))).image _).card :=
        card_biUnion_le
    _ ≤ ∑ q ∈ Icc 1 Q, q ^ 2 * (2 * K₀ + 3) ^ 2 := by
        refine sum_le_sum fun q _ => ?_
        calc _ ≤ ((range q ×ˢ range q) ×ˢ (Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1) ×ˢ Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1))).card :=
              card_image_le
          _ = q ^ 2 * (2 * K₀ + 3) ^ 2 := by
              rw [card_product, card_product, card_product, card_range, Int.card_Icc]
              have : (((K₀ : ℤ) + 1) + 1 - (-(K₀ : ℤ) - 1)).toNat = 2 * K₀ + 3 := by omega
              rw [this]; ring
    _ ≤ Q * (Q ^ 2 * (2 * K₀ + 3) ^ 2) := by
        calc ∑ q ∈ Icc 1 Q, q ^ 2 * (2 * K₀ + 3) ^ 2
            ≤ ∑ _q ∈ Icc 1 Q, Q ^ 2 * (2 * K₀ + 3) ^ 2 :=
              sum_le_sum fun q hq => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mem_Icc.mp hq).2 2)
          _ = Q * (Q ^ 2 * (2 * K₀ + 3) ^ 2) := by simp
    _ ≤ 4 * Q ^ 3 * (2 * K₀ + 1) ^ 2 := by
        have h1 : (2 * K₀ + 3) ^ 2 ≤ 4 * (2 * K₀ + 1) ^ 2 := by
          have : 2 * K₀ + 3 ≤ 2 * (2 * K₀ + 1) := by omega
          calc (2 * K₀ + 3) ^ 2 ≤ (2 * (2 * K₀ + 1)) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 4 * (2 * K₀ + 1) ^ 2 := by ring
        calc Q * (Q ^ 2 * (2 * K₀ + 3) ^ 2) = Q ^ 3 * (2 * K₀ + 3) ^ 2 := by ring
          _ ≤ Q ^ 3 * (4 * (2 * K₀ + 1) ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 4 * Q ^ 3 * (2 * K₀ + 1) ^ 2 := by ring

private lemma sum_inv_sq_le_two (N : ℕ) : ∑ q ∈ Icc 1 N, (1 / (q : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have : ∑ q ∈ Icc 1 (n + 1), (1 / (q : ℝ) ^ 2) ≤ 2 - 1 / ((n + 1 : ℕ) : ℝ) := by
        clear ih
        induction n, (show 1 ≤ n by omega) using Nat.le_induction with
        | base => simp [Finset.sum_Icc_succ_top]; norm_num
        | succ m hm ihm =>
          have hset : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by ext q; simp; omega
          rw [hset, sum_insert (by simp)]
          have hstep : 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
            have hp1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
            have hp2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
            rw [show 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
                1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by
              field_simp [hp1.ne', hp2.ne']; push_cast; ring]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          have ihm' := ihm (by omega)
          have heq : (m + 1 + 1 : ℕ) = m + 2 := by omega
          rw [heq]
          linarith
      linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]

private lemma sum_inv_sq_tail (A B : ℕ) (hA : 1 ≤ A) :
    ∑ q ∈ Icc (A + 1) B, (1 / (q : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · have htele : ∀ n : ℕ, A ≤ n →
        ∑ q ∈ Icc (A + 1) n, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) = 1 / (A : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have : Icc (A + 1) (n + 1) = insert (n + 1) (Icc (A + 1) n) := by ext q; simp; omega
        rw [this, sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel]; ring
    calc ∑ q ∈ Icc (A + 1) B, (1 / (q : ℝ) ^ 2)
        ≤ ∑ q ∈ Icc (A + 1) B, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
          refine sum_le_sum fun q hq => ?_
          have hq2 : 2 ≤ q := by have := (mem_Icc.mp hq).1; omega
          have hp1 : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (show 0 < q - 1 by omega)
          have hp2 : (0 : ℝ) < q := by positivity
          have hdiff : (q : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q)]; ring
          rw [show 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) = 1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) by
            field_simp [hp1.ne', hp2.ne']; linarith]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 1 / (A : ℝ) - 1 / (B : ℝ) := htele B hAB
      _ ≤ 1 / (A : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]
  · have : Icc (A + 1) B = ∅ := by ext q; simp; omega
    rw [this, sum_empty]; positivity

/-! ### 6. Reweighting and asymptotic `lg`-vs-`2^U` helpers -/

private lemma reweight_l2_bound (B hit : Finset (ℕ × ℕ)) (U : ℕ) (κ : ℝ) (μ₀ ρ : ℕ × ℕ → ℝ)
    (hκ : 0 < κ) (hsupp : ∀ q ∈ B, q ∉ hit → μ₀ q = 0)
    (hρ : ∀ q ∈ B, κ ≤ (B.card : ℝ) * ρ q)
    (hl2 : ∑ q ∈ B, (μ₀ q - ρ q) ^ 2 ≤ κ ^ 2 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))) :
    ∃ μ : ℕ × ℕ → ℝ, (∀ q ∈ B, q ∉ hit → μ q = 0) ∧
      ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 ≤ 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by
  let μ : ℕ × ℕ → ℝ := fun q => μ₀ q / ((B.card : ℝ) * ρ q)
  refine ⟨μ, fun q hq hnh => by simp [μ, hsupp q hq hnh], ?_⟩
  have hterm : ∀ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2 ≤ (1 / κ ^ 2) * (μ₀ q - ρ q) ^ 2 := by
    intro q hq
    have hq_lb := hρ q hq
    have hpos : 0 < (B.card : ℝ) * ρ q := lt_of_lt_of_le hκ hq_lb
    have hBne : (B.card : ℝ) ≠ 0 := by intro h; rw [h, zero_mul] at hpos; linarith
    have hρne : ρ q ≠ 0 := by intro h; rw [h, mul_zero] at hpos; linarith
    have hdiff : μ q - 1 / (B.card : ℝ) = (μ₀ q - ρ q) / ((B.card : ℝ) * ρ q) := by
      simp only [μ]; field_simp [hBne, hρne]
    rw [hdiff, div_pow, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hκ.le hq_lb 2)
  calc ∑ q ∈ B, (μ q - 1 / (B.card : ℝ)) ^ 2
      ≤ (1 / κ ^ 2) * ∑ q ∈ B, (μ₀ q - ρ q) ^ 2 := by rw [mul_sum]; exact sum_le_sum hterm
    _ ≤ (1 / κ ^ 2) * (κ ^ 2 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U))) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 1 / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by field_simp [hκ.ne']

private lemma lg_pow_le_two_pow_U (s₀ : ℕ) :
    ∃ X₁ : ℕ, ∀ Y ≥ X₁,
      let lgY := Nat.log 2 Y + 1
      let UY := (Nat.log 2 (Nat.log 2 Y + 2) + 10) ^ 2
      (lgY : ℝ) ^ (8 * s₀ + 4) ≤ (2 : ℝ) ^ UY := by
  refine ⟨2 ^ (2 ^ (8 * s₀ + 10)), fun Y hY => ?_⟩
  set lgY := Nat.log 2 Y + 1
  set k := Nat.log 2 (Nat.log 2 Y + 2)
  set UY := (k + 10) ^ 2
  have hk_ge : 8 * s₀ + 10 ≤ k := by
    have h1 : 2 ^ (8 * s₀ + 10) ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by norm_num) hY
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlg_le : lgY ≤ 2 ^ (k + 1) := by
    have hlt : Nat.log 2 Y + 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hexp : (k + 1) * (8 * s₀ + 4) ≤ UY := by simp only [UY]; nlinarith
  have hnat : lgY ^ (8 * s₀ + 4) ≤ 2 ^ UY :=
    calc lgY ^ (8 * s₀ + 4)
        ≤ (2 ^ (k + 1)) ^ (8 * s₀ + 4) := Nat.pow_le_pow_left hlg_le _
      _ = 2 ^ ((k + 1) * (8 * s₀ + 4)) := by rw [← pow_mul]
      _ ≤ 2 ^ UY := Nat.pow_le_pow_right (by norm_num) hexp
  exact_mod_cast hnat

private lemma norm_sq_sub_le_two (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have hsq : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sq_add_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma dist_real_zmod (P : ℕ) [NeZero P] (a c : ℕ) :
    ∃ k : ℤ, |(a : ℝ) - (c : ℝ) - (k : ℝ) * (P : ℝ)| =
      ((min ((a : ZMod P) - (c : ZMod P)).val ((c : ZMod P) - (a : ZMod P)).val : ℕ) : ℝ) := by
  let d1 := ((a : ZMod P) - (c : ZMod P)).val
  let d2 := ((c : ZMod P) - (a : ZMod P)).val
  by_cases h : d1 ≤ d2
  · have hmod : (d1 : ℤ) ≡ (a : ℤ) - (c : ℤ) [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [d1]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨k, ?_⟩
    have : (a : ℝ) - (c : ℝ) - (k : ℝ) * (P : ℝ) = (d1 : ℝ) := by
      exact_mod_cast (by linarith : (a : ℤ) - (c : ℤ) - k * P = d1)
    rw [this, abs_of_nonneg (Nat.cast_nonneg _), min_eq_left h]
  · have hmod : (d2 : ℤ) ≡ (c : ℤ) - (a : ℤ) [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [d2]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨-k, ?_⟩
    have : (a : ℝ) - (c : ℝ) - ((-k : ℤ) : ℝ) * (P : ℝ) = -(d2 : ℝ) := by
      rw [Int.cast_neg]
      have hz : (a : ℤ) - (c : ℤ) + k * P = -(d2 : ℤ) := by linarith
      have hr : ((a : ℤ) - (c : ℤ) + k * P : ℝ) = (-(d2 : ℤ) : ℝ) := by exact_mod_cast hz
      push_cast at hr; linarith
    rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), min_eq_right (le_of_not_ge h)]

private lemma no_wrap_int {P M z c : ℕ} {kz : ℤ} (hz : z < P) (hc1 : M < c) (hc2 : c + M < P)
    (hle : |(z : ℝ) - (c : ℝ) - (kz : ℝ) * P| ≤ (M : ℝ)) : kz = 0 := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hzP : (z : ℝ) < P := Nat.cast_lt.mpr hz
  have hc1' : (M : ℝ) < c := Nat.cast_lt.mpr hc1
  have hc2' : (c : ℝ) + M < P := by exact_mod_cast hc2
  have ⟨hlo, hhi⟩ := abs_le.mp hle
  have hPpos : (0 : ℝ) < P := by linarith
  have hlt1 : (-1 : ℝ) < (kz : ℝ) := by
    have : -(P : ℝ) < (kz : ℝ) * P := by linarith
    have := (mul_lt_mul_iff_left₀ hPpos).mp (show (-1 : ℝ) * P < (kz : ℝ) * P by linarith)
    exact this
  have hlt2 : (kz : ℝ) < (1 : ℝ) := by
    have : (kz : ℝ) * P < (P : ℝ) := by linarith
    have := (mul_lt_mul_iff_left₀ hPpos).mp (show (kz : ℝ) * P < (1 : ℝ) * P by linarith)
    exact this
  have h1 : (-1 : ℤ) < kz := by exact_mod_cast hlt1
  have h2 : kz < 1 := by exact_mod_cast hlt2
  omega

set_option maxHeartbeats 800000 in
private lemma fejer_rho_lower_bound {X P K Q₀ lg U : ℕ} [NeZero P]
    (hP : P = 4 * X) (hX16 : 16 ≤ X) (hK : K = 2 ^ (20000 * U)) (hQ₀ : Q₀ = 2 ^ (1000 * U))
    (hU : 100 ≤ U) (hsep : 4 * K * Q₀ ^ 2 < P) (hlg_ge : 1 ≤ lg)
    (hlg_le_U : (lg : ℝ) ^ 3 ≤ (2 : ℝ) ^ (500 * U))
    (B : Finset (ℕ × ℕ)) (hB_card : B.card ≤ X ^ 2) (hB_pos : 0 < B.card)
    (hB_cop : ∀ x ∈ B, ∀ q ∈ Icc 1 Q₀, ∀ p ≤ q, p.Prime → ¬(p ∣ x.1 ∧ p ∣ x.2))
    (hB_boxM : ∀ x ∈ B,
      let M := ⌊(P : ℝ) / (2 : ℝ) ^ (5000 * U)⌋₊
      M < x.1 ∧ x.1 + M < P ∧ M < x.2 ∧ x.2 + M < P)
    (μ : ℕ × ℕ → ℝ) (hμ_nn : ∀ y, 0 ≤ μ y)
    (hμ_l2 : ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b)) ^ 2 ≤ (lg : ℝ) ^ 2 / (X : ℝ) ^ 2)
    (hbox_lb : ∀ x ∈ B, 1000 * (2 * ((P / (4 * K) : ℕ) : ℝ) + 1) ^ 2 ≤
      (B.card : ℝ) * (lg : ℝ) ^ 2 *
        ∑ y ∈ Icc (x.1 - P / (4 * K)) (x.1 + P / (4 * K)) ×ˢ
              Icc (x.2 - P / (4 * K)) (x.2 + P / (4 * K)), μ y)
    (x : ℕ × ℕ) (hx : x ∈ B) :
    let eR (β : ℝ × ℝ) : ℂ :=
      ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β.1 * a + β.2 * b))
    let rhoVal : ℝ := ((1 / (P : ℂ) ^ 2) *
      ∑ q ∈ Icc 1 Q₀, if hq0 : q = 0 then 0 else
        letI : NeZero q := ⟨hq0⟩
        ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) *
          ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
            (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
            eR (((u : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                ((v : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
            e1 P (-(((⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                    ((⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))).re
    (1 : ℝ) ≤ (B.card : ℝ) * (lg : ℝ) ^ 2 * rhoVal := by
  intro eR rhoVal
  have hKpos_n : 1 ≤ K := by rw [hK]; exact Nat.one_le_pow _ _ (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hQ₀pos_n : 1 ≤ Q₀ := by rw [hQ₀]; exact Nat.one_le_pow _ _ (by omega)
  have hPpos_n : 1 ≤ P := by omega
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hBposR : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_pos
  have hlg_pos : (0 : ℝ) < lg := Nat.cast_pos.mpr (by omega)
  set qK : ℝ := (2 : ℝ) ^ (5000 * U)
  have hqK_eq : qK = Real.sqrt (Real.sqrt (K : ℝ)) := by
    simp only [qK, hK]
    have h1 : ((2 ^ (20000 * U) : ℕ) : ℝ) = ((2 : ℝ) ^ (10000 * U)) ^ 2 := by
      push_cast; rw [← pow_mul]; congr 1; ring
    have h2 : (2 : ℝ) ^ (10000 * U) = ((2 : ℝ) ^ (5000 * U)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [h1, Real.sqrt_sq (by positivity), h2, Real.sqrt_sq (by positivity)]
  have hqK_pos : 0 < qK := by simp only [qK]; positivity
  set M : ℕ := ⌊(P : ℝ) / qK⌋₊
  have hM_box : M < x.1 ∧ x.1 + M < P ∧ M < x.2 ∧ x.2 + M < P := hB_boxM x hx
  have hqK_le_K : qK ≤ (K : ℝ) := by
    rw [show qK = (2 : ℝ) ^ (5000 * U) from rfl, hK]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2K_le_P : 2 * K ≤ P := by
    have hQ1 : 1 ≤ Q₀ ^ 2 := Nat.one_le_pow _ _ hQ₀pos_n
    nlinarith
  have hh_le_M : P / (4 * K) ≤ M := by
    apply Nat.le_floor
    have h1 : ((P / (4 * K) : ℕ) : ℝ) ≤ (P : ℝ) / (4 * (K : ℝ)) := by
      have hm : (P / (4 * K) : ℕ) * (4 * K) ≤ P := Nat.div_mul_le_self P (4 * K)
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
    have h2 : qK ≤ 4 * (K : ℝ) := by linarith
    exact le_trans h1 (div_le_div_of_nonneg_left hPpos.le hqK_pos h2)
  have hB_box_x : P / (4 * K) < x.1 ∧ x.1 + P / (4 * K) < P ∧
      P / (4 * K) < x.2 ∧ x.2 + P / (4 * K) < P := by
    omega
  -- Exact Fejér sum rewriting for each (q, a, b)
  let MF : ℝ := ∑ a ∈ range P, ∑ b ∈ range P,
    μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
  let MFd (δ₁ δ₂ : ℝ) : ℂ := ∑ a ∈ range P, ∑ b ∈ range P,
    (μ (a, b) : ℂ) * e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) *
      ((fejerG P K ((a : ℝ) - x.1) / P : ℝ) : ℂ) * ((fejerG P K ((b : ℝ) - x.2) / P : ℝ) : ℂ)
  -- 1. Lower bound MF ≥ 10 / (B.card * lg^2)
  have hMF_lb : (10 : ℝ) ≤ (B.card : ℝ) * (lg : ℝ) ^ 2 * MF := by
    set h := P / (4 * K)
    have ⟨hx1l, hx1u, hx2l, hx2u⟩ := hB_box_x
    have hh_pos : 1 ≤ h := by
      have hQ1 : 1 ≤ Q₀ ^ 2 := Nat.one_le_pow _ _ hQ₀pos_n
      have : 4 * K ≤ P := by nlinarith [hsep]
      exact Nat.div_pos this (by positivity)
    have hh_le : (h : ℝ) ≤ (P : ℝ) / (4 * (K : ℝ)) := by
      have : h * (4 * K) ≤ P := Nat.div_mul_le_self P (4 * K)
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast this)
    have hG_lb_coord : ∀ (z c : ℕ), z ∈ Icc (c - h) (c + h) → h < c →
        (4 / Real.pi ^ 2) * (K : ℝ) / (P : ℝ) ≤ fejerG P K ((z : ℝ) - (c : ℝ)) / (P : ℝ) := by
      intro z c hz hhc
      have ⟨hz1, hz2⟩ := mem_Icc.mp hz
      have h1 : (c : ℝ) - (h : ℝ) ≤ z := by
        have := Nat.cast_le (α := ℝ).mpr hz1
        rwa [Nat.cast_sub hhc.le] at this
      have h2 : (z : ℝ) ≤ (c : ℝ) + (h : ℝ) := by exact_mod_cast hz2
      have habs : |(z : ℝ) - (c : ℝ)| ≤ (h : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hlb := fejerG_lower P K hPpos_n hKpos_n ((z : ℝ) - (c : ℝ)) (le_trans habs hh_le)
      exact div_le_div_of_nonneg_right hlb hPpos.le
    have hcF : 1 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) ≤ (4 / Real.pi ^ 2) * (K : ℝ) / (P : ℝ) := by
      have hlt : P < 4 * K * (h + 1) := by
        have hdm := Nat.lt_div_mul_add (a := P) (b := 4 * K) (by positivity)
        have hheq : P / (4 * K) = h := rfl
        rw [hheq] at hdm; linarith
      have hP_le : (P : ℝ) ≤ 4 * (K : ℝ) * (2 * (h : ℝ) + 1) := by
        have h1 : (P : ℝ) ≤ 4 * (K : ℝ) * ((h : ℝ) + 1) := by exact_mod_cast hlt.le
        have hh1 : (h : ℝ) + 1 ≤ 2 * (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
        exact le_trans h1 (mul_le_mul_of_nonneg_left hh1 (by positivity))
      rw [div_le_div_iff₀ (by positivity) hPpos]
      have hrew : 1 * (P : ℝ) = (P : ℝ) := one_mul _
      have hrew2 : 4 / Real.pi ^ 2 * (K : ℝ) * (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) =
          4 * (K : ℝ) * (2 * (h : ℝ) + 1) := by field_simp [Real.pi_ne_zero]
      rw [hrew, hrew2]; exact hP_le
    have hMF_ge_box : (1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) *
        ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y ≤ MF := by
      have hsub1 : Icc (x.1 - h) (x.1 + h) ⊆ range P := fun a ha =>
        mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp ha).2 hx1u)
      have hsub2 : Icc (x.2 - h) (x.2 + h) ⊆ range P := fun b hb =>
        mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hb).2 hx2u)
      calc (1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) *
              ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y
          = ∑ a ∈ Icc (x.1 - h) (x.1 + h), ∑ b ∈ Icc (x.2 - h) (x.2 + h),
              μ (a, b) * (1 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1))) *
                (1 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1))) := by
            rw [sum_product, mul_sum]
            refine sum_congr rfl fun a _ => by
              rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
              field_simp [Real.pi_ne_zero, (show (2 * (h : ℝ) + 1) ≠ 0 by positivity)]
        _ ≤ ∑ a ∈ Icc (x.1 - h) (x.1 + h), ∑ b ∈ Icc (x.2 - h) (x.2 + h),
              μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) := by
            refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
            have h1 := le_trans hcF (hG_lb_coord a x.1 ha hx1l)
            have h2 := le_trans hcF (hG_lb_coord b x.2 hb hx2l)
            have hμa := hμ_nn (a, b)
            have hpos1 : (0 : ℝ) ≤ 1 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) := by positivity
            calc μ (a, b) * _ * _ ≤ μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * _ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hμa) hpos1
              _ ≤ μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) :=
                  mul_le_mul_of_nonneg_left h2 (mul_nonneg hμa (div_nonneg (fejerG_nonneg P K _) hPpos.le))
        _ ≤ MF := by
            have hnn : ∀ a b, 0 ≤ μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) *
                (fejerG P K ((b : ℝ) - x.2) / P) := fun a b =>
              mul_nonneg (mul_nonneg (hμ_nn (a, b)) (div_nonneg (fejerG_nonneg P K _) hPpos.le))
                (div_nonneg (fejerG_nonneg P K _) hPpos.le)
            calc _ ≤ ∑ a ∈ Icc (x.1 - h) (x.1 + h), ∑ b ∈ range P,
                    μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) :=
                  sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hsub2 (fun b _ _ => hnn a b)
              _ ≤ MF := sum_le_sum_of_subset_of_nonneg hsub1 (fun a _ _ => sum_nonneg fun b _ => hnn a b)
    have hpi4 : Real.pi ^ 4 < 100 := by
      have h1 : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
      nlinarith [sq_nonneg Real.pi]
    have hbx := hbox_lb x hx
    have hcoef_nn : (0 : ℝ) ≤ 1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2) := by positivity
    have hstep1 : 1000 / Real.pi ^ 4 ≤
        (1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) *
          ((B.card : ℝ) * (lg : ℝ) ^ 2 *
            ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y) := by
      calc 1000 / Real.pi ^ 4
          = (1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) * (1000 * (2 * (h : ℝ) + 1) ^ 2) := by
            field_simp [Real.pi_ne_zero, (show (2 * (h : ℝ) + 1) ≠ 0 by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbx hcoef_nn
    have hstep2 : (10 : ℝ) ≤ 1000 / Real.pi ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hpi4]
    have hstep3 := mul_le_mul_of_nonneg_left hMF_ge_box (by positivity : (0 : ℝ) ≤ (B.card : ℝ) * (lg : ℝ) ^ 2)
    have hrew : (B.card : ℝ) * (lg : ℝ) ^ 2 *
        ((1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) *
          ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y) =
        (1 / (Real.pi ^ 4 * (2 * (h : ℝ) + 1) ^ 2)) *
          ((B.card : ℝ) * (lg : ℝ) ^ 2 *
            ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y) := by ring
    exact le_trans hstep2 (le_trans hstep1 (by rw [← hrew]; exact hstep3))
  -- 2. Rewrite each inner (q, a, b) sum as MFd δ₁ δ₂ * e_q(-a x₁ - b x₂)
  have hinner_eq : ∀ (q : ℕ) (hq : 1 ≤ q) (a b : ℕ),
      letI : NeZero q := ⟨by omega⟩
      let δ₁ : ℝ := (a : ℝ) * P / q - ⌊(a : ℝ) * P / q + 1 / 2⌋
      let δ₂ : ℝ := (b : ℝ) * P / q - ⌊(b : ℝ) * P / q + 1 / 2⌋
      ((1 / (P : ℂ) ^ 2) * ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
        (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
        eR (((u : ℝ) - δ₁) / P, ((v : ℝ) - δ₂) / P) *
        e1 P (-(((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                ((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))) =
      e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) * MFd δ₁ δ₂ := by
    intro q hq a b δ₁ δ₂
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    have hphase : ∀ (u v : ℤ) (y₁ y₂ : ℕ),
        Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) - δ₁) / P) * y₁ + (((v : ℝ) - δ₂) / P) * y₂)) *
        e1 P (-(((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                ((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2)) =
        e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) *
          e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
          e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1)) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2)) := by
      intro u v y₁ y₂
      simp only [e1, ← Complex.exp_add]
      congr 1
      have hd1C : ((⌊(a : ℝ) * P / q + 1 / 2⌋ : ℤ) : ℂ) = (a : ℂ) * P / q - (δ₁ : ℂ) := by
        have h : (⌊(a : ℝ) * P / q + 1 / 2⌋ : ℝ) = (a : ℝ) * P / q - δ₁ := by simp only [δ₁]; ring
        have := congr_arg (fun r : ℝ => (r : ℂ)) h
        simpa [Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_natCast] using this
      have hd2C : ((⌊(b : ℝ) * P / q + 1 / 2⌋ : ℤ) : ℂ) = (b : ℂ) * P / q - (δ₂ : ℂ) := by
        have h : (⌊(b : ℝ) * P / q + 1 / 2⌋ : ℝ) = (b : ℝ) * P / q - δ₂ := by simp only [δ₂]; ring
        have := congr_arg (fun r : ℝ => (r : ℂ)) h
        simpa [Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_natCast] using this
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      push_cast; rw [hd1C, hd2C]
      field_simp [hPne, hqC]; ring
    simp only [eR]
    have hswap4 :
        (∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
          (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          (∑ y₁ ∈ range P, ∑ y₂ ∈ range P, (μ (y₁, y₂) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((((u : ℝ) - δ₁) / P : ℝ) : ℂ) * y₁ + ((((v : ℝ) - δ₂) / P : ℝ) : ℂ) * y₂))) *
          e1 P (-(((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                  ((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))) =
        ∑ y₁ ∈ range P, ∑ y₂ ∈ range P, e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) *
          ((μ (y₁, y₂) : ℂ) * e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
            ((∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1))) *
             (∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2))))) := by
      have h1 : ∀ u v : ℤ,
          (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          (∑ y₁ ∈ range P, ∑ y₂ ∈ range P, (μ (y₁, y₂) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) - δ₁) / P) * y₁ + (((v : ℝ) - δ₂) / P) * y₂))) *
          e1 P (-(((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                  ((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2)) =
          ∑ y₁ ∈ range P, ∑ y₂ ∈ range P,
            e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) *
              ((μ (y₁, y₂) : ℂ) * e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
                ((((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1))) *
                 (((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2))))) := by
        intro u v
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun y₁ _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun y₂ _ => ?_
        have hp := hphase u v y₁ y₂
        rw [Complex.ofReal_mul]
        calc (((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * ((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ)) *
              ((μ (y₁, y₂) : ℂ) * Complex.exp _) * e1 P _
            = (((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * ((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ)) *
              (μ (y₁, y₂) : ℂ) * (Complex.exp _ * e1 P _) := by ring
          _ = (((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * ((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ)) *
              (μ (y₁, y₂) : ℂ) * (e1 q _ * e1 P _ * e1 P _ * e1 P _) := by rw [hp]
          _ = _ := by ring
      rw [show (∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
          (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          (∑ y₁ ∈ range P, ∑ y₂ ∈ range P, (μ (y₁, y₂) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((((u : ℝ) - δ₁) / P : ℝ) : ℂ) * y₁ + ((((v : ℝ) - δ₂) / P : ℝ) : ℂ) * y₂))) *
          e1 P (-(((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                  ((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))) =
          ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
            ∑ y₁ ∈ range P, ∑ y₂ ∈ range P,
              e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) *
                ((μ (y₁, y₂) : ℂ) * e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
                  ((((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1))) *
                   (((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2))))) from
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
          have := h1 u v
          convert this using 4; push_cast; rfl]
      trans ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ y₁ ∈ range P, ∑ y₂ ∈ range P,
          ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
            e1 q (-((a : ℝ) * x.1 + (b : ℝ) * x.2)) *
              ((μ (y₁, y₂) : ℂ) * e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
                ((((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1))) *
                 (((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2)))))
      · refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y₁ _ => sum_comm
      rw [sum_comm]
      refine sum_congr rfl fun y₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y₂ _ => ?_
      simp_rw [← mul_sum, ← sum_mul]
    rw [hswap4]
    have hrewG : ∀ y₁ y₂ : ℕ,
        (∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ((1 - |(u : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((u : ℝ) * ((y₁ : ℝ) - x.1))) *
        (∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ((1 - |(v : ℝ)| / (K : ℝ) : ℝ) : ℂ) * e1 P ((v : ℝ) * ((y₂ : ℝ) - x.2))) =
        (fejerG P K ((y₁ : ℝ) - x.1) : ℂ) * (fejerG P K ((y₂ : ℝ) - x.2) : ℂ) := fun y₁ y₂ => by
      rw [← fejerG_eq_sum P K hKpos_n, ← fejerG_eq_sum P K hKpos_n]
    rw [show MFd δ₁ δ₂ = ∑ y₁ ∈ range P, ∑ y₂ ∈ range P,
          (μ (y₁, y₂) : ℂ) * e1 P (-δ₁ * ((y₁ : ℝ) - x.1) - δ₂ * ((y₂ : ℝ) - x.2)) *
            ((fejerG P K ((y₁ : ℝ) - x.1) / P : ℝ) : ℂ) * ((fejerG P K ((y₂ : ℝ) - x.2) / P : ℝ) : ℂ) from rfl,
      mul_sum, mul_sum]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y₂ _ => ?_
    rw [hrewG]; push_cast; field_simp [hPne]
  -- 3. Bound ‖MFd δ₁ δ₂ - MF‖ for all |δ₁|, |δ₂| ≤ 1/2
  have hMFd_diff : ∀ δ₁ δ₂ : ℝ, |δ₁| ≤ 1 / 2 → |δ₂| ≤ 1 / 2 →
      ‖MFd δ₁ δ₂ - (MF : ℂ)‖ ≤ (2 * Real.pi / qK) * MF + (lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK) := by
    intro δ₁ δ₂ hδ₁ hδ₂
    have hPqK_ge : (4 : ℝ) ≤ (P : ℝ) / qK := by
      have hsepR : 4 * (K : ℝ) * (Q₀ : ℝ) ^ 2 < (P : ℝ) := by exact_mod_cast hsep
      have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 Q₀ hQ₀pos_n
      rw [le_div_iff₀ hqK_pos]
      calc 4 * qK ≤ 4 * (K : ℝ) := by linarith
        _ = 4 * (K : ℝ) * 1 := by ring
        _ ≤ 4 * (K : ℝ) * (Q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ1 (by positivity)
        _ ≤ (P : ℝ) := hsepR.le
    have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith)
    have hM_lb : (P : ℝ) / (2 * Real.sqrt (Real.sqrt (K : ℝ))) ≤ (M : ℝ) := by
      rw [← hqK_eq]
      have h1 : (P : ℝ) / qK - 1 < (M : ℝ) := by
        have := Nat.lt_floor_add_one ((P : ℝ) / qK); linarith
      have h2 : (P : ℝ) / (2 * qK) = ((P : ℝ) / qK) / 2 := by ring
      linarith
    have hM_ub : (M : ℝ) ≤ (P : ℝ) / qK := Nat.floor_le (by positivity)
    let distP (a c : ℕ) : ℕ := min ((a : ZMod P) - (c : ZMod P)).val ((c : ZMod P) - (a : ZMod P)).val
    have hdist_real : ∀ (a c : ℕ), a < P → c < P →
        ∃ k : ℤ, |(a : ℝ) - (c : ℝ) - (k : ℝ) * (P : ℝ)| = (distP a c : ℝ) :=
      fun a c _ _ => dist_real_zmod P a c
    have hdiff_eq : MFd δ₁ δ₂ - (MF : ℂ) =
        ∑ a ∈ range P, ∑ b ∈ range P,
          (μ (a, b) : ℂ) * (e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1) *
            ((fejerG P K ((a : ℝ) - x.1) / P : ℝ) : ℂ) * ((fejerG P K ((b : ℝ) - x.2) / P : ℝ) : ℂ) := by
      simp only [MFd, MF, Complex.ofReal_sum, Complex.ofReal_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [hdiff_eq]
    have htri : ‖∑ a ∈ range P, ∑ b ∈ range P,
          (μ (a, b) : ℂ) * (e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1) *
            ((fejerG P K ((a : ℝ) - x.1) / P : ℝ) : ℂ) * ((fejerG P K ((b : ℝ) - x.2) / P : ℝ) : ℂ)‖ ≤
        ∑ a ∈ range P, ∑ b ∈ range P,
          μ (a, b) * ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ *
            (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) := by
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun a _ => le_trans (norm_sum_le _ _) (sum_le_sum fun b _ => ?_))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn (a, b)),
        abs_of_nonneg (div_nonneg (fejerG_nonneg P K _) hPpos.le)]
      exact le_refl _
    have hno_wrap : ∀ (z c : ℕ) (kz : ℤ), z < P → M < c → c + M < P →
        |(z : ℝ) - (c : ℝ) - (kz : ℝ) * P| ≤ (M : ℝ) → kz = 0 :=
      fun _ _ _ hz hc1 hc2 hle => no_wrap_int hz hc1 hc2 hle
    have hterm_bd : ∀ a ∈ range P, ∀ b ∈ range P,
        μ (a, b) * ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ *
          (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) ≤
        (2 * Real.pi / qK) * (μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) +
        (if M < distP a x.1 ∨ M < distP b x.2 then
          2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
        else 0) := by
      intro a ha b hb
      have hGnn1 : 0 ≤ fejerG P K ((a : ℝ) - x.1) / P := div_nonneg (fejerG_nonneg P K _) hPpos.le
      have hGnn2 : 0 ≤ fejerG P K ((b : ℝ) - x.2) / P := div_nonneg (fejerG_nonneg P K _) hPpos.le
      have hμnn := hμ_nn (a, b)
      by_cases hfar : M < distP a x.1 ∨ M < distP b x.2
      · rw [if_pos hfar]
        have he2 : ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ ≤ 2 := by
          have := norm_sub_le (e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2))) 1
          rw [norm_e1, norm_one] at this; linarith
        have hnn1 : 0 ≤ (2 * Real.pi / qK) * (μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) :=
          mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hqK_pos.le)
            (mul_nonneg (mul_nonneg hμnn hGnn1) hGnn2)
        have h2 : μ (a, b) * ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ *
            (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) ≤
            2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) := by
          have := mul_le_mul_of_nonneg_left he2 hμnn
          have := mul_le_mul_of_nonneg_right this hGnn1
          have := mul_le_mul_of_nonneg_right this hGnn2
          linarith
        linarith
      · rw [if_neg hfar, add_zero]
        push Not at hfar
        have hxa : x.1 < P := by omega
        have hxb : x.2 < P := by omega
        obtain ⟨k1, hk1⟩ := hdist_real a x.1 (mem_range.mp ha) hxa
        obtain ⟨k2, hk2⟩ := hdist_real b x.2 (mem_range.mp hb) hxb
        have ha_near0 : |(a : ℝ) - x.1 - (k1 : ℝ) * P| ≤ (M : ℝ) := by rw [hk1]; exact_mod_cast hfar.1
        have hb_near0 : |(b : ℝ) - x.2 - (k2 : ℝ) * P| ≤ (M : ℝ) := by rw [hk2]; exact_mod_cast hfar.2
        have hk10 : k1 = 0 := hno_wrap a x.1 k1 (mem_range.mp ha) hM_box.1 hM_box.2.1 ha_near0
        have hk20 : k2 = 0 := hno_wrap b x.2 k2 (mem_range.mp hb) hM_box.2.2.1 hM_box.2.2.2 hb_near0
        subst hk10; subst hk20
        have ha_M : |(a : ℝ) - x.1| ≤ (M : ℝ) := by simpa using ha_near0
        have hb_M : |(b : ℝ) - x.2| ≤ (M : ℝ) := by simpa using hb_near0
        have hphase_bd : |-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)| ≤ (P : ℝ) / qK := by
          have e1 := abs_sub (-δ₁ * ((a : ℝ) - x.1)) (δ₂ * ((b : ℝ) - x.2))
          rw [abs_mul, abs_neg, abs_mul] at e1
          have h1 : |δ₁| * |(a : ℝ) - x.1| ≤ (1 / 2) * (M : ℝ) :=
            mul_le_mul hδ₁ ha_M (abs_nonneg _) (by norm_num)
          have h2 : |δ₂| * |(b : ℝ) - x.2| ≤ (1 / 2) * (M : ℝ) :=
            mul_le_mul hδ₂ hb_M (abs_nonneg _) (by norm_num)
          linarith
        have he_bd : ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ ≤ 2 * Real.pi / qK := by
          calc ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖
              ≤ 2 * Real.pi * |-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)| / P := by
                simpa [abs_div, abs_of_pos hPpos, mul_div_assoc] using
                  norm_e1_sub_one_le P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2))
            _ ≤ 2 * Real.pi * ((P : ℝ) / qK) / P := by
                have := Real.pi_pos; gcongr
            _ = 2 * Real.pi / qK := by field_simp [hPpos.ne', hqK_pos.ne']
        calc μ (a, b) * ‖e1 P _ - 1‖ * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
            ≤ μ (a, b) * (2 * Real.pi / qK) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_bd hμnn) hGnn1) hGnn2
          _ = (2 * Real.pi / qK) * (μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) := by ring
    -- Sum termwise bound
    have hG_zmod : ∀ (a c : ℕ), fejerG P K ((a : ℝ) - (c : ℝ)) =
        fejerG P K (((a : ZMod P) - (c : ZMod P)).val : ℝ) := by
      intro a c
      have hmod : (((a : ZMod P) - (c : ZMod P)).val : ℤ) ≡ (a : ℤ) - (c : ℤ) [ZMOD P] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
      have he1 : ∀ j : ℕ, e1 P ((j : ℝ) * ((a : ℝ) - (c : ℝ))) =
          e1 P ((j : ℝ) * (((a : ZMod P) - (c : ZMod P)).val : ℝ)) := by
        intro j; refine e1_mod_int P _ _ ((j : ℤ) * k) ?_
        have hkR : (a : ℝ) - (c : ℝ) - (((a : ZMod P) - (c : ZMod P)).val : ℝ) = (k : ℝ) * (P : ℝ) := by
          exact_mod_cast (by linarith : (a : ℤ) - (c : ℤ) - ((a : ZMod P) - (c : ZMod P)).val = k * P)
        push_cast; linear_combination (j : ℝ) * hkR
      simp only [fejerG, he1]
    have hdist_eq_min : ∀ z : ZMod P, min z.val (-z).val = min z.val (P - z.val) := by
      intro z
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz0 ((ZMod.val_eq_zero z).mp h))
        have hlt : z.val < P := ZMod.val_lt z
        rw [ZMod.neg_val, if_neg hz0]
    have hG_full : ∀ c : ℕ, ∑ a ∈ range P, (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2 ≤ 2 * (K : ℝ) / P := by
      intro c
      rw [← sum_zmod_eq_range (P := P) (fun a => (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2)]
      calc ∑ a : ZMod P, (fejerG P K ((a.val : ℝ) - (c : ℝ)) / P) ^ 2
          = ∑ a : ZMod P, (fejerG P K ((a - (c : ZMod P)).val : ℝ) / P) ^ 2 := by
            refine sum_congr rfl fun a _ => ?_
            have := hG_zmod a.val c; simp only [ZMod.natCast_zmod_val] at this; rw [this]
        _ = ∑ z : ZMod P, (fejerG P K (z.val : ℝ) / P) ^ 2 :=
            Equiv.sum_comp (Equiv.subRight (c : ZMod P)) (fun z => (fejerG P K (z.val : ℝ) / P) ^ 2)
        _ ≤ 2 * (K : ℝ) / P := fejerG_l2_le P K hKpos_n h2K_le_P
    have hG_tail : ∀ c : ℕ,
        ∑ a ∈ (range P).filter (fun a => M < distP a c), (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2 ≤
          1 / (3 * (P : ℝ) * (K : ℝ) * qK) := by
      intro c
      rw [show (∑ a ∈ (range P).filter (fun a => M < distP a c), (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2) =
          ∑ a ∈ range P, if M < distP a c then (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2 else 0 from sum_filter _ _,
        ← sum_zmod_eq_range (P := P) (fun a => if M < distP a c then (fejerG P K ((a : ℝ) - (c : ℝ)) / P) ^ 2 else 0)]
      calc ∑ a : ZMod P, (if M < distP a.val c then (fejerG P K ((a.val : ℝ) - (c : ℝ)) / P) ^ 2 else 0)
          = ∑ a : ZMod P, (if M < min (a - (c : ZMod P)).val (P - (a - (c : ZMod P)).val)
              then (fejerG P K ((a - (c : ZMod P)).val : ℝ) / P) ^ 2 else 0) := by
            refine sum_congr rfl fun a _ => ?_
            have h1 := hG_zmod a.val c; simp only [ZMod.natCast_zmod_val] at h1
            have h2 : distP a.val c = min (a - (c : ZMod P)).val (P - (a - (c : ZMod P)).val) := by
              simp only [distP, ZMod.natCast_zmod_val]
              rw [show (c : ZMod P) - a = -(a - (c : ZMod P)) by ring, hdist_eq_min]
            rw [h1, h2]
        _ = ∑ z : ZMod P, (if M < min z.val (P - z.val) then (fejerG P K (z.val : ℝ) / P) ^ 2 else 0) :=
            Equiv.sum_comp (Equiv.subRight (c : ZMod P)) (fun z => if M < min z.val (P - z.val) then (fejerG P K (z.val : ℝ) / P) ^ 2 else 0)
        _ = ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => M < min z.val (P - z.val)),
              (fejerG P K (z.val : ℝ) / P) ^ 2 := (sum_filter _ _).symm
        _ ≤ 1 / (3 * (P : ℝ) * (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) :=
            fejerG_tail_l2_le P K M hKpos_n hM_ge1 hM_lb
        _ = 1 / (3 * (P : ℝ) * (K : ℝ) * qK) := by rw [← hqK_eq]
    have hfar_sq : ∑ a ∈ range P, ∑ b ∈ range P,
        (if M < distP a x.1 ∨ M < distP b x.2 then
          ((fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) ^ 2
        else 0) ≤ 1 / (12 * (X : ℝ) ^ 2 * qK) := by
      have hpt : ∀ a b,
          (if M < distP a x.1 ∨ M < distP b x.2 then
            ((fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) ^ 2
          else 0) ≤
          (if M < distP a x.1 then (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 else 0) *
            (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 +
          (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 *
            (if M < distP b x.2 then (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 else 0) := by
        intro a b; by_cases h1 : M < distP a x.1 <;> by_cases h2 : M < distP b x.2 <;>
          simp [h1, h2, mul_pow] <;> positivity
      have hs1 : ∑ a ∈ range P, ∑ b ∈ range P,
          (if M < distP a x.1 then (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 else 0) *
            (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 ≤ 2 / (3 * (P : ℝ) ^ 2 * qK) := by
        calc _ = (∑ a ∈ (range P).filter (fun a => M < distP a x.1), (fejerG P K ((a : ℝ) - x.1) / P) ^ 2) *
                 (∑ b ∈ range P, (fejerG P K ((b : ℝ) - x.2) / P) ^ 2) := by
              rw [sum_filter, sum_mul]; refine sum_congr rfl fun a _ => by rw [mul_sum]
          _ ≤ (1 / (3 * (P : ℝ) * (K : ℝ) * qK)) * (2 * (K : ℝ) / P) :=
              mul_le_mul (hG_tail x.1) (hG_full x.2) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = 2 / (3 * (P : ℝ) ^ 2 * qK) := by field_simp [hPpos.ne', hKpos.ne', hqK_pos.ne']
      have hs2 : ∑ a ∈ range P, ∑ b ∈ range P,
          (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 *
            (if M < distP b x.2 then (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 else 0) ≤ 2 / (3 * (P : ℝ) ^ 2 * qK) := by
        calc _ = (∑ a ∈ range P, (fejerG P K ((a : ℝ) - x.1) / P) ^ 2) *
                 (∑ b ∈ (range P).filter (fun b => M < distP b x.2), (fejerG P K ((b : ℝ) - x.2) / P) ^ 2) := by
              rw [sum_filter, sum_mul]; refine sum_congr rfl fun a _ => by rw [mul_sum]
          _ ≤ (2 * (K : ℝ) / P) * (1 / (3 * (P : ℝ) * (K : ℝ) * qK)) :=
              mul_le_mul (hG_full x.1) (hG_tail x.2) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = 2 / (3 * (P : ℝ) ^ 2 * qK) := by field_simp [hPpos.ne', hKpos.ne', hqK_pos.ne']
      calc _ ≤ ∑ a ∈ range P, ∑ b ∈ range P,
              ((if M < distP a x.1 then (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 else 0) *
                (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 +
              (fejerG P K ((a : ℝ) - x.1) / P) ^ 2 *
                (if M < distP b x.2 then (fejerG P K ((b : ℝ) - x.2) / P) ^ 2 else 0)) :=
            sum_le_sum fun a _ => sum_le_sum fun b _ => hpt a b
        _ = _ + _ := by simp_rw [sum_add_distrib]
        _ ≤ 2 / (3 * (P : ℝ) ^ 2 * qK) + 2 / (3 * (P : ℝ) ^ 2 * qK) := add_le_add hs1 hs2
        _ = 1 / (12 * (X : ℝ) ^ 2 * qK) := by
            have hPR : (P : ℝ) = 4 * (X : ℝ) := by exact_mod_cast hP
            rw [hPR]; field_simp [hXpos.ne', hqK_pos.ne']; ring
    have hfar_bd : ∑ a ∈ range P, ∑ b ∈ range P,
        (if M < distP a x.1 ∨ M < distP b x.2 then
          2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
        else 0) ≤ (lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range P ×ˢ range P)
        (fun p => μ p)
        (fun p => if M < distP p.1 x.1 ∨ M < distP p.2 x.2 then
          (fejerG P K ((p.1 : ℝ) - x.1) / P) * (fejerG P K ((p.2 : ℝ) - x.2) / P) else 0)
      have hlhs : (∑ a ∈ range P, ∑ b ∈ range P,
          (if M < distP a x.1 ∨ M < distP b x.2 then
            2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
          else 0)) =
          2 * ∑ p ∈ range P ×ˢ range P, μ p *
            (if M < distP p.1 x.1 ∨ M < distP p.2 x.2 then
              (fejerG P K ((p.1 : ℝ) - x.1) / P) * (fejerG P K ((p.2 : ℝ) - x.2) / P) else 0) := by
        rw [sum_product, mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hlhs]
      have hsq_bd : (2 * ∑ p ∈ range P ×ˢ range P, μ p *
            (if M < distP p.1 x.1 ∨ M < distP p.2 x.2 then
              (fejerG P K ((p.1 : ℝ) - x.1) / P) * (fejerG P K ((p.2 : ℝ) - x.2) / P) else 0)) ^ 2 ≤
          ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)) ^ 2 := by
        have h1 : ∑ p ∈ range P ×ˢ range P, (μ p) ^ 2 ≤ (lg : ℝ) ^ 2 / (X : ℝ) ^ 2 := by
          rwa [sum_product]
        have h2 : ∑ p ∈ range P ×ˢ range P,
            (if M < distP p.1 x.1 ∨ M < distP p.2 x.2 then
              (fejerG P K ((p.1 : ℝ) - x.1) / P) * (fejerG P K ((p.2 : ℝ) - x.2) / P) else 0) ^ 2 ≤
            1 / (12 * (X : ℝ) ^ 2 * qK) := by
          rw [sum_product]
          refine le_trans (le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
            split_ifs <;> simp)) hfar_sq
        calc (2 * ∑ p ∈ range P ×ˢ range P, _) ^ 2
            = 4 * (∑ p ∈ range P ×ˢ range P, _) ^ 2 := by ring
          _ ≤ 4 * ((∑ p ∈ range P ×ˢ range P, (μ p) ^ 2) *
                ∑ p ∈ range P ×ˢ range P, (if M < distP p.1 x.1 ∨ M < distP p.2 x.2 then _ else 0) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ ≤ 4 * (((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) * (1 / (12 * (X : ℝ) ^ 2 * qK))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by norm_num)
          _ = (1 / 3 : ℝ) * ((lg : ℝ) ^ 2 / ((X : ℝ) ^ 4 * qK)) := by field_simp [hXpos.ne', hqK_pos.ne']; ring
          _ ≤ ((lg : ℝ) ^ 2 / ((X : ℝ) ^ 4 * qK)) := by
              have : 0 ≤ (lg : ℝ) ^ 2 / ((X : ℝ) ^ 4 * qK) := by positivity
              linarith
          _ = ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hqK_pos.le]; ring
      exact le_of_sq_le_sq hsq_bd (by positivity)
    calc ‖∑ a ∈ range P, ∑ b ∈ range P, _‖
        ≤ ∑ a ∈ range P, ∑ b ∈ range P,
            μ (a, b) * ‖e1 P (-δ₁ * ((a : ℝ) - x.1) - δ₂ * ((b : ℝ) - x.2)) - 1‖ *
              (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P) := htri
      _ ≤ ∑ a ∈ range P, ∑ b ∈ range P,
            ((2 * Real.pi / qK) * (μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)) +
            (if M < distP a x.1 ∨ M < distP b x.2 then
              2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
            else 0)) := sum_le_sum fun a ha => sum_le_sum fun b hb => hterm_bd a ha b hb
      _ = (2 * Real.pi / qK) * MF +
            ∑ a ∈ range P, ∑ b ∈ range P,
              (if M < distP a x.1 ∨ M < distP b x.2 then
                2 * μ (a, b) * (fejerG P K ((a : ℝ) - x.1) / P) * (fejerG P K ((b : ℝ) - x.2) / P)
              else 0) := by
          simp_rw [sum_add_distrib, ← mul_sum]; rfl
      _ ≤ (2 * Real.pi / qK) * MF + (lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK) :=
          add_le_add le_rfl hfar_bd
  -- 4. Combine Ramanujan sum + MF_lb + MFd_diff to prove 1 ≤ B.card * lg^2 * rhoVal
  have hrew_rho : rhoVal = (∑ q ∈ Icc 1 Q₀,
      if hq0 : q = 0 then (0 : ℂ) else
      letI : NeZero q := ⟨hq0⟩
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (primCard q : ℝ) : ℝ) : ℂ) *
      (∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
        e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) *
          MFd ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)
              ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋))).re := by
    simp only [rhoVal, mul_sum]
    congr 1; refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq0 : q ≠ 0 := by omega
    simp only [dif_neg hq0]
    letI : NeZero q := ⟨hq0⟩
    rw [mul_sum]
    refine sum_congr rfl fun ab _ => ?_
    have hi := hinner_eq q hq1 ab.1 ab.2
    dsimp only at hi
    simp_rw [← mul_sum]
    rw [mul_left_comm]
    simp only [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
    exact congr_arg (fun z : ℂ => (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) * z) hi
  let errQ : ℕ → ℂ := fun q =>
    if hq0 : q = 0 then 0 else
    letI : NeZero q := ⟨hq0⟩
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (primCard q : ℝ) : ℝ) : ℂ) *
    ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
      e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) *
        (MFd ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)
             ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋) - (MF : ℂ))
  let mainSum : ℝ := ∑ q ∈ Icc 1 Q₀,
    if hq0 : q = 0 then 0 else
    letI : NeZero q := ⟨hq0⟩
    (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (primCard q : ℝ)) * MF
  have hrho_split : rhoVal = mainSum + (∑ q ∈ Icc 1 Q₀, errQ q).re := by
    rw [hrew_rho, show mainSum = ((mainSum : ℝ) : ℂ).re by simp, ← Complex.add_re]
    congr 1; simp only [mainSum, errQ, Complex.ofReal_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq0 : q ≠ 0 := by omega
    simp only [dif_neg hq0]
    letI : NeZero q := ⟨hq0⟩
    have hram : ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
        e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) = (ArithmeticFunction.moebius q : ℂ) := by
      have h1 := ramanujan_sum_prim q hq1 x (hB_cop x hx q hq)
      rwa [← sum_product', ← sum_filter] at h1
    have hsplit : ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
        e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) *
          MFd ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)
              ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋) =
        (∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
          e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2))) * (MF : ℂ) +
        ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
          e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) *
            (MFd ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)
                 ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋) - (MF : ℂ)) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun ab _ => by ring
    rw [hsplit, hram, mul_add]
    push_cast; ring
  have hMF_nn : 0 ≤ MF := sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hμ_nn (a, b)) (div_nonneg (fejerG_nonneg P K _) hPpos.le))
      (div_nonneg (fejerG_nonneg P K _) hPpos.le)
  have hmain_ge : MF ≤ mainSum := by
    have h1mem : (1 : ℕ) ∈ Icc 1 Q₀ := mem_Icc.mpr ⟨le_refl 1, hQ₀pos_n⟩
    have h1term : (if hq0 : (1 : ℕ) = 0 then (0 : ℝ) else
        letI : NeZero 1 := ⟨hq0⟩
        (((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 / (primCard 1 : ℝ)) * MF) = MF := by
      simp [primCard]
    calc MF = _ := h1term.symm
      _ ≤ mainSum := single_le_sum (f := fun q => if hq0 : q = 0 then (0 : ℝ) else
          letI : NeZero q := ⟨hq0⟩
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (primCard q : ℝ)) * MF)
          (fun q hq => by
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            rw [dif_neg (by omega : q ≠ 0)]
            letI : NeZero q := ⟨by omega⟩
            exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hMF_nn) h1mem
  have herr_le : ‖∑ q ∈ Icc 1 Q₀, errQ q‖ ≤
      (Q₀ : ℝ) * ((2 * Real.pi / qK) * MF + (lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)) := by
    set E : ℝ := (2 * Real.pi / qK) * MF + (lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)
    have hE_nn : 0 ≤ E := by have := Real.pi_pos; positivity
    have hq_bd : ∀ q ∈ Icc 1 Q₀, ‖errQ q‖ ≤ E := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq0 : q ≠ 0 := by omega
      simp only [errQ, dif_neg hq0]
      letI : NeZero q := ⟨hq0⟩
      have hcard_eq : ((range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1)).card =
          primCard q := by
        simp only [primCard]
        refine card_bij (fun ab _ => ((ab.1 : ZMod q), (ab.2 : ZMod q))) ?_ ?_ ?_
        · intro ab hab
          have ⟨hmem, hg⟩ := mem_filter.mp hab
          have ⟨h1, h2⟩ := mem_product.mp hmem; rw [mem_range] at h1 h2
          exact mem_filter.mpr ⟨mem_univ _, by
            simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; exact hg⟩
        · intro a ha b hb hab
          have ⟨ha1, ha2⟩ := mem_product.mp (mem_filter.mp ha).1; rw [mem_range] at ha1 ha2
          have ⟨hb1, hb2⟩ := mem_product.mp (mem_filter.mp hb).1; rw [mem_range] at hb1 hb2
          have h1 := congr_arg (fun p : ZMod q × ZMod q => p.1.val) hab
          have h2 := congr_arg (fun p : ZMod q × ZMod q => p.2.val) hab
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
            Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h1 h2
          exact Prod.ext h1 h2
        · intro u hu
          have hg := (mem_filter.mp hu).2
          exact ⟨(u.1.val, u.2.val), mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_range.mpr (ZMod.val_lt u.1), mem_range.mpr (ZMod.val_lt u.2)⟩, hg⟩,
            Prod.ext (ZMod.natCast_zmod_val u.1) (ZMod.natCast_zmod_val u.2)⟩
      have hmoeb : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
      have hppos : (0 : ℝ) < primCard q := Nat.cast_pos.mpr (primCard_pos q hq1)
      set S_ab : ℂ := ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
        e1 q (-((ab.1 : ℝ) * x.1 + (ab.2 : ℝ) * x.2)) *
          (MFd ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)
               ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋) - (MF : ℂ))
      have hS_bd : ‖S_ab‖ ≤ (primCard q : ℝ) * E := by
        calc ‖S_ab‖
            ≤ ∑ ab ∈ _, ‖e1 q _ * (MFd _ _ - (MF : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _ab ∈ _, E := sum_le_sum fun ab _ => by
              rw [norm_mul, norm_e1, one_mul]
              exact hMFd_diff _ _ (round_shift_bounds ab.1 P q hq1) (round_shift_bounds ab.2 P q hq1)
          _ = ((primCard q : ℝ) * E) := by rw [sum_const, nsmul_eq_mul, hcard_eq]
      calc ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (primCard q : ℝ) : ℝ) : ℂ) * S_ab‖
          = |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (primCard q : ℝ) * ‖S_ab‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hppos]
        _ ≤ (1 / (primCard q : ℝ)) * ((primCard q : ℝ) * E) :=
            mul_le_mul (div_le_div_of_nonneg_right hmoeb hppos.le) hS_bd (norm_nonneg _) (by positivity)
        _ = E := by field_simp [hppos.ne']
    calc ‖∑ q ∈ Icc 1 Q₀, errQ q‖
        ≤ ∑ q ∈ Icc 1 Q₀, ‖errQ q‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Icc 1 Q₀, E := sum_le_sum hq_bd
      _ = (Q₀ : ℝ) * E := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp [Nat.add_sub_cancel]
  have hre_ge : -‖∑ q ∈ Icc 1 Q₀, errQ q‖ ≤ (∑ q ∈ Icc 1 Q₀, errQ q).re := by
    have := Complex.abs_re_le_norm (∑ q ∈ Icc 1 Q₀, errQ q)
    linarith [(abs_le.mp this).1]
  have hQ₀_over_qK : (Q₀ : ℝ) * (2 * Real.pi / qK) ≤ 1 / 2 := by
    have hqK_val : qK = (2 : ℝ) ^ (5000 * U) := rfl
    have hQ₀_val : (Q₀ : ℝ) = (2 : ℝ) ^ (1000 * U) := by rw [hQ₀]; push_cast; rfl
    rw [hqK_val, hQ₀_val]
    have hpow : (2 : ℝ) ^ (5000 * U) = (2 : ℝ) ^ (1000 * U) * (2 : ℝ) ^ (4000 * U) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, show (2 : ℝ) ^ (1000 * U) * (2 * Real.pi / ((2 : ℝ) ^ (1000 * U) * (2 : ℝ) ^ (4000 * U))) =
        2 * Real.pi / (2 : ℝ) ^ (4000 * U) by
          field_simp [show (2 : ℝ) ^ (1000 * U) ≠ 0 by positivity, show (2 : ℝ) ^ (4000 * U) ≠ 0 by positivity]]
    rw [div_le_iff₀ (by positivity)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4000 * U) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (4000 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsq_term : (B.card : ℝ) * (lg : ℝ) ^ 2 * ((Q₀ : ℝ) * ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK))) ≤ 1 := by
    have hsqrt_qK : Real.sqrt qK = (2 : ℝ) ^ (2500 * U) := by
      rw [show qK = ((2 : ℝ) ^ (2500 * U)) ^ 2 by rw [show qK = (2 : ℝ) ^ (5000 * U) from rfl, ← pow_mul]; congr 1; ring,
        Real.sqrt_sq (by positivity)]
    have hQ₀_val : (Q₀ : ℝ) = (2 : ℝ) ^ (1000 * U) := by rw [hQ₀]; push_cast; rfl
    have hB_le : (B.card : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hB_card
    calc (B.card : ℝ) * (lg : ℝ) ^ 2 * ((Q₀ : ℝ) * ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)))
        ≤ (X : ℝ) ^ 2 * (lg : ℝ) ^ 2 * ((Q₀ : ℝ) * ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK))) := by
          gcongr
      _ = (Q₀ : ℝ) * (lg : ℝ) ^ 3 / Real.sqrt qK := by field_simp [hXpos.ne', (show Real.sqrt qK ≠ 0 by positivity)]
      _ ≤ (2 : ℝ) ^ (1000 * U) * (2 : ℝ) ^ (500 * U) / (2 : ℝ) ^ (2500 * U) := by
          rw [hQ₀_val, hsqrt_qK]; gcongr
      _ = (2 : ℝ) ^ (1500 * U) / (2 : ℝ) ^ (2500 * U) := by rw [← pow_add]; congr 2; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrho_lb : (1 / 2 : ℝ) * MF - (Q₀ : ℝ) * ((lg : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt qK)) ≤ rhoVal := by
    have h1 : (Q₀ : ℝ) * (2 * Real.pi / qK) * MF ≤ (1 / 2 : ℝ) * MF :=
      mul_le_mul_of_nonneg_right hQ₀_over_qK hMF_nn
    linarith [hrho_split, hmain_ge, hre_ge, herr_le]
  have hmul_lb := mul_le_mul_of_nonneg_left hrho_lb (by positivity : (0 : ℝ) ≤ (B.card : ℝ) * (lg : ℝ) ^ 2)
  linarith [hMF_lb, hsq_term, hmul_lb]

private lemma int_gcd_shift_eq (a b t₁ t₂ : ℤ) (q : ℕ) :
    Int.gcd (Int.gcd (a + t₁ * q) (b + t₂ * q)) q = Int.gcd (Int.gcd a b) q := by
  have hdvd : ∀ d : ℕ, d ∣ Int.gcd (Int.gcd (a + t₁ * q) (b + t₂ * q)) q ↔ d ∣ Int.gcd (Int.gcd a b) q := by
    intro d
    have hiff : ∀ x y : ℤ, (d : ℤ) ∣ Int.gcd x y ↔ (d : ℤ) ∣ x ∧ (d : ℤ) ∣ y := by
      intro x y; constructor
      · intro h; exact ⟨dvd_trans h (Int.gcd_dvd_left x y), dvd_trans h (Int.gcd_dvd_right x y)⟩
      · rintro ⟨hx, hy⟩; exact Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd (Int.natCast_dvd.mp hx) (Int.natCast_dvd.mp hy))
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast, hiff, hiff, hiff, hiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hq⟩
      exact ⟨⟨by simpa using dvd_sub h1 (dvd_mul_of_dvd_right hq t₁),
              by simpa using dvd_sub h2 (dvd_mul_of_dvd_right hq t₂)⟩, hq⟩
    · rintro ⟨⟨h1, h2⟩, hq⟩
      exact ⟨⟨dvd_add h1 (dvd_mul_of_dvd_right hq t₁), dvd_add h2 (dvd_mul_of_dvd_right hq t₂)⟩, hq⟩
  exact Nat.dvd_antisymm ((hdvd _).mp (dvd_refl _)) ((hdvd _).mpr (dvd_refl _))

private lemma round_coord_bd {P q K₀ x : ℕ} {a ax' : ℤ} (hq1 : 1 ≤ q)
    (ha_div : a = ax' + (a / q) * q) (hle : |(q : ℤ) * x - a * P| ≤ K₀ * q) :
    |(x : ℤ) - (a / q) * P - ⌊(ax' : ℝ) * P / q + 1 / 2⌋| ≤ (K₀ : ℤ) + 1 := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hfl1 : (⌊(ax' : ℝ) * P / q + 1 / 2⌋ : ℝ) ≤ (ax' : ℝ) * P / q + 1 / 2 := Int.floor_le _
  have hfl2 : (ax' : ℝ) * P / q + 1 / 2 < (⌊(ax' : ℝ) * P / q + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hδ : |(ax' : ℝ) * P / q - (⌊(ax' : ℝ) * P / q + 1 / 2⌋ : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |(x : ℝ) - (a : ℝ) * P / q| ≤ K₀ := by
    have ha' : |(q : ℝ) * x - (a : ℝ) * P| ≤ (K₀ : ℝ) * q := by exact_mod_cast hle
    rw [show (x : ℝ) - (a : ℝ) * P / q = ((q : ℝ) * x - (a : ℝ) * P) / q by
      field_simp [hqp.ne'], abs_div, abs_of_pos hqp]
    exact (div_le_iff₀ hqp).mpr ha'
  have ha_r : (a : ℝ) * P / q = (ax' : ℝ) * P / q + ((a / q : ℤ) : ℝ) * P := by
    have : (a : ℝ) = (ax' : ℝ) + ((a / q : ℤ) : ℝ) * q := by exact_mod_cast ha_div
    rw [this]; field_simp [hqp.ne']
  set w : ℤ := (x : ℤ) - (a / q) * P - ⌊(ax' : ℝ) * P / q + 1 / 2⌋
  have hw_r : |(w : ℝ)| ≤ (K₀ : ℝ) + 1 / 2 := by
    have : (w : ℝ) = ((x : ℝ) - (a : ℝ) * P / q) +
        ((ax' : ℝ) * P / q - ⌊(ax' : ℝ) * P / q + 1 / 2⌋) := by simp only [w]; push_cast; linarith
    rw [this]; linarith [abs_add_le ((x : ℝ) - (a : ℝ) * P / q)
      ((ax' : ℝ) * P / q - ⌊(ax' : ℝ) * P / q + 1 / 2⌋)]
  exact abs_le.mpr ⟨by exact_mod_cast (by linarith [(abs_le.mp hw_r).1] : -((K₀ : ℝ) + 1) ≤ w),
    by exact_mod_cast (by linarith [(abs_le.mp hw_r).2] : (w : ℝ) ≤ (K₀ : ℝ) + 1)⟩

set_option maxHeartbeats 2000000 in
open Classical in
private lemma four_region_parseval {X P Q Q₀ K K₀ lg U s₀ : ℕ} [NeZero P]
    (hP : P = 4 * X) (hX16 : 16 ≤ X) (hU : 100 ≤ U) (hlg1 : 1 ≤ lg) (hs₀ : 1 ≤ s₀)
    (hK : K = 2 ^ (20000 * U)) (hQ₀ : Q₀ = 2 ^ (1000 * U)) (hK₀ : K₀ = 2 ^ (1000 * U))
    (hQ₀_le_Q : Q₀ ≤ Q) (hsep : 4 * K * Q ^ 2 < P)
    (B : Finset (ℕ × ℕ)) (hB_card : B.card ≤ X ^ 2) (hB_pos : 0 < B.card)
    (hB_sub : ∀ x ∈ B, x.1 < P ∧ x.2 < P)
    (hlg_bd : (lg : ℝ) ^ (8 * s₀ + 4) ≤ (2 : ℝ) ^ U)
    (μ : ℕ × ℕ → ℝ) (hμ_nn : ∀ y, 0 ≤ μ y)
    (hμ_l2 : ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b)) ^ 2 ≤ (lg : ℝ) ^ 2 / (X : ℝ) ^ 2)
    (dec : ℝ) (hdec_nn : 0 ≤ dec)
    (hdec_budget : 2000 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 ≤ ((lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))⁻¹)
    (hdec :
      let eR (β : ℝ × ℝ) : ℂ :=
        ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β.1 * a + β.2 * b))
      ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ a b : ℤ, Int.gcd (Int.gcd a b) q = 1 →
        ∀ r : ZMod P × ZMod P, |(q : ℤ) * r.1.val - a * P| ≤ K * q → |(q : ℤ) * r.2.val - b * P| ≤ K * q →
          ‖eR (r.1.val / P, r.2.val / P) -
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              eR (r.1.val / P - a / q, r.2.val / P - b / q)‖ ≤ dec * q ^ 2)
    (hminor :
      let maj_tight := (univ : Finset (ZMod P × ZMod P)).filter fun r =>
        ∃ q ∈ Icc 1 Q, ∃ a₁ a₂ : ℤ, Int.gcd (Int.gcd a₁ a₂) q = 1 ∧
          |(q : ℤ) * r.1.val - a₁ * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - a₂ * P| ≤ K₀ * q
      let e (r : ZMod P × ZMod P) : ℂ :=
        ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * a + r.2.val * b : ℕ) : ℂ) / P))
      (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖e r‖ ^ 2 ≤ (lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U))) :
    let eR (β : ℝ × ℝ) : ℂ :=
      ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β.1 * a + β.2 * b))
    let ρ (x : ℕ × ℕ) : ℝ := ((1 / (P : ℂ) ^ 2) *
      ∑ q ∈ Icc 1 Q₀, if hq0 : q = 0 then 0 else
        letI : NeZero q := ⟨hq0⟩
        ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) *
          ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
            (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
            eR (((u : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                ((v : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
            e1 P (-(((⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                    ((⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))).re
    ∑ x ∈ B, (μ x - ρ x) ^ 2 ≤ ((1 / (lg : ℝ) ^ 2) ^ 2) / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by
  intro eR ρ
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_pow _ _ (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hQ₀1 : 1 ≤ Q₀ := by rw [hQ₀]; exact Nat.one_le_pow _ _ (by omega)
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; exact Nat.one_le_pow _ _ (by omega)
  have hQ1 : 1 ≤ Q := le_trans hQ₀1 hQ₀_le_Q
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hBposR : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_pos
  have hlg_pos : (0 : ℝ) < lg := Nat.cast_pos.mpr (by omega)
  have hK₀_le_K : K₀ + 2 ≤ K := by
    rw [hK₀, hK]
    have h1 : 2 ^ (1000 * U) * 2 ≤ 2 ^ (20000 * U) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ≤ 2 ^ (1000 * U) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (1000 * U) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2K_lt_P : 2 * K < P := by
    have hQ1sq : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ1
    nlinarith [hsep]
  -- Define μC, ρHat, ρC, maj₀, maj_tight
  let μC : ZMod P × ZMod P → ℂ := fun x => (μ (x.1.val, x.2.val) : ℂ)
  let rOf (q a b : ℕ) (u v : ℤ) : ZMod P × ZMod P :=
    ((((⌊(a : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ZMod P)),
     (((⌊(b : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ZMod P)))
  let prim (q : ℕ) : Finset (ℕ × ℕ) :=
    (range q ×ˢ range q).filter fun ab => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1
  let boxK : Finset (ℤ × ℤ) := Icc (-(K - 1 : ℤ)) (K - 1 : ℤ) ×ˢ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ)
  let maj₀ : Finset (ZMod P × ZMod P) :=
    (Icc 1 Q₀).biUnion fun q => (prim q).biUnion fun ab => boxK.image fun uv => rOf q ab.1 ab.2 uv.1 uv.2
  let maj_tight : Finset (ZMod P × ZMod P) := (univ : Finset (ZMod P × ZMod P)).filter fun r =>
    ∃ q ∈ Icc 1 Q, ∃ a₁ a₂ : ℤ, Int.gcd (Int.gcd a₁ a₂) q = 1 ∧
      |(q : ℤ) * r.1.val - a₁ * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - a₂ * P| ≤ K₀ * q
  let ρHat : ZMod P × ZMod P → ℂ := fun r =>
    ∑ q ∈ Icc 1 Q₀, if hq0 : q = 0 then 0 else
      letI : NeZero q := ⟨hq0⟩
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) *
      ∑ ab ∈ prim q, ∑ uv ∈ boxK,
        if r = rOf q ab.1 ab.2 uv.1 uv.2 then
          (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
              ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
        else 0
  let ρC : ZMod P × ZMod P → ℂ := fun x =>
    (1 / (P : ℂ) ^ 2) * ∑ r : ZMod P × ZMod P, ρHat r *
      e1 P (-((r.1.val : ℝ) * (x.1.val : ℝ) + (r.2.val : ℝ) * (x.2.val : ℝ)))
  -- ρC.re matches ρ on all x ∈ range P ×ˢ range P
  have hρC_re : ∀ x ∈ B, (ρC (x.1, x.2)).re = ρ x := by
    intro x hx
    have ⟨hx1, hx2⟩ := hB_sub x hx
    have hval1 : (x.1 : ZMod P).val = x.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx1]
    have hval2 : (x.2 : ZMod P).val = x.2 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx2]
    congr 1; simp only [ρC, ρHat, ρ, hval1, hval2]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · letI : NeZero q := ⟨hq0⟩
      simp only [dif_neg hq0, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun ab _ => ?_
      rw [sum_comm]
      have hbox : ∑ uv ∈ boxK, ∑ r : ZMod P × ZMod P,
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              (if r = rOf q ab.1 ab.2 uv.1 uv.2 then
                (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
                eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                    ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
              else 0) * e1 P (-((r.1.val : ℝ) * x.1 + (r.2.val : ℝ) * x.2)) =
          ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              ((((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
              eR (((u : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                  ((v : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
              e1 P (-(((⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                      ((⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))) := by
        refine Eq.trans ?_ (sum_product' (Icc (-(K - 1 : ℤ)) (K - 1 : ℤ)) (Icc (-(K - 1 : ℤ)) (K - 1 : ℤ)) _)
        refine Finset.sum_congr (rfl : boxK = _) fun uv _ => ?_
        have hsum_ite : ∑ r : ZMod P × ZMod P,
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              (if r = rOf q ab.1 ab.2 uv.1 uv.2 then
                (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
                eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                    ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
              else 0) * e1 P (-((r.1.val : ℝ) * x.1 + (r.2.val : ℝ) * x.2)) =
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              ((((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
              eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                  ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
              e1 P (-(((rOf q ab.1 ab.2 uv.1 uv.2).1.val : ℝ) * x.1 +
                      ((rOf q ab.1 ab.2 uv.1 uv.2).2.val : ℝ) * x.2))) := by
          trans ∑ r : ZMod P × ZMod P,
              if r = rOf q ab.1 ab.2 uv.1 uv.2 then
                ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
                  ((((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
                  eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                      ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
                  e1 P (-((r.1.val : ℝ) * x.1 + (r.2.val : ℝ) * x.2)))
              else 0
          · refine sum_congr rfl fun r _ => by split_ifs <;> ring
          · rw [sum_ite_eq' univ (rOf q ab.1 ab.2 uv.1 uv.2)
              (fun r => ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
                ((((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
                eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                    ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
                e1 P (-((r.1.val : ℝ) * x.1 + (r.2.val : ℝ) * x.2)))), if_pos (mem_univ _)]
        rw [hsum_ite]; congr 2
        have hmod1 : (((rOf q ab.1 ab.2 uv.1 uv.2).1.val : ℤ)) ≡ ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + uv.1 [ZMOD P] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [rOf]
        have hmod2 : (((rOf q ab.1 ab.2 uv.1 uv.2).2.val : ℤ)) ≡ ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + uv.2 [ZMOD P] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [rOf]
        obtain ⟨k1, hk1⟩ := Int.modEq_iff_dvd.mp hmod1
        obtain ⟨k2, hk2⟩ := Int.modEq_iff_dvd.mp hmod2
        refine e1_mod_int P _ _ (k1 * x.1 + k2 * x.2) ?_
        have h1 : (⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + uv.1 : ℝ) - ((rOf q ab.1 ab.2 uv.1 uv.2).1.val : ℝ) = (k1 : ℝ) * P := by
          exact_mod_cast (by linarith : ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + uv.1 - ((rOf q ab.1 ab.2 uv.1 uv.2).1.val : ℤ) = k1 * P)
        have h2 : (⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + uv.2 : ℝ) - ((rOf q ab.1 ab.2 uv.1 uv.2).2.val : ℝ) = (k2 : ℝ) * P := by
          exact_mod_cast (by linarith : ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + uv.2 - ((rOf q ab.1 ab.2 uv.1 uv.2).2.val : ℤ) = k2 * P)
        push_cast; linear_combination (x.1 : ℝ) * h1 + (x.2 : ℝ) * h2
      simpa only [mul_sum] using hbox
  -- Helper: eR agrees with dft2 P μC, and eR shifts by integers are invariant
  have hdft_eq : ∀ r : ZMod P × ZMod P, dft2 P μC r =
      ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * a + r.2.val * b : ℕ) : ℂ) / P)) :=
    fun r => dft2_eq_sum_range P μ r
  have heR_eq_dft : ∀ r : ZMod P × ZMod P, eR (r.1.val / P, r.2.val / P) = dft2 P μC r := by
    intro r; rw [hdft_eq]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    congr 2; push_cast; ring
  have heR_shift_int : ∀ (β₁ β₂ : ℝ) (t₁ t₂ : ℤ), eR (β₁ + t₁, β₂ + t₂) = eR (β₁, β₂) := by
    intro β₁ β₂ t₁ t₂
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    congr 1
    have : 2 * Real.pi * Complex.I * (((β₁ + t₁ : ℝ) : ℂ) * a + ((β₂ + t₂ : ℝ) : ℂ) * b) =
        2 * Real.pi * Complex.I * ((β₁ : ℂ) * a + (β₂ : ℂ) * b) +
          (((t₁ * a + t₂ * b : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Helper: for any (q, a, b, u, v), r = rOf q a b u v yields a coprime integer approximation (a', b')
  have hrep_approx : ∀ (q a b : ℕ) (u v : ℤ), 1 ≤ q → q ≤ Q →
      Nat.gcd (Nat.gcd a b) q = 1 → |u| ≤ (K : ℤ) - 1 → |v| ≤ (K : ℤ) - 1 →
      let r := rOf q a b u v
      ∃ a' b' : ℤ, Int.gcd (Int.gcd a' b') q = 1 ∧
        |(q : ℤ) * r.1.val - a' * P| ≤ K * q ∧ |(q : ℤ) * r.2.val - b' * P| ≤ K * q ∧
        eR (r.1.val / P - a' / q, r.2.val / P - b' / q) =
          eR (((u : ℝ) - ((a : ℝ) * P / q - ⌊(a : ℝ) * P / q + 1 / 2⌋)) / P,
              ((v : ℝ) - ((b : ℝ) * P / q - ⌊(b : ℝ) * P / q + 1 / 2⌋)) / P) := by
    intro q a b u v hq1 hqQ hg hu hv r
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hmod1 : (r.1.val : ℤ) ≡ ⌊(a : ℝ) * P / q + 1 / 2⌋ + u [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [r, rOf]
    have hmod2 : (r.2.val : ℤ) ≡ ⌊(b : ℝ) * P / q + 1 / 2⌋ + v [ZMOD P] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [r, rOf]
    obtain ⟨t1, ht1⟩ := Int.modEq_iff_dvd.mp hmod1.symm
    obtain ⟨t2, ht2⟩ := Int.modEq_iff_dvd.mp hmod2.symm
    let a' : ℤ := (a : ℤ) + t1 * q
    let b' : ℤ := (b : ℤ) + t2 * q
    refine ⟨a', b', ?_, ?_, ?_, ?_⟩
    · rw [show a' = (a : ℤ) + t1 * q from rfl, show b' = (b : ℤ) + t2 * q from rfl, int_gcd_shift_eq]
      exact hg
    · have hδ := round_shift_bounds a P q hq1
      have hreal : (q : ℝ) * r.1.val - (a' : ℝ) * P =
          ((u : ℝ) - ((a : ℝ) * P / q - ⌊(a : ℝ) * P / q + 1 / 2⌋)) * q := by
        have ht1R : (r.1.val : ℝ) = (⌊(a : ℝ) * P / q + 1 / 2⌋ : ℝ) + u + t1 * P := by
          exact_mod_cast (by linarith : (r.1.val : ℤ) = ⌊(a : ℝ) * P / q + 1 / 2⌋ + u + t1 * P)
        have ha'R : (a' : ℝ) = (a : ℝ) + t1 * q := by exact_mod_cast rfl
        rw [ht1R, ha'R]; field_simp [hqpos.ne']; ring
      have habs : |(q : ℝ) * r.1.val - (a' : ℝ) * P| ≤ (K : ℝ) * q := by
        rw [hreal, abs_mul, abs_of_pos hqpos]
        have huR : |(u : ℝ)| ≤ (K : ℝ) - 1 := by exact_mod_cast hu
        have htri := abs_sub (u : ℝ) ((a : ℝ) * P / q - ⌊(a : ℝ) * P / q + 1 / 2⌋)
        exact mul_le_mul_of_nonneg_right (by linarith) hqpos.le
      exact_mod_cast habs
    · have hδ := round_shift_bounds b P q hq1
      have hreal : (q : ℝ) * r.2.val - (b' : ℝ) * P =
          ((v : ℝ) - ((b : ℝ) * P / q - ⌊(b : ℝ) * P / q + 1 / 2⌋)) * q := by
        have ht2R : (r.2.val : ℝ) = (⌊(b : ℝ) * P / q + 1 / 2⌋ : ℝ) + v + t2 * P := by
          exact_mod_cast (by linarith : (r.2.val : ℤ) = ⌊(b : ℝ) * P / q + 1 / 2⌋ + v + t2 * P)
        have hb'R : (b' : ℝ) = (b : ℝ) + t2 * q := by exact_mod_cast rfl
        rw [ht2R, hb'R]; field_simp [hqpos.ne']; ring
      have habs : |(q : ℝ) * r.2.val - (b' : ℝ) * P| ≤ (K : ℝ) * q := by
        rw [hreal, abs_mul, abs_of_pos hqpos]
        have hvR : |(v : ℝ)| ≤ (K : ℝ) - 1 := by exact_mod_cast hv
        have htri := abs_sub (v : ℝ) ((b : ℝ) * P / q - ⌊(b : ℝ) * P / q + 1 / 2⌋)
        exact mul_le_mul_of_nonneg_right (by linarith) hqpos.le
      exact_mod_cast habs
    · have h1 : (r.1.val : ℝ) / P - (a' : ℝ) / q =
          ((u : ℝ) - ((a : ℝ) * P / q - ⌊(a : ℝ) * P / q + 1 / 2⌋)) / P := by
        have ht1R : (r.1.val : ℝ) = (⌊(a : ℝ) * P / q + 1 / 2⌋ : ℝ) + u + t1 * P := by
          exact_mod_cast (by linarith : (r.1.val : ℤ) = ⌊(a : ℝ) * P / q + 1 / 2⌋ + u + t1 * P)
        have ha'R : (a' : ℝ) = (a : ℝ) + t1 * q := by exact_mod_cast rfl
        rw [ht1R, ha'R]; field_simp [hPpos.ne', hqpos.ne']; ring
      have h2 : (r.2.val : ℝ) / P - (b' : ℝ) / q =
          ((v : ℝ) - ((b : ℝ) * P / q - ⌊(b : ℝ) * P / q + 1 / 2⌋)) / P := by
        have ht2R : (r.2.val : ℝ) = (⌊(b : ℝ) * P / q + 1 / 2⌋ : ℝ) + v + t2 * P := by
          exact_mod_cast (by linarith : (r.2.val : ℤ) = ⌊(b : ℝ) * P / q + 1 / 2⌋ + v + t2 * P)
        have hb'R : (b' : ℝ) = (b : ℝ) + t2 * q := by exact_mod_cast rfl
        rw [ht2R, hb'R]; field_simp [hPpos.ne', hqpos.ne']; ring
      rw [h1, h2]
  -- Uniqueness of representation on maj₀ gives ρHat r collapse
  have hmem_boxK : ∀ uv ∈ boxK, |uv.1| < (K : ℤ) ∧ |uv.2| < (K : ℤ) ∧ |uv.1| ≤ (K : ℤ) - 1 ∧ |uv.2| ≤ (K : ℤ) - 1 := by
    intro uv huv
    have ⟨hu_m, hv_m⟩ := mem_product.mp huv
    have ⟨hu1, hu2⟩ := mem_Icc.mp hu_m
    have ⟨hv1, hv2⟩ := mem_Icc.mp hv_m
    have h1 : |uv.1| ≤ (K : ℤ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |uv.2| ≤ (K : ℤ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith, h1, h2⟩
  have hρHat_at : ∀ q (hq : q ∈ Icc 1 Q₀), ∀ ab ∈ prim q, ∀ uv ∈ boxK,
      letI : NeZero q := ⟨by have hq1 := (mem_Icc.mp hq).1; omega⟩
      ρHat (rOf q ab.1 ab.2 uv.1 uv.2) =
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) *
        (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
        eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
            ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) := by
    intro q hq ab hab uv huv
    have hq_b : 1 ≤ q ∧ q ≤ Q := ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 hQ₀_le_Q⟩
    have ⟨hab_r, hab_g⟩ := mem_filter.mp hab
    have ⟨ha_lt, hb_lt⟩ := mem_product.mp hab_r; rw [mem_range] at ha_lt hb_lt
    have ⟨hu_m, hv_m⟩ := mem_product.mp huv
    have hu_abs : |uv.1| < K := abs_lt.mpr ⟨by have := (mem_Icc.mp hu_m).1; omega, by have := (mem_Icc.mp hu_m).2; omega⟩
    have hv_abs : |uv.2| < K := abs_lt.mpr ⟨by have := (mem_Icc.mp hv_m).1; omega, by have := (mem_Icc.mp hv_m).2; omega⟩
    have huniq : ∀ q' ∈ Icc 1 Q₀, ∀ ab' ∈ prim q', ∀ uv' ∈ boxK,
        rOf q ab.1 ab.2 uv.1 uv.2 = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 →
        q' = q ∧ ab' = ab ∧ uv' = uv := by
      intro q' hq' ab' hab' uv' huv' heq
      have hq'_b : 1 ≤ q' ∧ q' ≤ Q := ⟨(mem_Icc.mp hq').1, le_trans (mem_Icc.mp hq').2 hQ₀_le_Q⟩
      have ⟨hab'_r, hab'_g⟩ := mem_filter.mp hab'
      have ⟨ha'_lt, hb'_lt⟩ := mem_product.mp hab'_r; rw [mem_range] at ha'_lt hb'_lt
      have ⟨hu'_m, hv'_m⟩ := mem_product.mp huv'
      have hu'_abs : |uv'.1| < K := abs_lt.mpr ⟨by have := (mem_Icc.mp hu'_m).1; omega, by have := (mem_Icc.mp hu'_m).2; omega⟩
      have hv'_abs : |uv'.2| < K := abs_lt.mpr ⟨by have := (mem_Icc.mp hv'_m).1; omega, by have := (mem_Icc.mp hv'_m).2; omega⟩
      have ⟨e1, e2, e3, e4, e5⟩ := maj_pair_inj hK1 hsep hq_b hq'_b ha_lt hb_lt ha'_lt hb'_lt
        hab_g hab'_g hu_abs hv_abs hu'_abs hv'_abs (congr_arg Prod.fst heq) (congr_arg Prod.snd heq)
      exact ⟨e1.symm, Prod.ext e2.symm e3.symm, Prod.ext e4.symm e5.symm⟩
    simp only [ρHat]
    have hq_eq : ∑ q' ∈ Icc 1 Q₀, (if hq0 : q' = 0 then (0 : ℂ) else
        letI : NeZero q' := ⟨hq0⟩
        ((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (primCard q' : ℂ) *
        ∑ ab' ∈ prim q', ∑ uv' ∈ boxK, if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 then
          (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q' - ⌊(ab'.1 : ℝ) * P / q' + 1 / 2⌋)) / P,
              ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q' - ⌊(ab'.2 : ℝ) * P / q' + 1 / 2⌋)) / P)
        else 0) =
        if hq0 : q = 0 then 0 else
        letI : NeZero q := ⟨hq0⟩
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
        ∑ ab' ∈ prim q, ∑ uv' ∈ boxK, if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q ab'.1 ab'.2 uv'.1 uv'.2 then
          (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q - ⌊(ab'.1 : ℝ) * P / q + 1 / 2⌋)) / P,
              ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q - ⌊(ab'.2 : ℝ) * P / q + 1 / 2⌋)) / P)
        else 0 := by
      refine sum_eq_single_of_mem q hq fun q' hq' hne => ?_
      by_cases h0 : q' = 0
      · simp [h0]
      · simp only [dif_neg h0]
        have hzero : ∑ ab' ∈ prim q', ∑ uv' ∈ boxK,
            (if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 then
              (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
              eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q' - ⌊(ab'.1 : ℝ) * P / q' + 1 / 2⌋)) / P,
                  ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q' - ⌊(ab'.2 : ℝ) * P / q' + 1 / 2⌋)) / P)
            else 0) = 0 :=
          sum_eq_zero fun ab' hab' => sum_eq_zero fun uv' huv' =>
            if_neg (fun heq => hne (huniq q' hq' ab' hab' uv' huv' heq).1)
        rw [hzero, mul_zero]
    rw [hq_eq, dif_neg (by omega : q ≠ 0)]
    have hab_eq : ∑ ab' ∈ prim q, ∑ uv' ∈ boxK,
        (if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q ab'.1 ab'.2 uv'.1 uv'.2 then
          (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q - ⌊(ab'.1 : ℝ) * P / q + 1 / 2⌋)) / P,
              ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q - ⌊(ab'.2 : ℝ) * P / q + 1 / 2⌋)) / P)
        else 0) =
        ∑ uv' ∈ boxK, if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q ab.1 ab.2 uv'.1 uv'.2 then
          (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv'.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
              ((uv'.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
        else 0 :=
      sum_eq_single_of_mem ab hab fun ab' hab' hne =>
        sum_eq_zero fun uv' huv' =>
          if_neg (fun heq => hne (huniq q hq ab' hab' uv' huv' heq).2.1)
    rw [hab_eq]
    have huv_eq : ∑ uv' ∈ boxK,
        (if rOf q ab.1 ab.2 uv.1 uv.2 = rOf q ab.1 ab.2 uv'.1 uv'.2 then
          (((1 - |(uv'.1 : ℝ)| / (K : ℝ)) * (1 - |(uv'.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR (((uv'.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
              ((uv'.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
        else 0) =
        (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
        eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
            ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) := by
      rw [sum_eq_single_of_mem uv huv (fun uv' huv' hne =>
        if_neg (fun heq => hne (huniq q hq ab hab uv' huv' heq).2.2)), if_pos rfl]
    rw [huv_eq]; ring
  have hρHat_out : ∀ r ∉ maj₀, ρHat r = 0 := by
    intro r hr; simp only [ρHat]
    refine sum_eq_zero fun q hq => ?_
    by_cases h0 : q = 0
    · simp [h0]
    · simp only [dif_neg h0]
      have hz : ∑ ab ∈ prim q, ∑ uv ∈ boxK,
          (if r = rOf q ab.1 ab.2 uv.1 uv.2 then
            (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
            eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
          else 0) = 0 :=
        sum_eq_zero fun ab hab => sum_eq_zero fun uv huv =>
          if_neg (fun heq => hr (mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨ab, hab, mem_image.mpr ⟨uv, huv, heq.symm⟩⟩⟩))
      rw [hz, mul_zero]
  -- Helper: parseval upper bound on ∑ ‖dft2 P μC r‖²
  have hμC_l2 : ∑ x : ZMod P × ZMod P, ‖μC x‖ ^ 2 ≤ (lg : ℝ) ^ 2 / (X : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrew : ∑ a : ZMod P, ∑ b : ZMod P, ‖μC (a, b)‖ ^ 2 =
        ∑ a ∈ range P, ∑ b ∈ range P, (μ (a, b)) ^ 2 := by
      rw [← sum_zmod_eq_range (P := P) (fun a => ∑ b ∈ range P, (μ (a, b)) ^ 2)]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_zmod_eq_range (P := P) (fun b => (μ (a.val, b)) ^ 2)]
      refine sum_congr rfl fun b _ => ?_
      simp [μC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hrew]; exact hμ_l2
  have hpars_μ : ∑ r : ZMod P × ZMod P, ‖dft2 P μC r‖ ^ 2 ≤ (P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) := by
    rw [parseval_zmod2 P μC]
    exact mul_le_mul_of_nonneg_left hμC_l2 (sq_nonneg _)
  -- Helper: total BV term over maj₀
  have hbv_maj0 : ∑ r ∈ maj₀, (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
      then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4) ≤ 4 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by
    calc _ ≤ ∑ q ∈ Icc 1 Q₀, ∑ ab ∈ prim q, ∑ uv ∈ boxK, dec ^ 2 * (q : ℝ) ^ 4 := by
          have h1 : ∀ r ∈ maj₀,
              (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
                then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4) =
              ∑ q ∈ Icc 1 Q₀, ∑ ab ∈ prim q, ∑ uv ∈ boxK,
                if r = rOf q ab.1 ab.2 uv.1 uv.2 then dec ^ 2 * (q : ℝ) ^ 4 else 0 := by
            intro r hr
            obtain ⟨q, hq, hr1⟩ := mem_biUnion.mp hr
            obtain ⟨ab, hab, hr2⟩ := mem_biUnion.mp hr1
            obtain ⟨uv, huv, hr_eq⟩ := mem_image.mp hr2
            have hex : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2 :=
              ⟨q, hq, ab, hab, uv, huv, hr_eq.symm⟩
            simp only [dif_pos hex]
            have ⟨hq0, ab0, hab0, uv0, huv0, heq0⟩ := hex.choose_spec
            have huniq_all : ∀ q' ∈ Icc 1 Q₀, ∀ ab' ∈ prim q', ∀ uv' ∈ boxK,
                rOf q ab.1 ab.2 uv.1 uv.2 = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 →
                q' = q ∧ ab' = ab ∧ uv' = uv := by
              intro q' hq' ab' hab' uv' huv' heq
              have hq_b : 1 ≤ q ∧ q ≤ Q := ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 hQ₀_le_Q⟩
              have hq'_b : 1 ≤ q' ∧ q' ≤ Q := ⟨(mem_Icc.mp hq').1, le_trans (mem_Icc.mp hq').2 hQ₀_le_Q⟩
              have ⟨hab_r, hab_g⟩ := mem_filter.mp hab
              have ⟨ha_lt, hb_lt⟩ := mem_product.mp hab_r; rw [mem_range] at ha_lt hb_lt
              have ⟨hu_abs, hv_abs, _, _⟩ := hmem_boxK uv huv
              have ⟨hab'_r, hab'_g⟩ := mem_filter.mp hab'
              have ⟨ha'_lt, hb'_lt⟩ := mem_product.mp hab'_r; rw [mem_range] at ha'_lt hb'_lt
              have ⟨hu'_abs, hv'_abs, _, _⟩ := hmem_boxK uv' huv'
              have ⟨e1, e2, e3, e4, e5⟩ := maj_pair_inj hK1 hsep hq_b hq'_b ha_lt hb_lt ha'_lt hb'_lt
                hab_g hab'_g hu_abs hv_abs hu'_abs hv'_abs (congr_arg Prod.fst heq) (congr_arg Prod.snd heq)
              exact ⟨e1.symm, Prod.ext e2.symm e3.symm, Prod.ext e4.symm e5.symm⟩
            have hc_eq : hex.choose = q := (huniq_all hex.choose hq0 ab0 hab0 uv0 huv0 (hr_eq.trans heq0)).1
            rw [hc_eq, ← hr_eq, sum_eq_single_of_mem q hq (fun q' hq' hne =>
              sum_eq_zero fun ab' hab' => sum_eq_zero fun uv' huv' =>
                if_neg (fun heq => hne (huniq_all q' hq' ab' hab' uv' huv' heq).1)),
              sum_eq_single_of_mem ab hab (fun ab' hab' hne =>
                sum_eq_zero fun uv' huv' =>
                  if_neg (fun heq => hne (huniq_all q hq ab' hab' uv' huv' heq).2.1)),
              sum_eq_single_of_mem uv huv (fun uv' huv' hne =>
                if_neg (fun heq => hne (huniq_all q hq ab hab uv' huv' heq).2.2)),
              if_pos rfl]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_le_sum fun q _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun ab _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun uv _ => ?_
          calc ∑ r ∈ maj₀, (if r = rOf q ab.1 ab.2 uv.1 uv.2 then dec ^ 2 * (q : ℝ) ^ 4 else 0)
              ≤ ∑ r : ZMod P × ZMod P, (if r = rOf q ab.1 ab.2 uv.1 uv.2 then dec ^ 2 * (q : ℝ) ^ 4 else 0) :=
                sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> positivity)
            _ = dec ^ 2 * (q : ℝ) ^ 4 := by rw [sum_ite_eq', if_pos (mem_univ _)]
      _ ≤ ∑ q ∈ Icc 1 Q₀, (q : ℝ) ^ 2 * ((4 * (K : ℝ) ^ 2) * (dec ^ 2 * (q : ℝ) ^ 4)) := by
          refine sum_le_sum fun q _ => ?_
          have hprim_le : ((prim q).card : ℝ) ≤ (q : ℝ) ^ 2 := by
            have : (prim q).card ≤ (range q ×ˢ range q).card := card_filter_le _ _
            have : (prim q).card ≤ q ^ 2 := by simpa [sq] using this
            exact_mod_cast this
          have hbox_le : (boxK.card : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
            have : boxK.card = (2 * K - 1) ^ 2 := by
              simp only [boxK, card_product, Int.card_Icc]
              have : ((K - 1 : ℤ) + 1 - -(K - 1 : ℤ)).toNat = 2 * K - 1 := by omega
              rw [this]; ring
            rw [this]; push_cast
            have : ((2 * K - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : 2 * K - 1 ≤ 2 * K)
            nlinarith [Nat.cast_nonneg (α := ℝ) (2 * K - 1)]
          calc ∑ ab ∈ prim q, ∑ uv ∈ boxK, dec ^ 2 * (q : ℝ) ^ 4
              = ((prim q).card : ℝ) * ((boxK.card : ℝ) * (dec ^ 2 * (q : ℝ) ^ 4)) := by
                simp only [sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) ^ 2 * ((4 * (K : ℝ) ^ 2) * (dec ^ 2 * (q : ℝ) ^ 4)) :=
                mul_le_mul hprim_le (mul_le_mul_of_nonneg_right hbox_le (by positivity))
                  (by positivity) (by positivity)
      _ ≤ ∑ _q ∈ Icc 1 Q₀, 4 * (Q : ℝ) ^ 6 * (K : ℝ) ^ 2 * dec ^ 2 := by
          refine sum_le_sum fun q hq => ?_
          have hqle : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_trans (mem_Icc.mp hq).2 hQ₀_le_Q
          have hq6 : (q : ℝ) ^ 6 ≤ (Q : ℝ) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqle 6
          calc (q : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 * (dec ^ 2 * (q : ℝ) ^ 4))
              = (q : ℝ) ^ 6 * (4 * (K : ℝ) ^ 2 * dec ^ 2) := by ring
            _ ≤ (Q : ℝ) ^ 6 * (4 * (K : ℝ) ^ 2 * dec ^ 2) :=
                mul_le_mul_of_nonneg_right hq6 (by positivity)
            _ = 4 * (Q : ℝ) ^ 6 * (K : ℝ) ^ 2 * dec ^ 2 := by ring
      _ ≤ 4 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
          have hcard : ((Q₀ + 1 - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : Q₀ + 1 - 1 ≤ Q)
          calc ((Q₀ + 1 - 1 : ℕ) : ℝ) * (4 * (Q : ℝ) ^ 6 * (K : ℝ) ^ 2 * dec ^ 2)
              ≤ (Q : ℝ) * (4 * (Q : ℝ) ^ 6 * (K : ℝ) ^ 2 * dec ^ 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 4 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by ring
  -- Helper: parseval bound on region 1 (maj₀ ∩ maj_tight)
  have hR1 : ∑ r ∈ maj₀ ∩ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
      16 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
      (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
    have hpt : ∀ r ∈ maj₀ ∩ maj_tight,
        ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
        4 * (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
              then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4) +
        (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ‖dft2 P μC r‖ ^ 2 := by
      intro r hr
      have ⟨hrm0, hrmt⟩ := mem_inter.mp hr
      obtain ⟨q, hq, hr1⟩ := mem_biUnion.mp hrm0
      obtain ⟨ab, hab, hr2⟩ := mem_biUnion.mp hr1
      obtain ⟨uv, huv, hr_eq⟩ := mem_image.mp hr2
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqQ : q ≤ Q := le_trans (mem_Icc.mp hq).2 hQ₀_le_Q
      have ⟨hab_r, hab_g⟩ := mem_filter.mp hab
      have ⟨ha_lt, hb_lt⟩ := mem_product.mp hab_r; rw [mem_range] at ha_lt hb_lt
      have ⟨hu_a, hv_a, hu_le, hv_le⟩ := hmem_boxK uv huv
      have hex : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2 :=
        ⟨q, hq, ab, hab, uv, huv, hr_eq.symm⟩
      simp only [dif_pos hex]
      have ⟨hq0, ab0, hab0, uv0, huv0, heq0⟩ := hex.choose_spec
      have hq0_eq : hex.choose = q := by
        have hq_b : 1 ≤ q ∧ q ≤ Q := ⟨hq1, hqQ⟩
        have hq0_b : 1 ≤ hex.choose ∧ hex.choose ≤ Q := ⟨(mem_Icc.mp hq0).1, le_trans (mem_Icc.mp hq0).2 hQ₀_le_Q⟩
        have ⟨hab0_r, hab0_g⟩ := mem_filter.mp hab0
        have ⟨ha0_lt, hb0_lt⟩ := mem_product.mp hab0_r; rw [mem_range] at ha0_lt hb0_lt
        have ⟨hu0_a, hv0_a, _, _⟩ := hmem_boxK uv0 huv0
        have heq12 : rOf q ab.1 ab.2 uv.1 uv.2 = rOf hex.choose ab0.1 ab0.2 uv0.1 uv0.2 := hr_eq.trans heq0
        exact (maj_pair_inj hK1 hsep hq_b hq0_b ha_lt hb_lt ha0_lt hb0_lt hab_g hab0_g
          hu_a hv_a hu0_a hv0_a (congr_arg Prod.fst heq12) (congr_arg Prod.snd heq12)).1.symm
      rw [hq0_eq]
      -- Also deduce |uv.1|, |uv.2| ≤ K₀ + 1 from r ∈ maj_tight via maj_pair_inj
      obtain ⟨qt, hqt, at1, at2, hgt, hat1, hat2⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hrmt |>.2
      have hqt_b : 1 ≤ qt ∧ qt ≤ Q := ⟨(mem_Icc.mp hqt).1, (mem_Icc.mp hqt).2⟩
      have hqpos_t : (0 : ℝ) < qt := Nat.cast_pos.mpr (by omega)
      let at1' : ℕ := (at1 % (qt : ℤ)).toNat
      let at2' : ℕ := (at2 % (qt : ℤ)).toNat
      have hat1'_lt : at1' < qt := by
        have := Int.emod_nonneg at1 (by omega : (qt : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos at1 (by omega : (0 : ℤ) < qt); omega
      have hat2'_lt : at2' < qt := by
        have := Int.emod_nonneg at2 (by omega : (qt : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos at2 (by omega : (0 : ℤ) < qt); omega
      have hgcd_t : Nat.gcd (Nat.gcd at1' at2') qt = 1 := by
        have h1 : at1 = (at1' : ℤ) + (at1 / qt) * qt := by
          have := Int.emod_add_mul_ediv at1 qt
          have : (at1' : ℤ) = at1 % (qt : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg at1 (by omega))
          linarith
        have h2 : at2 = (at2' : ℤ) + (at2 / qt) * qt := by
          have := Int.emod_add_mul_ediv at2 qt
          have : (at2' : ℤ) = at2 % (qt : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg at2 (by omega))
          linarith
        have h := int_gcd_shift_eq at1' at2' (at1 / qt) (at2 / qt) qt
        rw [← h1, ← h2, hgt] at h
        simpa only [Int.gcd_natCast_natCast] using h.symm
      let ut : ℤ := (r.1.val : ℤ) - (at1 / qt) * P - ⌊(at1' : ℝ) * P / qt + 1 / 2⌋
      let vt : ℤ := (r.2.val : ℤ) - (at2 / qt) * P - ⌊(at2' : ℝ) * P / qt + 1 / 2⌋
      have hut_bd : |ut| ≤ (K₀ : ℤ) + 1 := round_coord_bd hqt_b.1 (by
        have := Int.emod_add_mul_ediv at1 qt
        have : (at1' : ℤ) = at1 % (qt : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg at1 (by omega))
        linarith) hat1
      have hvt_bd : |vt| ≤ (K₀ : ℤ) + 1 := round_coord_bd hqt_b.1 (by
        have := Int.emod_add_mul_ediv at2 qt
        have : (at2' : ℤ) = at2 % (qt : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg at2 (by omega))
        linarith) hat2
      have hrt : r = rOf qt at1' at2' ut vt := by
        apply Prod.ext
        · change r.1 = ((⌊(at1' : ℝ) * P / qt + 1 / 2⌋ + ut : ℤ) : ZMod P)
          rw [show ⌊(at1' : ℝ) * P / qt + 1 / 2⌋ + ut = (r.1.val : ℤ) - (at1 / qt) * P by simp only [ut]; ring]
          push_cast; simp
        · change r.2 = ((⌊(at2' : ℝ) * P / qt + 1 / 2⌋ + vt : ℤ) : ZMod P)
          rw [show ⌊(at2' : ℝ) * P / qt + 1 / 2⌋ + vt = (r.2.val : ℤ) - (at2 / qt) * P by simp only [vt]; ring]
          push_cast; simp
      have hreq : rOf q ab.1 ab.2 uv.1 uv.2 = rOf qt at1' at2' ut vt := hr_eq.trans hrt
      have ⟨_, _, _, huv1, huv2⟩ := maj_pair_inj hK1 hsep ⟨hq1, hqQ⟩ hqt_b ha_lt hb_lt hat1'_lt hat2'_lt
        hab_g hgcd_t hu_a hv_a
        (lt_of_le_of_lt hut_bd (by exact_mod_cast (by omega : K₀ + 1 < K)))
        (lt_of_le_of_lt hvt_bd (by exact_mod_cast (by omega : K₀ + 1 < K)))
        (congr_arg Prod.fst hreq) (congr_arg Prod.snd hreq)
      have hu_tight : |(uv.1 : ℝ)| ≤ 2 * (K₀ : ℝ) := by
        have : |uv.1| ≤ (K₀ : ℤ) + 1 := huv1 ▸ hut_bd
        exact_mod_cast (by omega : |uv.1| ≤ 2 * (K₀ : ℤ))
      have hv_tight : |(uv.2 : ℝ)| ≤ 2 * (K₀ : ℝ) := by
        have : |uv.2| ≤ (K₀ : ℤ) + 1 := huv2 ▸ hvt_bd
        exact_mod_cast (by omega : |uv.2| ≤ 2 * (K₀ : ℤ))
      letI : NeZero q := ⟨by omega⟩
      have hw_diff : |1 - (1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ))| ≤ 4 * (K₀ : ℝ) / (K : ℝ) := by
        have h1 : 0 ≤ |(uv.1 : ℝ)| / (K : ℝ) := by positivity
        have h2 : 0 ≤ |(uv.2 : ℝ)| / (K : ℝ) := by positivity
        have h3 : |(uv.1 : ℝ)| / (K : ℝ) ≤ 2 * (K₀ : ℝ) / (K : ℝ) := div_le_div_of_nonneg_right hu_tight hKpos.le
        have h4 : |(uv.2 : ℝ)| / (K : ℝ) ≤ 2 * (K₀ : ℝ) / (K : ℝ) := div_le_div_of_nonneg_right hv_tight hKpos.le
        have hprod : 0 ≤ (|(uv.1 : ℝ)| / (K : ℝ)) * (|(uv.2 : ℝ)| / (K : ℝ)) := mul_nonneg h1 h2
        have hle1_1 : |(uv.1 : ℝ)| / (K : ℝ) ≤ 1 := by
          rw [div_le_one hKpos]; exact_mod_cast (by omega : |uv.1| ≤ (K : ℤ))
        have hle1_2 : |(uv.2 : ℝ)| / (K : ℝ) ≤ 1 := by
          rw [div_le_one hKpos]; exact_mod_cast (by omega : |uv.2| ≤ (K : ℤ))
        have hnn : 0 ≤ 1 - (1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) := by nlinarith
        rw [abs_of_nonneg hnn]
        have hsum_eq : 2 * (K₀ : ℝ) / (K : ℝ) + 2 * (K₀ : ℝ) / (K : ℝ) = 4 * (K₀ : ℝ) / (K : ℝ) := by ring
        have hexp : 1 - (1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) =
            |(uv.1 : ℝ)| / (K : ℝ) + |(uv.2 : ℝ)| / (K : ℝ) -
            (|(uv.1 : ℝ)| / (K : ℝ)) * (|(uv.2 : ℝ)| / (K : ℝ)) := by ring
        linarith
      obtain ⟨a', b', hg', ha', hb', heR_eq⟩ := hrep_approx q ab.1 ab.2 uv.1 uv.2 hq1 hqQ hab_g hu_le hv_le
      rw [hr_eq] at ha' hb' heR_eq
      have hdec_r : ‖eR (r.1.val / P, r.2.val / P) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
            eR (r.1.val / P - a' / q, r.2.val / P - b' / q)‖ ≤ dec * q ^ 2 :=
        hdec q hqQ a' b' hg' r ha' hb'
      rw [heR_eq_dft, heR_eq] at hdec_r
      set rhoTilde : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
        eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
            ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
      have hρ_eq : ρHat r = (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) * rhoTilde := by
        rw [← hr_eq, hρHat_at q hq ab hab uv huv]; simp only [rhoTilde]; ring
      have hdiff1 : ‖dft2 P μC r - rhoTilde‖ ^ 2 ≤ dec ^ 2 * (q : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hdec_r 2
        simpa [mul_pow, ← pow_mul] using this
      have hdiff2 : ‖rhoTilde - ρHat r‖ ^ 2 ≤ (16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ‖rhoTilde‖ ^ 2 := by
        have heq : rhoTilde - ρHat r =
            ((1 - (1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) * rhoTilde := by
          rw [hρ_eq]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hsq : |1 - (1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ))| ^ 2 ≤
            16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
          calc _ ≤ (4 * (K₀ : ℝ) / (K : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_diff 2
            _ = 16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2 := by ring
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hrt_sq : ‖rhoTilde‖ ^ 2 ≤ 2 * ‖dft2 P μC r‖ ^ 2 + 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2 := by
        have := norm_sq_sub_le_two (dft2 P μC r) (dft2 P μC r - rhoTilde)
        rwa [show dft2 P μC r - (dft2 P μC r - rhoTilde) = rhoTilde by ring] at this
      have hsmall_c : 16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2 ≤ 1 / 2 := by
        have hK₀_half : 8 * (K₀ : ℝ) ≤ (K : ℝ) := by
          have : 8 * K₀ ≤ K := by
            rw [hK₀, hK]
            calc 8 * 2 ^ (1000 * U) = 2 ^ (1000 * U + 3) := by rw [pow_add]; ring
              _ ≤ 2 ^ (20000 * U) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        rw [div_le_iff₀ (by positivity)]
        have : 16 * (K₀ : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 / 2 := by nlinarith
        linarith
      calc ‖dft2 P μC r - ρHat r‖ ^ 2
          = ‖(dft2 P μC r - rhoTilde) + (rhoTilde - ρHat r)‖ ^ 2 := by ring_nf
        _ ≤ 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2 + 2 * ‖rhoTilde - ρHat r‖ ^ 2 := norm_sq_add_le_two _ _
        _ ≤ 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2 +
              2 * ((16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * (2 * ‖dft2 P μC r‖ ^ 2 + 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2)) := by
            gcongr; exact le_trans hdiff2 (mul_le_mul_of_nonneg_left hrt_sq (by positivity))
        _ = (2 + 4 * (16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2)) * ‖dft2 P μC r - rhoTilde‖ ^ 2 +
              (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ‖dft2 P μC r‖ ^ 2 := by ring
        _ ≤ 4 * (dec ^ 2 * (q : ℝ) ^ 4) + (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ‖dft2 P μC r‖ ^ 2 := by
            have h1 : (2 + 4 * (16 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2)) * ‖dft2 P μC r - rhoTilde‖ ^ 2 ≤
                4 * (dec ^ 2 * (q : ℝ) ^ 4) :=
              mul_le_mul (by linarith) hdiff1 (sq_nonneg _) (by norm_num)
            linarith
    calc ∑ r ∈ maj₀ ∩ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2
        ≤ 4 * (∑ r ∈ maj₀ ∩ maj_tight,
            (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
              then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4)) +
          (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ∑ r ∈ maj₀ ∩ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum hpt
      _ ≤ 4 * (∑ r ∈ maj₀,
            (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
              then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4)) +
          (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ∑ r : ZMod P × ZMod P, ‖dft2 P μC r‖ ^ 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => by positivity)) (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (by positivity)
      _ ≤ 4 * (4 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2) +
          (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
          gcongr
      _ = 16 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
          (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by ring
  -- Helper: parseval bound on region 2 (maj₀ \ maj_tight)
  have hR2 : ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
      16 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 + 6 * ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
    have hpt : ∀ r ∈ maj₀ \ maj_tight,
        ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
        4 * (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
              then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4) +
        6 * ‖dft2 P μC r‖ ^ 2 := by
      intro r hr
      have hrm0 := (mem_sdiff.mp hr).1
      obtain ⟨q, hq, hr1⟩ := mem_biUnion.mp hrm0
      obtain ⟨ab, hab, hr2⟩ := mem_biUnion.mp hr1
      obtain ⟨uv, huv, hr_eq⟩ := mem_image.mp hr2
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqQ : q ≤ Q := le_trans (mem_Icc.mp hq).2 hQ₀_le_Q
      have ⟨hab_r, hab_g⟩ := mem_filter.mp hab
      have ⟨ha_lt, hb_lt⟩ := mem_product.mp hab_r; rw [mem_range] at ha_lt hb_lt
      have ⟨hu_a, hv_a, hu_le, hv_le⟩ := hmem_boxK uv huv
      have hex : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2 :=
        ⟨q, hq, ab, hab, uv, huv, hr_eq.symm⟩
      simp only [dif_pos hex]
      have ⟨hq0, ab0, hab0, uv0, huv0, heq0⟩ := hex.choose_spec
      have hq0_eq : hex.choose = q := by
        have hq_b : 1 ≤ q ∧ q ≤ Q := ⟨hq1, hqQ⟩
        have hq0_b : 1 ≤ hex.choose ∧ hex.choose ≤ Q := ⟨(mem_Icc.mp hq0).1, le_trans (mem_Icc.mp hq0).2 hQ₀_le_Q⟩
        have ⟨hab0_r, hab0_g⟩ := mem_filter.mp hab0
        have ⟨ha0_lt, hb0_lt⟩ := mem_product.mp hab0_r; rw [mem_range] at ha0_lt hb0_lt
        have ⟨hu0_a, hv0_a, _, _⟩ := hmem_boxK uv0 huv0
        have heq12 : rOf q ab.1 ab.2 uv.1 uv.2 = rOf hex.choose ab0.1 ab0.2 uv0.1 uv0.2 := hr_eq.trans heq0
        exact (maj_pair_inj hK1 hsep hq_b hq0_b ha_lt hb_lt ha0_lt hb0_lt hab_g hab0_g
          hu_a hv_a hu0_a hv0_a (congr_arg Prod.fst heq12) (congr_arg Prod.snd heq12)).1.symm
      rw [hq0_eq]
      letI : NeZero q := ⟨by omega⟩
      obtain ⟨a', b', hg', ha', hb', heR_eq⟩ := hrep_approx q ab.1 ab.2 uv.1 uv.2 hq1 hqQ hab_g hu_le hv_le
      rw [hr_eq] at ha' hb' heR_eq
      have hdec_r : ‖eR (r.1.val / P, r.2.val / P) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
            eR (r.1.val / P - a' / q, r.2.val / P - b' / q)‖ ≤ dec * q ^ 2 :=
        hdec q hqQ a' b' hg' r ha' hb'
      rw [heR_eq_dft, heR_eq] at hdec_r
      set rhoTilde : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
        eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
            ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
      have hρ_le : ‖ρHat r‖ ^ 2 ≤ ‖rhoTilde‖ ^ 2 := by
        rw [← hr_eq, hρHat_at q hq ab hab uv huv]
        have heq : ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
            (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
            eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) =
            (((1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ)) : ℝ) : ℂ) * rhoTilde := by
          simp only [rhoTilde]; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have h1 : 0 ≤ 1 - |(uv.1 : ℝ)| / (K : ℝ) := by
          have : |(uv.1 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast (by omega : |uv.1| ≤ (K : ℤ))
          linarith [(div_le_one hKpos).mpr this]
        have h2 : 0 ≤ 1 - |(uv.2 : ℝ)| / (K : ℝ) := by
          have : |(uv.2 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast (by omega : |uv.2| ≤ (K : ℤ))
          linarith [(div_le_one hKpos).mpr this]
        have h1u : 1 - |(uv.1 : ℝ)| / (K : ℝ) ≤ 1 := by linarith [show 0 ≤ |(uv.1 : ℝ)| / (K : ℝ) by positivity]
        have h2u : 1 - |(uv.2 : ℝ)| / (K : ℝ) ≤ 1 := by linarith [show 0 ≤ |(uv.2 : ℝ)| / (K : ℝ) by positivity]
        have hw1 : |(1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ))| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg h1 h2)]; nlinarith
        have hwsq : |(1 - |(uv.1 : ℝ)| / (K : ℝ)) * (1 - |(uv.2 : ℝ)| / (K : ℝ))| ^ 2 ≤ 1 := by
          calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw1 2
            _ = 1 := one_pow 2
        exact le_trans (mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)) (by rw [one_mul])
      have hrt_sq : ‖rhoTilde‖ ^ 2 ≤ 2 * ‖dft2 P μC r‖ ^ 2 + 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2 := by
        have := norm_sq_sub_le_two (dft2 P μC r) (dft2 P μC r - rhoTilde)
        rwa [show dft2 P μC r - (dft2 P μC r - rhoTilde) = rhoTilde by ring] at this
      have hdiff1 : ‖dft2 P μC r - rhoTilde‖ ^ 2 ≤ dec ^ 2 * (q : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hdec_r 2
        simpa [mul_pow, ← pow_mul] using this
      calc ‖dft2 P μC r - ρHat r‖ ^ 2
          ≤ 2 * ‖dft2 P μC r‖ ^ 2 + 2 * ‖ρHat r‖ ^ 2 := norm_sq_sub_le_two _ _
        _ ≤ 2 * ‖dft2 P μC r‖ ^ 2 + 2 * (2 * ‖dft2 P μC r‖ ^ 2 + 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2) := by
            gcongr; exact le_trans hρ_le hrt_sq
        _ = 4 * ‖dft2 P μC r - rhoTilde‖ ^ 2 + 6 * ‖dft2 P μC r‖ ^ 2 := by ring
        _ ≤ 4 * (dec ^ 2 * (q : ℝ) ^ 4) + 6 * ‖dft2 P μC r‖ ^ 2 := by gcongr
    calc ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2
        ≤ 4 * (∑ r ∈ maj₀ \ maj_tight,
            (let q := if h : ∃ q ∈ Icc 1 Q₀, ∃ ab ∈ prim q, ∃ uv ∈ boxK, r = rOf q ab.1 ab.2 uv.1 uv.2
              then h.choose else 1; dec ^ 2 * (q : ℝ) ^ 4)) +
          6 * ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum hpt
      _ ≤ 4 * (4 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2) + 6 * ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left
            (le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)) hbv_maj0) (by norm_num)
      _ = 16 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 + 6 * ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r‖ ^ 2 := by ring
  -- Helper: parseval bound on region 3 (maj_tight \ maj₀), forcing Q₀ < q ≤ Q
  have hR3 : ∑ r ∈ maj_tight \ maj₀, ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
      72 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
      (4 / (Q₀ : ℝ)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
    let boxT : Finset (ℤ × ℤ) := Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1) ×ˢ Icc (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1)
    let tailSet : Finset (ZMod P × ZMod P) :=
      (Icc (Q₀ + 1) Q).biUnion fun q => (prim q).biUnion fun ab => boxT.image fun uv => rOf q ab.1 ab.2 uv.1 uv.2
    have hsub3 : maj_tight \ maj₀ ⊆ tailSet := by
      intro r hr
      have ⟨hrmt, hn0⟩ := mem_sdiff.mp hr
      obtain ⟨q, hq, a, b, hg, ha, hb⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hrmt |>.2
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (mem_Icc.mp hq).2
      have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      let a' : ℕ := (a % (q : ℤ)).toNat
      let b' : ℕ := (b % (q : ℤ)).toNat
      have ha'_lt : a' < q := by
        have := Int.emod_nonneg a (by omega : (q : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < q); omega
      have hb'_lt : b' < q := by
        have := Int.emod_nonneg b (by omega : (q : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < q); omega
      have ha_div : a = (a' : ℤ) + (a / q) * q := by
        have := Int.emod_add_mul_ediv a q
        have : (a' : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
        linarith
      have hb_div : b = (b' : ℤ) + (b / q) * q := by
        have := Int.emod_add_mul_ediv b q
        have : (b' : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
        linarith
      have hgcd' : Nat.gcd (Nat.gcd a' b') q = 1 := by
        have h := int_gcd_shift_eq a' b' (a / q) (b / q) q
        rw [← ha_div, ← hb_div, hg] at h
        simpa only [Int.gcd_natCast_natCast] using h.symm
      let u : ℤ := (r.1.val : ℤ) - (a / q) * P - ⌊(a' : ℝ) * P / q + 1 / 2⌋
      let v : ℤ := (r.2.val : ℤ) - (b / q) * P - ⌊(b' : ℝ) * P / q + 1 / 2⌋
      have hu_bd : |u| ≤ (K₀ : ℤ) + 1 := round_coord_bd hq1 ha_div ha
      have hv_bd : |v| ≤ (K₀ : ℤ) + 1 := round_coord_bd hq1 hb_div hb
      have hreq : r = rOf q a' b' u v := by
        apply Prod.ext
        · change r.1 = ((⌊(a' : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ZMod P)
          rw [show ⌊(a' : ℝ) * P / q + 1 / 2⌋ + u = (r.1.val : ℤ) - (a / q) * P by simp only [u]; ring]
          push_cast; simp
        · change r.2 = ((⌊(b' : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ZMod P)
          rw [show ⌊(b' : ℝ) * P / q + 1 / 2⌋ + v = (r.2.val : ℤ) - (b / q) * P by simp only [v]; ring]
          push_cast; simp
      have hq_gt : Q₀ < q := by
        by_contra hle; push Not at hle
        exact hn0 (mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq1, hle⟩,
        mem_biUnion.mpr ⟨(a', b'), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha'_lt, mem_range.mpr hb'_lt⟩, hgcd'⟩,
        mem_image.mpr ⟨(u, v), mem_product.mpr ⟨mem_Icc.mpr ⟨by linarith [(abs_le.mp hu_bd).1], by linarith [(abs_le.mp hu_bd).2]⟩,
          mem_Icc.mpr ⟨by linarith [(abs_le.mp hv_bd).1], by linarith [(abs_le.mp hv_bd).2]⟩⟩, hreq.symm⟩⟩⟩)
      exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨by omega, hqQ⟩,
        mem_biUnion.mpr ⟨(a', b'), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha'_lt, mem_range.mpr hb'_lt⟩, hgcd'⟩,
        mem_image.mpr ⟨(u, v), mem_product.mpr ⟨mem_Icc.mpr ⟨by linarith [(abs_le.mp hu_bd).1], (abs_le.mp hu_bd).2⟩,
          mem_Icc.mpr ⟨by linarith [(abs_le.mp hv_bd).1], (abs_le.mp hv_bd).2⟩⟩, hreq.symm⟩⟩⟩
    have hsplit3 : ∀ r ∈ maj_tight \ maj₀, ‖dft2 P μC r - ρHat r‖ ^ 2 = ‖dft2 P μC r‖ ^ 2 := by
      intro r hr; rw [hρHat_out r (mem_sdiff.mp hr).2, sub_zero]
    rw [sum_congr rfl hsplit3]
    have hbv_part : ∑ r ∈ maj_tight \ maj₀, (2 * dec ^ 2 * (Q : ℝ) ^ 4) ≤ 72 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by
      have hcard_mt : ((maj_tight \ maj₀).card : ℝ) ≤ 36 * (Q : ℝ) ^ 3 * (K : ℝ) ^ 2 := by
        have h1 : (maj_tight \ maj₀).card ≤ maj_tight.card := card_le_card sdiff_subset
        have h2 : maj_tight.card ≤ 4 * Q ^ 3 * (2 * K₀ + 1) ^ 2 := maj_tight_card_le P Q K₀ hK₀1
        have h3 : (2 * K₀ + 1) ^ 2 ≤ 9 * K ^ 2 := by
          have : 2 * K₀ + 1 ≤ 3 * K := by omega
          calc (2 * K₀ + 1) ^ 2 ≤ (3 * K) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 9 * K ^ 2 := by ring
        have h4 : (maj_tight \ maj₀).card ≤ 36 * Q ^ 3 * K ^ 2 := by
          calc _ ≤ 4 * Q ^ 3 * (2 * K₀ + 1) ^ 2 := le_trans h1 h2
            _ ≤ 4 * Q ^ 3 * (9 * K ^ 2) := Nat.mul_le_mul_left _ h3
            _ = 36 * Q ^ 3 * K ^ 2 := by ring
        exact_mod_cast h4
      rw [sum_const, nsmul_eq_mul]
      calc ((maj_tight \ maj₀).card : ℝ) * (2 * dec ^ 2 * (Q : ℝ) ^ 4)
          ≤ (36 * (Q : ℝ) ^ 3 * (K : ℝ) ^ 2) * (2 * dec ^ 2 * (Q : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_mt (by positivity)
        _ = 72 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by ring
    have hboxT_pars : ∀ (δ₁ δ₂ : ℝ),
        ∑ uv ∈ boxT, ‖eR (((uv.1 : ℝ) - δ₁) / P, ((uv.2 : ℝ) - δ₂) / P)‖ ^ 2 ≤
          (P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) := by
      intro δ₁ δ₂
      let fδ : ZMod P × ZMod P → ℂ := fun x => μC x * e1 P (-δ₁ * x.1.val - δ₂ * x.2.val)
      have heq_f : ∀ uv : ℤ × ℤ, eR (((uv.1 : ℝ) - δ₁) / P, ((uv.2 : ℝ) - δ₂) / P) =
          dft2 P fδ ((uv.1 : ZMod P), (uv.2 : ZMod P)) := by
        intro uv
        dsimp only [eR, dft2]
        rw [Fintype.sum_prod_type]
        rw [← sum_zmod_eq_range (P := P) (fun a => ∑ b ∈ range P, _)]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_zmod_eq_range (P := P) (fun b => _)]
        refine sum_congr rfl fun b _ => ?_
        simp only [fδ, μC, e1, mul_assoc, ← Complex.exp_add]
        congr 1
        have hm1 : (((uv.1 : ZMod P).val : ℤ)) ≡ uv.1 [ZMOD P] := by rw [← ZMod.intCast_eq_intCast_iff]; simp
        have hm2 : (((uv.2 : ZMod P).val : ℤ)) ≡ uv.2 [ZMOD P] := by rw [← ZMod.intCast_eq_intCast_iff]; simp
        obtain ⟨k1, hk1⟩ := Int.modEq_iff_dvd.mp hm1.symm
        obtain ⟨k2, hk2⟩ := Int.modEq_iff_dvd.mp hm2.symm
        have h1 : (uv.1 : ℝ) = ((uv.1 : ZMod P).val : ℝ) - (k1 : ℝ) * P := by
          exact_mod_cast (by linarith : uv.1 = ((uv.1 : ZMod P).val : ℤ) - k1 * P)
        have h2 : (uv.2 : ℝ) = ((uv.2 : ZMod P).val : ℝ) - (k2 : ℝ) * P := by
          exact_mod_cast (by linarith : uv.2 = ((uv.2 : ZMod P).val : ℤ) - k2 * P)
        have hphase_eq :
            2 * Real.pi * Complex.I * (((((uv.1 : ℝ) - δ₁) / P : ℝ) : ℂ) * a.val + ((((uv.2 : ℝ) - δ₂) / P : ℝ) : ℂ) * b.val) =
            (2 * Real.pi * Complex.I * (((-δ₁ * a.val - δ₂ * b.val) / P : ℝ) : ℂ) +
             2 * Real.pi * Complex.I * ((((uv.1 : ZMod P).val : ℝ) * a.val + ((uv.2 : ZMod P).val : ℝ) * b.val) / P)) +
            ((-(k1 * a.val + k2 * b.val) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1C : (uv.1 : ℂ) = ((uv.1 : ZMod P).val : ℂ) - (k1 : ℂ) * P := by exact_mod_cast h1
          have h2C : (uv.2 : ℂ) = ((uv.2 : ZMod P).val : ℂ) - (k2 : ℂ) * P := by exact_mod_cast h2
          have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos P).ne'
          push_cast; rw [h1C, h2C]; field_simp [hPne]; ring
        have hexp_eq :
            Complex.exp (2 * Real.pi * Complex.I * (((((uv.1 : ℝ) - δ₁) / P : ℝ) : ℂ) * a.val + ((((uv.2 : ℝ) - δ₂) / P : ℝ) : ℂ) * b.val)) =
            Complex.exp (2 * Real.pi * Complex.I * (((-δ₁ * a.val - δ₂ * b.val) / P : ℝ) : ℂ) +
              2 * Real.pi * Complex.I * ((((uv.1 : ZMod P).val : ℝ) * a.val + ((uv.2 : ZMod P).val : ℝ) * b.val) / P)) := by
          rw [hphase_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        convert hexp_eq using 2 <;> (push_cast; ring)
      have hinj : Set.InjOn (fun uv : ℤ × ℤ => ((uv.1 : ZMod P), (uv.2 : ZMod P))) boxT := by
        intro u hu v hv heq
        have hu1 := mem_Icc.mp (mem_product.mp hu).1; have hu2 := mem_Icc.mp (mem_product.mp hu).2
        have hv1 := mem_Icc.mp (mem_product.mp hv).1; have hv2 := mem_Icc.mp (mem_product.mp hv).2
        have h1 : (v.1 : ℤ) - u.1 = 0 :=
          Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ P).mp (congr_arg Prod.fst heq)))
            (abs_lt.mpr ⟨by omega, by omega⟩)
        have h2 : (v.2 : ℤ) - u.2 = 0 :=
          Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ P).mp (congr_arg Prod.snd heq)))
            (abs_lt.mpr ⟨by omega, by omega⟩)
        exact Prod.ext (by omega) (by omega)
      calc ∑ uv ∈ boxT, ‖eR (((uv.1 : ℝ) - δ₁) / P, ((uv.2 : ℝ) - δ₂) / P)‖ ^ 2
          = ∑ uv ∈ boxT, ‖dft2 P fδ ((uv.1 : ZMod P), (uv.2 : ZMod P))‖ ^ 2 :=
            sum_congr rfl fun uv _ => by rw [heq_f]
        _ = ∑ r ∈ boxT.image (fun uv : ℤ × ℤ => ((uv.1 : ZMod P), (uv.2 : ZMod P))), ‖dft2 P fδ r‖ ^ 2 :=
            (sum_image (f := fun r => ‖dft2 P fδ r‖ ^ 2) hinj).symm
        _ ≤ ∑ r : ZMod P × ZMod P, ‖dft2 P fδ r‖ ^ 2 :=
            sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ = (P : ℝ) ^ 2 * ∑ x : ZMod P × ZMod P, ‖fδ x‖ ^ 2 := parseval_zmod2 P fδ
        _ = (P : ℝ) ^ 2 * ∑ x : ZMod P × ZMod P, ‖μC x‖ ^ 2 := by
            congr 1; refine sum_congr rfl fun x _ => by simp [fδ, norm_mul, norm_e1]
        _ ≤ (P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hμC_l2 (sq_nonneg _)
    calc ∑ r ∈ maj_tight \ maj₀, ‖dft2 P μC r‖ ^ 2
        ≤ ∑ r ∈ maj_tight \ maj₀, (2 * dec ^ 2 * (Q : ℝ) ^ 4) +
          ∑ q ∈ Icc (Q₀ + 1) Q, if hq0 : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq0⟩
            (2 / (primCard q : ℝ) ^ 2) * ∑ ab ∈ prim q, ∑ uv ∈ boxT,
              ‖eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                   ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)‖ ^ 2 := by
          have hpt : ∀ r ∈ maj_tight \ maj₀,
              ‖dft2 P μC r‖ ^ 2 ≤ 2 * dec ^ 2 * (Q : ℝ) ^ 4 +
                ∑ q ∈ Icc (Q₀ + 1) Q, if hq0 : q = 0 then (0 : ℝ) else
                  letI : NeZero q := ⟨hq0⟩
                  (2 / (primCard q : ℝ) ^ 2) * ∑ ab ∈ prim q, ∑ uv ∈ boxT,
                    if r = rOf q ab.1 ab.2 uv.1 uv.2 then
                      ‖eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                           ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)‖ ^ 2
                    else 0 := by
            intro r hr
            obtain ⟨q, hq, hr1⟩ := mem_biUnion.mp (hsub3 hr)
            obtain ⟨ab, hab, hr2⟩ := mem_biUnion.mp hr1
            obtain ⟨uv, huv, hr_eq⟩ := mem_image.mp hr2
            have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
            have hqQ : q ≤ Q := (mem_Icc.mp hq).2
            have ⟨hab_r, hab_g⟩ := mem_filter.mp hab
            have ⟨hu_m, hv_m⟩ := mem_product.mp huv
            have hu_le : |uv.1| ≤ (K : ℤ) - 1 := by
              have := mem_Icc.mp hu_m; exact abs_le.mpr ⟨by omega, by omega⟩
            have hv_le : |uv.2| ≤ (K : ℤ) - 1 := by
              have := mem_Icc.mp hv_m; exact abs_le.mpr ⟨by omega, by omega⟩
            letI : NeZero q := ⟨by omega⟩
            obtain ⟨a', b', hg', ha', hb', heR_eq⟩ := hrep_approx q ab.1 ab.2 uv.1 uv.2 hq1 hqQ hab_g hu_le hv_le
            rw [hr_eq] at ha' hb' heR_eq
            have hdec_r : ‖eR (r.1.val / P, r.2.val / P) -
                ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
                  eR (r.1.val / P - a' / q, r.2.val / P - b' / q)‖ ≤ dec * q ^ 2 :=
              hdec q hqQ a' b' hg' r ha' hb'
            rw [heR_eq_dft, heR_eq] at hdec_r
            set rhoTilde : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
              eR (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                  ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
            have h1 : ‖dft2 P μC r‖ ^ 2 ≤ 2 * ‖dft2 P μC r - rhoTilde‖ ^ 2 + 2 * ‖rhoTilde‖ ^ 2 := by
              have := norm_sq_add_le_two (dft2 P μC r - rhoTilde) rhoTilde
              rwa [sub_add_cancel] at this
            have h2 : ‖dft2 P μC r - rhoTilde‖ ^ 2 ≤ dec ^ 2 * (Q : ℝ) ^ 4 := by
              have hd := pow_le_pow_left₀ (norm_nonneg _) hdec_r 2
              have hq4 : (q : ℝ) ^ 4 ≤ (Q : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hqQ) 4
              calc _ ≤ (dec * (q : ℝ) ^ 2) ^ 2 := hd
                _ = dec ^ 2 * (q : ℝ) ^ 4 := by ring
                _ ≤ dec ^ 2 * (Q : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hq4 (sq_nonneg _)
            let β₀ : ℝ × ℝ := (((uv.1 : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                               ((uv.2 : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P)
            have h3 : 2 * ‖rhoTilde‖ ^ 2 ≤ (2 / (primCard q : ℝ) ^ 2) * ‖eR β₀‖ ^ 2 := by
              have hmoeb : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
                exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
              have hppos : (0 : ℝ) < primCard q := Nat.cast_pos.mpr (primCard_pos q hq1)
              have hmsq : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
              simp only [rhoTilde, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast, mul_pow, div_pow]
              have heq_r : 2 * (1 / (primCard q : ℝ) ^ 2 * ‖eR β₀‖ ^ 2) = 2 / (primCard q : ℝ) ^ 2 * ‖eR β₀‖ ^ 2 := by ring
              calc 2 * (|((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 / (primCard q : ℝ) ^ 2 * ‖eR β₀‖ ^ 2)
                  ≤ 2 * (1 / (primCard q : ℝ) ^ 2 * ‖eR β₀‖ ^ 2) := by gcongr
                _ = 2 / (primCard q : ℝ) ^ 2 * ‖eR β₀‖ ^ 2 := heq_r
            have hsingle : (2 / (primCard q : ℝ) ^ 2) * ‖eR β₀‖ ^ 2 ≤
                ∑ q' ∈ Icc (Q₀ + 1) Q, if hq0 : q' = 0 then (0 : ℝ) else
                  letI : NeZero q' := ⟨hq0⟩
                  (2 / (primCard q' : ℝ) ^ 2) * ∑ ab' ∈ prim q', ∑ uv' ∈ boxT,
                    if r = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 then
                      ‖eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q' - ⌊(ab'.1 : ℝ) * P / q' + 1 / 2⌋)) / P,
                           ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q' - ⌊(ab'.2 : ℝ) * P / q' + 1 / 2⌋)) / P)‖ ^ 2
                    else 0 := by
              let term (q' : ℕ) (ab' : ℕ × ℕ) (uv' : ℤ × ℤ) : ℝ :=
                if r = rOf q' ab'.1 ab'.2 uv'.1 uv'.2 then
                  ‖eR (((uv'.1 : ℝ) - ((ab'.1 : ℝ) * P / q' - ⌊(ab'.1 : ℝ) * P / q' + 1 / 2⌋)) / P,
                       ((uv'.2 : ℝ) - ((ab'.2 : ℝ) * P / q' - ⌊(ab'.2 : ℝ) * P / q' + 1 / 2⌋)) / P)‖ ^ 2
                else 0
              have hterm : (2 / (primCard q : ℝ) ^ 2) * ‖eR β₀‖ ^ 2 ≤
                  (if hq0 : q = 0 then (0 : ℝ) else
                    letI : NeZero q := ⟨hq0⟩
                    (2 / (primCard q : ℝ) ^ 2) * ∑ ab' ∈ prim q, ∑ uv' ∈ boxT, term q ab' uv') := by
                rw [dif_neg (by omega : q ≠ 0)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc ‖eR β₀‖ ^ 2 = term q ab uv := (if_pos hr_eq.symm).symm
                  _ ≤ ∑ uv' ∈ boxT, term q ab uv' :=
                      single_le_sum (fun _ _ => by dsimp only [term]; split_ifs <;> positivity) huv
                  _ ≤ ∑ ab' ∈ prim q, ∑ uv' ∈ boxT, term q ab' uv' :=
                      single_le_sum (fun _ _ => sum_nonneg fun _ _ => by dsimp only [term]; split_ifs <;> positivity) hab
              exact le_trans hterm (single_le_sum (f := fun q' => if hq0 : q' = 0 then (0 : ℝ) else
                  letI : NeZero q' := ⟨hq0⟩
                  (2 / (primCard q' : ℝ) ^ 2) * ∑ ab' ∈ prim q', ∑ uv' ∈ boxT, term q' ab' uv')
                (fun q' _ => by split_ifs <;> positivity) hq)
            linarith
          calc ∑ r ∈ maj_tight \ maj₀, ‖dft2 P μC r‖ ^ 2
              ≤ ∑ r ∈ maj_tight \ maj₀, (2 * dec ^ 2 * (Q : ℝ) ^ 4) +
                ∑ r ∈ maj_tight \ maj₀, ∑ q ∈ Icc (Q₀ + 1) Q,
                  if hq0 : q = 0 then (0 : ℝ) else
                    letI : NeZero q := ⟨hq0⟩
                    (2 / (primCard q : ℝ) ^ 2) * ∑ ab ∈ prim q, ∑ uv ∈ boxT,
                      if r = rOf q ab.1 ab.2 uv.1 uv.2 then ‖eR _‖ ^ 2 else 0 := by
                rw [← sum_add_distrib]; exact sum_le_sum hpt
            _ ≤ _ := by
                refine add_le_add le_rfl ?_
                rw [sum_comm]
                refine sum_le_sum fun q _ => ?_
                by_cases h0 : q = 0
                · simp [h0]
                · simp only [dif_neg h0]
                  rw [← mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [sum_comm]
                  refine sum_le_sum fun ab _ => ?_
                  rw [sum_comm]
                  refine sum_le_sum fun uv _ => ?_
                  calc ∑ r ∈ maj_tight \ maj₀, (if r = rOf q ab.1 ab.2 uv.1 uv.2 then ‖eR _‖ ^ 2 else 0)
                      ≤ ∑ r : ZMod P × ZMod P, (if r = rOf q ab.1 ab.2 uv.1 uv.2 then ‖eR _‖ ^ 2 else 0) :=
                        sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> positivity)
                    _ = ‖eR _‖ ^ 2 := by rw [sum_ite_eq', if_pos (mem_univ _)]
      _ ≤ 72 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
          (∑ q ∈ Icc (Q₀ + 1) Q, (4 / (q : ℝ) ^ 2)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
          refine add_le_add hbv_part ?_
          rw [sum_mul]
          refine sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
          rw [dif_neg (by omega : q ≠ 0)]
          letI : NeZero q := ⟨by omega⟩
          have hppos : (0 : ℝ) < primCard q := Nat.cast_pos.mpr (primCard_pos q hq1)
          have hpge : (q : ℝ) ^ 2 ≤ 2 * (primCard q : ℝ) := by exact_mod_cast primCard_ge q hq1
          have hcard_p : ((prim q).card : ℝ) = (primCard q : ℝ) := by
            congr 1; simp only [prim, primCard]
            refine card_bij (fun ab _ => ((ab.1 : ZMod q), (ab.2 : ZMod q))) ?_ ?_ ?_
            · intro ab hab
              have ⟨hm, hg⟩ := mem_filter.mp hab
              have ⟨h1, h2⟩ := mem_product.mp hm; rw [mem_range] at h1 h2
              exact mem_filter.mpr ⟨mem_univ _, by simp [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hg]⟩
            · intro a ha b hb hab
              have ⟨ha1, ha2⟩ := mem_product.mp (mem_filter.mp ha).1; rw [mem_range] at ha1 ha2
              have ⟨hb1, hb2⟩ := mem_product.mp (mem_filter.mp hb).1; rw [mem_range] at hb1 hb2
              have h1 := congr_arg (fun p : ZMod q × ZMod q => p.1.val) hab
              have h2 := congr_arg (fun p : ZMod q × ZMod q => p.2.val) hab
              simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
                Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h1 h2
              exact Prod.ext h1 h2
            · intro u hu
              exact ⟨(u.1.val, u.2.val), mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_range.mpr (ZMod.val_lt u.1), mem_range.mpr (ZMod.val_lt u.2)⟩, (mem_filter.mp hu).2⟩,
                Prod.ext (ZMod.natCast_zmod_val u.1) (ZMod.natCast_zmod_val u.2)⟩
          calc (2 / (primCard q : ℝ) ^ 2) * ∑ ab ∈ prim q, ∑ uv ∈ boxT, _
              ≤ (2 / (primCard q : ℝ) ^ 2) * ∑ _ab ∈ prim q, ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun ab _ => hboxT_pars _ _) (by positivity)
            _ = (2 / (primCard q : ℝ)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
                rw [sum_const, nsmul_eq_mul, hcard_p]; field_simp [hppos.ne']
            _ ≤ (4 / (q : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_div_iff₀ hppos (by positivity)]; linarith
      _ ≤ 72 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
          (4 / (Q₀ : ℝ)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) := by
          refine add_le_add le_rfl ?_
          have ht := sum_inv_sq_tail Q₀ Q hQ₀1
          have h4 : ∑ q ∈ Icc (Q₀ + 1) Q, (4 / (q : ℝ) ^ 2) ≤ 4 / (Q₀ : ℝ) := by
            calc _ = 4 * ∑ q ∈ Icc (Q₀ + 1) Q, (1 / (q : ℝ) ^ 2) := by
                    rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
              _ ≤ 4 * (1 / (Q₀ : ℝ)) := mul_le_mul_of_nonneg_left ht (by norm_num)
              _ = 4 / (Q₀ : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
  -- Combine all 4 regions + Parseval!
  have hfreq_sum : ∑ r : ZMod P × ZMod P, ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
      104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
      (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) +
      (4 / (Q₀ : ℝ)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) +
      6 * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
    have hdisj12 : Disjoint (maj₀ ∩ maj_tight) (maj₀ \ maj_tight) := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hdisj123 : Disjoint ((maj₀ ∩ maj_tight) ∪ (maj₀ \ maj_tight)) (maj_tight \ maj₀) := by
      rw [show (maj₀ ∩ maj_tight) ∪ (maj₀ \ maj_tight) = maj₀ by ext r; simp only [mem_union, mem_inter, mem_sdiff]; tauto]
      exact disjoint_sdiff_self_right
    have hpart : ∑ r : ZMod P × ZMod P, ‖dft2 P μC r - ρHat r‖ ^ 2 =
        ∑ r ∈ maj₀ ∩ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2 +
        ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r - ρHat r‖ ^ 2 +
        ∑ r ∈ maj_tight \ maj₀, ‖dft2 P μC r - ρHat r‖ ^ 2 +
        ∑ r ∈ (maj₀ ∪ maj_tight)ᶜ, ‖dft2 P μC r - ρHat r‖ ^ 2 := by
      have hunion : maj₀ ∪ maj_tight = ((maj₀ ∩ maj_tight) ∪ (maj₀ \ maj_tight)) ∪ (maj_tight \ maj₀) := by
        ext r; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have htot := sum_add_sum_compl (maj₀ ∪ maj_tight) (fun r => ‖dft2 P μC r - ρHat r‖ ^ 2)
      rw [← htot, hunion, sum_union hdisj123, sum_union hdisj12]
    have hR4 : ∑ r ∈ (maj₀ ∪ maj_tight)ᶜ, ‖dft2 P μC r - ρHat r‖ ^ 2 ≤
        6 * ∑ r ∈ (maj₀ ∪ maj_tight)ᶜ, ‖dft2 P μC r‖ ^ 2 := by
      calc _ = ∑ r ∈ (maj₀ ∪ maj_tight)ᶜ, ‖dft2 P μC r‖ ^ 2 :=
            sum_congr rfl fun r hr => by
              have hnot : r ∉ maj₀ := fun h => (mem_compl.mp hr) (mem_union_left _ h)
              rw [hρHat_out r hnot, sub_zero]
        _ ≤ _ := by linarith [sum_nonneg (s := (maj₀ ∪ maj_tight)ᶜ) (fun r _ => sq_nonneg ‖dft2 P μC r‖)]
    have hminor_comb : ∑ r ∈ maj₀ \ maj_tight, ‖dft2 P μC r‖ ^ 2 +
        ∑ r ∈ (maj₀ ∪ maj_tight)ᶜ, ‖dft2 P μC r‖ ^ 2 ≤ ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2 := by
      have hdisj : Disjoint (maj₀ \ maj_tight) (maj₀ ∪ maj_tight)ᶜ := by
        rw [Finset.disjoint_left]; intro r h1 h2
        exact (mem_compl.mp h2) (mem_union_left _ (mem_sdiff.mp h1).1)
      rw [← sum_union hdisj]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro r hr
      simp only [mem_union, mem_sdiff, mem_compl, not_or] at hr
      rw [mem_compl]; rcases hr with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    linarith [hpart, hR1, hR2, hR3, hR4, hminor_comb]
  -- Finish via Parseval on μC - ρC!
  have hdft_ρC : dft2 P ρC = ρHat := funext fun r => dft2_inv_dft2 P ρHat r
  have hl2_ZMod : ∑ x : ZMod P × ZMod P, ‖μC x - ρC x‖ ^ 2 =
      (1 / (P : ℝ) ^ 2) * ∑ r : ZMod P × ZMod P, ‖dft2 P μC r - ρHat r‖ ^ 2 := by
    have hlin : dft2 P (fun x => μC x - ρC x) = fun r => dft2 P μC r - ρHat r := by
      ext r; simp only [dft2, sub_mul, sum_sub_distrib, ← hdft_ρC]
    have hp := parseval_zmod2 P (fun x => μC x - ρC x)
    rw [hlin] at hp
    have hPne : (P : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hPne] at hp ⊢; linarith
  have hB_le_l2 : ∑ x ∈ B, (μ x - ρ x) ^ 2 ≤ ∑ x : ZMod P × ZMod P, ‖μC x - ρC x‖ ^ 2 := by
    have hpt : ∀ x ∈ B, (μ x - ρ x) ^ 2 ≤ ‖μC (x.1, x.2) - ρC (x.1, x.2)‖ ^ 2 := by
      intro x hx
      have ⟨hx1, hx2⟩ := hB_sub x hx
      have hv1 : (x.1 : ZMod P).val = x.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx1]
      have hv2 : (x.2 : ZMod P).val = x.2 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx2]
      have hre : (μC (x.1, x.2) - ρC (x.1, x.2)).re = μ x - ρ x := by
        rw [Complex.sub_re, hρC_re x hx]; simp [μC, hv1, hv2]
      calc (μ x - ρ x) ^ 2 = |(μC (x.1, x.2) - ρC (x.1, x.2)).re| ^ 2 := by rw [hre, sq_abs]
        _ ≤ ‖μC (x.1, x.2) - ρC (x.1, x.2)‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hinj : Set.InjOn (fun x : ℕ × ℕ => ((x.1 : ZMod P), (x.2 : ZMod P))) B := by
      intro a ha b hb heq
      have ⟨ha1, ha2⟩ := hB_sub a ha; have ⟨hb1, hb2⟩ := hB_sub b hb
      have h1 := congr_arg (fun p : ZMod P × ZMod P => p.1.val) heq
      have h2 := congr_arg (fun p : ZMod P × ZMod P => p.2.val) heq
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
        Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h1 h2
      exact Prod.ext h1 h2
    calc ∑ x ∈ B, (μ x - ρ x) ^ 2
        ≤ ∑ x ∈ B, ‖μC (x.1, x.2) - ρC (x.1, x.2)‖ ^ 2 := sum_le_sum hpt
      _ = ∑ z ∈ B.image (fun x : ℕ × ℕ => ((x.1 : ZMod P), (x.2 : ZMod P))), ‖μC z - ρC z‖ ^ 2 :=
          (sum_image (f := fun z => ‖μC z - ρC z‖ ^ 2) hinj).symm
      _ ≤ ∑ z : ZMod P × ZMod P, ‖μC z - ρC z‖ ^ 2 :=
          sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  -- Compare each of the 4 terms with 1 / (B.card * lg^4 * 2^(500*U))
  set Tgt : ℝ := 1 / ((X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))
  have hTgt_le : Tgt ≤ ((1 / (lg : ℝ) ^ 2) ^ 2) / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := by
    have hrew : ((1 / (lg : ℝ) ^ 2) ^ 2) / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) =
        1 / ((B.card : ℝ) * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U)) := by
      rw [one_div_pow, div_div, show ((lg : ℝ) ^ 2) ^ 2 = (lg : ℝ) ^ 4 by ring]
      congr 1; ring
    rw [hrew]
    refine one_div_le_one_div_of_le
      (mul_pos (mul_pos hBposR (pow_pos hlg_pos 4)) (pow_pos (by norm_num : (0 : ℝ) < 2) _)) ?_
    have hB_le : (B.card : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hB_card
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB_le (pow_nonneg hlg_pos.le 4))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hlg6 : (lg : ℝ) ^ 6 ≤ (2 : ℝ) ^ U :=
    le_trans (pow_le_pow_right₀ (by exact_mod_cast hlg1 : (1 : ℝ) ≤ lg) (by omega : 6 ≤ 8 * s₀ + 4)) hlg_bd
  have hterm1 : (1 / (P : ℝ) ^ 2) * (104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2) ≤ (1 / 16 : ℝ) * Tgt := by
    have hPR : (P : ℝ) ^ 2 = 16 * (X : ℝ) ^ 2 := by
      have : (P : ℝ) = 4 * (X : ℝ) := by exact_mod_cast hP
      rw [this]; ring
    have h1 : 104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 ≤ ((lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))⁻¹ :=
      le_trans (by
        have hnn : 0 ≤ (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 := by positivity
        linarith) hdec_budget
    rw [hPR]
    calc 1 / (16 * (X : ℝ) ^ 2) * (104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2)
        ≤ 1 / (16 * (X : ℝ) ^ 2) * ((lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))⁻¹ := by gcongr
      _ = (1 / 16 : ℝ) * Tgt := by simp only [Tgt]; field_simp [hXpos.ne', hlg_pos.ne', (show (2 : ℝ) ^ (500 * U) ≠ 0 by positivity)]
  have hterm2 : (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) ≤ (1 / 16 : ℝ) * Tgt := by
    have hK₀R : (K₀ : ℝ) = (2 : ℝ) ^ (1000 * U) := by rw [hK₀]; push_cast; rfl
    have hKR : (K : ℝ) = (2 : ℝ) ^ (20000 * U) := by rw [hK]; push_cast; rfl
    simp only [Tgt, hK₀R, hKR]
    rw [show (64 * ((2 : ℝ) ^ (1000 * U)) ^ 2 / ((2 : ℝ) ^ (20000 * U)) ^ 2) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) =
        (64 * (lg : ℝ) ^ 2) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (38000 * U)) by
      have hp : ((2 : ℝ) ^ (20000 * U)) ^ 2 = ((2 : ℝ) ^ (1000 * U)) ^ 2 * (2 : ℝ) ^ (38000 * U) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      rw [hp]; field_simp [hXpos.ne', (show ((2 : ℝ) ^ (1000 * U)) ^ 2 ≠ 0 by positivity),
        (show (2 : ℝ) ^ (38000 * U) ≠ 0 by positivity)]]
    rw [show (1 / 16 : ℝ) * (1 / ((X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))) =
        1 / (16 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (1024 : ℝ) ≤ (2 : ℝ) ^ (37499 * U) := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (2 : ℝ) ^ (37499 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul h2 hlg6 (by positivity) (by positivity)
    calc 64 * (lg : ℝ) ^ 2 * (16 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))
        = (1024 * (lg : ℝ) ^ 6) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) := by ring
      _ ≤ ((2 : ℝ) ^ (37499 * U) * (2 : ℝ) ^ U) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (X : ℝ) ^ 2 * ((2 : ℝ) ^ (37499 * U) * (2 : ℝ) ^ U * (2 : ℝ) ^ (500 * U)) := by ring
      _ = (X : ℝ) ^ 2 * (2 : ℝ) ^ (38000 * U) := by rw [← pow_add, ← pow_add]; congr 2; ring
      _ = 1 * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (38000 * U)) := by ring
  have hterm3 : (4 / (Q₀ : ℝ)) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Tgt := by
    have hQ₀R : (Q₀ : ℝ) = (2 : ℝ) ^ (1000 * U) := by rw [hQ₀]; push_cast; rfl
    simp only [Tgt, hQ₀R]
    rw [show (4 / (2 : ℝ) ^ (1000 * U)) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) =
        (4 * (lg : ℝ) ^ 2) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (1000 * U)) by ring,
      show (1 / 4 : ℝ) * (1 / ((X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))) =
        1 / (4 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ (499 * U) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (499 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul h2 hlg6 (by positivity) (by positivity)
    calc 4 * (lg : ℝ) ^ 2 * (4 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))
        = (16 * (lg : ℝ) ^ 6) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) := by ring
      _ ≤ ((2 : ℝ) ^ (499 * U) * (2 : ℝ) ^ U) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (X : ℝ) ^ 2 * ((2 : ℝ) ^ (499 * U) * (2 : ℝ) ^ U * (2 : ℝ) ^ (500 * U)) := by ring
      _ = (X : ℝ) ^ 2 * (2 : ℝ) ^ (1000 * U) := by rw [← pow_add, ← pow_add]; congr 2; ring
      _ = 1 * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (1000 * U)) := by ring
  have hterm4 : 6 * ((1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2) ≤ (1 / 2 : ℝ) * Tgt := by
    have hm : (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2 ≤
        (lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) := by
      convert hminor using 2
      refine sum_congr rfl fun r _ => by rw [hdft_eq]
    calc 6 * ((1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2)
        ≤ 6 * ((lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U))) := by gcongr
      _ ≤ (1 / 2 : ℝ) * Tgt := by
          simp only [Tgt]
          rw [show 6 * ((lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U))) =
              (6 * (lg : ℝ) ^ (8 * s₀)) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) by ring,
            show (1 / 2 : ℝ) * (1 / ((X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))) =
              1 / (2 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U)) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (2 * U) := by
            calc (12 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (2 : ℝ) ^ (2 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul := mul_le_mul h12 hlg_bd (by positivity) (by positivity)
          calc 6 * (lg : ℝ) ^ (8 * s₀) * (2 * (X : ℝ) ^ 2 * (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))
              = (12 * (lg : ℝ) ^ (8 * s₀ + 4)) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) := by
                rw [pow_add]; ring
            _ ≤ ((2 : ℝ) ^ (2 * U) * (2 : ℝ) ^ U) * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (500 * U)) :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = (X : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * U) * (2 : ℝ) ^ U * (2 : ℝ) ^ (500 * U)) := by ring
            _ = (X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U) := by rw [← pow_add, ← pow_add]; congr 2; ring
            _ = 1 * ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) := by ring
  calc ∑ x ∈ B, (μ x - ρ x) ^ 2
      ≤ ∑ x : ZMod P × ZMod P, ‖μC x - ρC x‖ ^ 2 := hB_le_l2
    _ = (1 / (P : ℝ) ^ 2) * ∑ r : ZMod P × ZMod P, ‖dft2 P μC r - ρHat r‖ ^ 2 := hl2_ZMod
    _ ≤ (1 / (P : ℝ) ^ 2) * (104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2) +
        (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) +
        (4 / (Q₀ : ℝ)) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) +
        6 * ((1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2) := by
        have hPne : (P : ℝ) ^ 2 ≠ 0 := by positivity
        have hrew : (1 / (P : ℝ) ^ 2) *
            (104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2 +
            (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) +
            (4 / (Q₀ : ℝ)) * ((P : ℝ) ^ 2 * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2)) +
            6 * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2) =
            (1 / (P : ℝ) ^ 2) * (104 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * dec ^ 2) +
            (64 * (K₀ : ℝ) ^ 2 / (K : ℝ) ^ 2) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) +
            (4 / (Q₀ : ℝ)) * ((lg : ℝ) ^ 2 / (X : ℝ) ^ 2) +
            6 * ((1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖dft2 P μC r‖ ^ 2) := by
          field_simp [hPne]
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hfreq_sum (by positivity)
    _ ≤ (1 / 16 : ℝ) * Tgt + (1 / 16 : ℝ) * Tgt + (1 / 4 : ℝ) * Tgt + (1 / 2 : ℝ) * Tgt := by
        linarith [hterm1, hterm2, hterm3, hterm4]
    _ ≤ Tgt := by linarith [show 0 ≤ Tgt by positivity]
    _ ≤ ((1 / (lg : ℝ) ^ 2) ^ 2) / ((B.card : ℝ) * (2 : ℝ) ^ (500 * U)) := hTgt_le

end Helpers

set_option maxHeartbeats 4000000 in
open Classical in
theorem main : H1 → H2 → H3 → H4 →
  OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2.H3 := by
  intro h1 h2 h3 h4 δ hδ
  obtain ⟨d₀, η₀, hd₀_ge, hη₀_pos, hη₀_lt, hH3⟩ := h3
  obtain ⟨m₀, hm₀_ge, hH4⟩ := h4 δ hδ
  obtain ⟨hdet_m, hbd_m, hgr_m, hnc_m, c, hc_pos, hc_lt, hgap_m⟩ := h1 m₀ hm₀_ge
  let hm (b : Fin m₀ → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
    let adj (i j : Fin (m₀ + 3)) : Bool :=
      if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
      if hc : c = m₀ + 2 then true else if hc1 : c = 1 then false else let w := if c = 2 then 0 else c - 1
      if b ⟨c - 2, by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a = w) else decide (a ≠ w)
    let L : Matrix (Fin (m₀ + 3)) (Fin (m₀ + 3)) ℤ := .of fun i j => if i = j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
    let dl {k} (f : Fin k → Fin (m₀ + 3)) := (L.submatrix f f).det
    let s (i : Fin m₀) : Finset (Fin (m₀ + 3)) := if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
    ![![dl fun i : Fin (m₀ + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m₀ + 2) => ⟨i.1 + 1, by omega⟩],
      ![(Matrix.of fun i j : Fin m₀ => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m₀ + 1) => ⟨i.1, by omega⟩]]
  have hwalk : ∀ (q : ℕ) [NeZero q] (k : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod q) → ℝ),
      let G := (univ : Finset (Matrix (Fin 2) _ (ZMod q))).filter (·.det = 1)
      (∀ x ∈ G, |f x| ≤ 1) →
      |(1 / (2 : ℝ) ^ (m₀ * k)) * ∑ w : Fin k → Fin m₀ → Bool, f (((List.ofFn w).map hm).prod.map Int.cast) -
        (1 / (G.card : ℝ)) * ∑ x ∈ G, f x| ≤ (1 - c) ^ k * (q : ℝ) ^ 2 := by
    intro q _ k f G hf
    exact bv_equidist hm c hc_pos hc_lt (hgap_m q) k f hf
  obtain ⟨C, c', η₁, hC_pos, hc'_pos, hc'_lt, hη₁_pos, hη₁_lt, hH2⟩ :=
    h2 m₀ hm c hm₀_ge hc_pos hc_lt (fun b => ⟨hdet_m b, hbd_m b⟩)
      (by linarith [hgr_m]) hwalk
  have hgr_m4 : (m₀ + 1 : ℝ) * Real.log (m₀ + 1) / 2 ≤
      (2 : ℝ) ^ (-(m₀ : ℤ)) * ∑ b : Fin m₀ → Bool, Real.log (hm b 0 0 : ℝ) := by
    rw [zpow_neg, zpow_natCast, ← one_div]; linarith [hgr_m]
  obtain ⟨d, X₀_4, α, c₀, c₁, η, hd_ge, _, hX₀_4, hα_pos, hc₀_nn, hc₁_pos, hη_pos, hη_le_01, hη_lt, hH4_X⟩ :=
    hH4 m₀ (le_refl m₀) hm (fun b => ⟨hdet_m b, hbd_m b⟩) hgr_m4 hnc_m d₀ (min η₀ η₁) C c'
      (lt_min hη₀_pos hη₁_pos) hC_pos hc'_pos hc'_lt
  have hη_le_η₀ : η ≤ η₀ := le_trans hη_le_01 (min_le_left _ _)
  have hη_le_η₁ : η ≤ η₁ := le_trans hη_le_01 (min_le_right _ _)
  obtain ⟨X₀_3, hH3_X⟩ := hH3 d (2 * d) hd_ge rfl η hη_pos hη_le_η₀
  obtain ⟨X₁_lg, hX₁_lg⟩ := lg_pow_le_two_pow_U (2 * d)
  let s₀ := 2 * d
  have hd_pos : 0 < d := by omega
  have hs₀_ge : 4 ≤ s₀ := by omega
  let X₀ := max (max X₀_4 X₀_3) (max X₁_lg (2 ^ 20))
  refine ⟨m₀, d, s₀, X₀, α, c₀, c₁, η, hm₀_ge, hd_pos, hs₀_ge, hα_pos, hc₀_nn, hc₁_pos, hη_pos, by linarith [hη_lt], ?_⟩
  intro _ _ _ _ X hX
  have hX_4 : X₀_4 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_3 : X₀_3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_lg : X₁_lg ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans hX₀_4 hX_4
  let lg := Nat.log 2 X + 1
  let U := (Nat.log 2 (lg + 1) + 10) ^ 2
  have hU_eq : U = (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2 := by dsimp [U, lg]
  let Q := ⌊(X : ℝ) ^ η⌋₊
  let P := 4 * X
  let K := 2 ^ (20000 * U)
  let Q₀ := 2 ^ (1000 * U)
  let K₀ := 2 ^ (1000 * U)
  let h := P / (4 * K)
  have h_eq : h = X / K := Nat.mul_div_mul_left X K (by norm_num)
  letI : NeZero P := ⟨by omega⟩
  have hU : 100 ≤ U := by
    have : 10 ≤ Nat.log 2 (lg + 1) + 10 := by omega
    exact by calc 100 = 10 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left this 2
  have hlg1 : 1 ≤ lg := by omega
  have hlg_bd : (lg : ℝ) ^ (8 * s₀ + 4) ≤ (2 : ℝ) ^ U := by
    rw [hU_eq]; exact hX₁_lg X hX_lg
  have hlg3_U : (lg : ℝ) ^ 3 ≤ (2 : ℝ) ^ (500 * U) :=
    calc (lg : ℝ) ^ 3 ≤ (lg : ℝ) ^ (8 * s₀ + 4) := pow_le_pow_right₀ (by exact_mod_cast hlg1 : (1 : ℝ) ≤ lg) (by omega)
      _ ≤ (2 : ℝ) ^ U := hlg_bd
      _ ≤ (2 : ℝ) ^ (500 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
  let M_mat {N} (S : Fin N → Finset (Fin s₀)) : Matrix (Fin N ⊕ Fin (s₀ - 1)) (Fin N ⊕ Fin (s₀ - 1)) ℤ := .of fun
    | .inl i, .inl j => if i = j then d + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
    | .inl i, .inr a | .inr a, .inl i => if ⟨a.1 + 1, by omega⟩ ∈ S i then -1 else 0
    | .inr a, .inr b => if a = b then #(univ.filter (⟨a.1 + 1, by omega⟩ ∈ S ·)) else 0
  let D {N} a b (S : Fin N → Finset (Fin s₀)) :=
    let f := Sum.map (⟨·.1 + a, by omega⟩ : Fin (N - a - b) → Fin N) id
    ((M_mat S).submatrix f f).det
  let l := ((d + 2 : ℝ) + Real.sqrt (d ^ 2 + 4 * d)) / 2
  have hl_pos : 0 < l := by
    have : 0 ≤ Real.sqrt (d ^ 2 + 4 * d) := Real.sqrt_nonneg _
    have : (0 : ℝ) < d + 2 := by positivity
    simp only [l]; linarith
  obtain ⟨hband_le1, hK_le_Q, hsep_raw, hα_lb, N₁, N₂, k, R, S₁,
    hN₁_ge2, hN₂_ge2, hS₁_deg, hS₁_gcd, hv₀_bd, hlen_bd, hN₂_lo, hN₂_hi, hR_X,
    hslice_bd, hW₀_card, hbv_budget_raw, hμ_l2, hbox_lb⟩ := hH4_X X hX_4
  have hsep : 4 * K * Q ^ 2 < P := by
    have hKQ : K * Q ^ 2 < X := hsep_raw
    change 4 * K * Q ^ 2 < 4 * X
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hKQ (by norm_num)
  have hbv_budget : 2000 * (Q : ℝ) ^ 7 * (K : ℝ) ^ 2 * (C * (1 - c') ^ k) ^ 2 ≤
      ((lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U))⁻¹ := by
    have hpos : (0 : ℝ) < (lg : ℝ) ^ 4 * (2 : ℝ) ^ (500 * U) := by positivity
    rw [← one_div, le_div_iff₀ hpos]
    simpa only [mul_assoc] using hbv_budget_raw
  have hQ₀_le_Q : Q₀ ≤ Q :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right U (by norm_num))) hK_le_Q
  let I : Finset ℕ := Icc (2 * N₂ / 5) (3 * N₂ / 5)
  have hI_pos_n : 0 < I.card := by
    simp only [I, Nat.card_Icc]; omega
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI_pos_n
  let bm {N} (S : Fin N → Finset (Fin s₀)) : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of ![![D 0 0 S + D 1 0 S, D 0 0 S], ![D 0 1 S + D 1 1 S, D 0 1 S]]
  have hbm_det_eq : ∀ (S : Fin N₂ → Finset (Fin s₀)),
      (bm S).det = D 0 1 S * D 1 0 S - D 0 0 S * D 1 1 S := by
    intro S; rw [Matrix.det_fin_two]; dsimp only [bm, Matrix.of_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let A₂ (j : ℕ) : Finset (Fin N₂ → Finset (Fin s₀)) :=
    (univ : Finset (Fin N₂ → Finset (Fin s₀))).filter fun S =>
      (∀ i, #(S i) = d) ∧ (∀ u : Fin s₀, N₂ ≤ 4 * #(univ.filter fun i => u ∈ S i) ∧ (u.1 = 0 → #(univ.filter fun i => u ∈ S i) = j)) ∧
      ∀ p ≤ Q, p.Prime → ¬((p : ℤ) ∣ D 0 1 S * D 1 0 S - D 0 0 S * D 1 1 S)
  let A₂_h4 (j : ℕ) : Finset (Fin N₂ → Finset (Fin s₀)) :=
    (univ : Finset (Fin N₂ → Finset (Fin s₀))).filter fun S =>
      (∀ i, #(S i) = d) ∧ (∀ u : Fin s₀, N₂ ≤ 4 * #(univ.filter fun i => u ∈ S i) ∧ (u.1 = 0 → #(univ.filter fun i => u ∈ S i) = j)) ∧
      ∀ p ≤ Q, p.Prime → ¬((p : ℤ) ∣ (bm S).det)
  have hA₂_eq : ∀ j : ℕ, A₂_h4 j = A₂ j := by
    intro j; ext S; simp only [A₂, A₂_h4, mem_filter, mem_univ, true_and, hbm_det_eq]
  let v₀ : Fin 2 → ℤ := ![D 0 0 S₁, D 0 1 S₁]
  let v (w : Fin k → Fin m₀ → Bool) : Fin 2 → ℤ := ((List.ofFn w).map hm).prod.mulVec v₀
  let W₀ : Finset (Fin k → Fin m₀ → Bool) :=
    (univ : Finset (Fin k → Fin m₀ → Bool)).filter fun w => (R : ℤ) ≤ v w 0 ∧ (R : ℤ) ≤ v w 1
  have hW₀_eq_H4 : (univ.filter fun w : Fin k → Fin m₀ → Bool => ∀ i : Fin 2, (R : ℤ) ≤ v w i) = W₀ := by
    ext w; simp only [W₀, mem_filter, mem_univ, true_and, Fin.forall_fin_two]
  have hW₀_card_eq : 2 ^ (m₀ * k) ≤ 2 * W₀.card := by
    rwa [hW₀_eq_H4] at hW₀_card
  have hW₀_pos_n : 0 < W₀.card := by
    have hpos : 0 < 2 ^ (m₀ * k) := by positivity
    exact Nat.pos_of_ne_zero fun hz => by
      have : 2 ^ (m₀ * k) ≤ 2 * W₀.card := hW₀_card_eq
      rw [hz, mul_zero] at this; omega
  let μ_j (j : ℕ) (q : ℕ × ℕ) : ℝ :=
    (((A₂ j ×ˢ W₀).filter fun t =>
      v t.2 0 * (D 0 0 t.1 + D 1 0 t.1) + v t.2 1 * D 0 0 t.1 = q.1 ∧
      v t.2 0 * (D 0 1 t.1 + D 1 1 t.1) + v t.2 1 * D 0 1 t.1 = q.2).card : ℝ) /
    (((A₂ j).card : ℝ) * (W₀.card : ℝ))
  let μ (q : ℕ × ℕ) : ℝ := (∑ j ∈ I, μ_j j q) / (I.card : ℝ)
  have hbm_iff_gen : ∀ (d00 d10 d01 d11 : ℤ) (vv : Fin 2 → ℤ) (a b : ℤ),
      Matrix.mulVec (Matrix.of ![![d00 + d10, d00], ![d01 + d11, d01]] : Matrix (Fin 2) (Fin 2) ℤ) vv = ![a, b] ↔
      vv 0 * (d00 + d10) + vv 1 * d00 = a ∧ vv 0 * (d01 + d11) + vv 1 * d01 = b := by
    intro d00 d10 d01 d11 vv a b
    simp only [funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (vv 0), mul_comm (vv 1)]
  have hμ_eq_h4 : ∀ q : ℕ × ℕ,
      (∑ j ∈ I, (((A₂_h4 j ×ˢ W₀).filter fun t => (bm t.1).mulVec (v t.2) = ![↑q.1, ↑q.2]).card : ℝ) /
        (((A₂_h4 j).card : ℝ) * (W₀.card : ℝ))) / (I.card : ℝ) = μ q := by
    intro q; simp only [μ, μ_j]; congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [hA₂_eq j]; congr 2; congr 1; ext ⟨S, w⟩
    simp only [mem_filter]
    exact and_congr_right fun _ => hbm_iff_gen (D 0 0 S) (D 1 0 S) (D 0 1 S) (D 1 1 S) (v w) ↑q.1 ↑q.2
  have hμ_l2' : ∑ a ∈ range P, ∑ b ∈ range P, μ (a, b) ^ 2 ≤ (lg : ℝ) ^ 2 / (X : ℝ) ^ 2 := by
    rw [hW₀_eq_H4, Finset.sum_product] at hμ_l2
    refine le_trans (le_of_eq ?_) hμ_l2
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    exact congr_arg (· ^ 2) (hμ_eq_h4 (a, b)).symm
  have hbox_lb' : ∀ x ∈ ((Ico X (2 * X)) ×ˢ range P).filter fun q =>
      let y := ⌊(α + c₀ / lg) * q.1⌋₊; y ≤ q.2 ∧ q.2 < y + max 1 ⌊c₁ * X / lg⌋₊ ∧ ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2),
      1000 * (2 * (h : ℝ) + 1) ^ 2 ≤
        ((((Ico X (2 * X)) ×ˢ range P).filter fun q =>
          let y := ⌊(α + c₀ / lg) * q.1⌋₊; y ≤ q.2 ∧ q.2 < y + max 1 ⌊c₁ * X / lg⌋₊ ∧ ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)).card : ℝ) *
        (lg : ℝ) ^ 2 * ∑ y ∈ Icc (x.1 - h) (x.1 + h) ×ˢ Icc (x.2 - h) (x.2 + h), μ y := by
    rw [hW₀_eq_H4] at hbox_lb
    intro x hx
    have hbx := hbox_lb x hx
    rw [← h_eq] at hbx
    refine le_trans hbx (le_of_eq ?_)
    congr 1; refine sum_congr rfl fun y _ => ?_
    exact hμ_eq_h4 y
  let Y (a : ℕ) := ⌊(α + c₀ / lg) * a⌋₊
  let H := max 1 ⌊c₁ * X / lg⌋₊
  let B_tgt := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
    ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  let B_h4 := ((Ico X (2 * X)) ×ˢ range P).filter fun q =>
    let y := ⌊(α + c₀ / lg) * q.1⌋₊
    y ≤ q.2 ∧ q.2 < y + max 1 ⌊c₁ * X / lg⌋₊ ∧ ∀ p ≤ Q, p.Prime → ¬(p ∣ q.1 ∧ p ∣ q.2)
  have hY_H_le : ∀ a ∈ Ico X (2 * X), Y a + H ≤ 2 * X + 1 := by
    intro a ha
    have ha_lt : a < 2 * X := (mem_Ico.mp ha).2
    have h1 : (Y a : ℝ) ≤ (α + c₀ / lg) * (2 * X) := by
      have haR : (a : ℝ) ≤ 2 * X := by exact_mod_cast ha_lt.le
      calc (Y a : ℝ) ≤ (α + c₀ / lg) * a := Nat.floor_le (by positivity)
        _ ≤ (α + c₀ / lg) * (2 * X) := mul_le_mul_of_nonneg_left haR (by positivity)
    have h3 : (Y a + H : ℝ) ≤ 2 * (X : ℝ) + 1 := by
      by_cases hc : c₁ * X / lg < 1
      · have hH1 : (H : ℝ) ≤ 1 := by
          have : ⌊c₁ * X / lg⌋₊ = 0 := Nat.floor_eq_zero.mpr hc
          simp only [H, this]; norm_num
        have hband' : α + c₀ / lg ≤ 1 := by
          linarith [div_nonneg hc₁_pos.le (Nat.cast_nonneg lg)]
        have h1' : (Y a : ℝ) ≤ 1 * (2 * (X : ℝ)) :=
          le_trans h1 (mul_le_mul_of_nonneg_right hband' (mul_nonneg (by norm_num) (Nat.cast_nonneg X)))
        linarith
      · push Not at hc
        have hH_le : (H : ℝ) ≤ c₁ * X / lg := by
          have : 1 ≤ ⌊c₁ * X / lg⌋₊ := Nat.floor_pos.mpr hc
          rw [show (H : ℝ) = (⌊c₁ * X / lg⌋₊ : ℝ) by simp only [H, max_eq_right this]]
          exact Nat.floor_le (by positivity)
        calc (Y a : ℝ) + (H : ℝ)
            ≤ (α + c₀ / lg) * (2 * X) + c₁ * X / lg := add_le_add h1 hH_le
          _ ≤ (α + c₀ / lg + c₁ / lg) * (2 * X) := by
              have : 0 ≤ c₁ * (X : ℝ) / lg := by positivity
              rw [show (α + c₀ / lg + c₁ / lg) * (2 * (X : ℝ)) =
                (α + c₀ / lg) * (2 * X) + 2 * (c₁ * X / lg) by ring]
              linarith
          _ ≤ 1 * (2 * X) := mul_le_mul_of_nonneg_right hband_le1 (by positivity)
          _ ≤ 2 * X + 1 := by linarith
    exact_mod_cast h3
  have hB_eq : B_tgt = B_h4 := by
    ext ⟨a, b⟩
    simp only [B_tgt, B_h4, mem_filter, mem_biUnion, mem_image, Prod.mk.injEq, mem_product, mem_range, mem_Ico]
    constructor
    · rintro ⟨⟨a', ⟨ha1, ha2⟩, b', ⟨hb1, hb2⟩, rfl, rfl⟩, hcop⟩
      have hltP : b' < P := by
        have := hY_H_le a' (mem_Ico.mpr ⟨ha1, ha2⟩); omega
      exact ⟨⟨⟨ha1, ha2⟩, hltP⟩, hb1, hb2, hcop⟩
    · rintro ⟨⟨⟨ha1, ha2⟩, _⟩, hb1, hb2, hcop⟩
      exact ⟨⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl, rfl⟩, hcop⟩
  have hB_sub : ∀ x ∈ B_tgt, x.1 < P ∧ x.2 < P := by
    intro ⟨a, b⟩ hx
    rw [hB_eq] at hx
    have ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hx).1
    exact ⟨by have := (mem_Ico.mp ha).2; omega, mem_range.mp hb⟩
  have hB_card : B_tgt.card ≤ X ^ 2 := by
    have hH_le_X : H ≤ X := by
      have hc1_le : c₁ / lg ≤ 1 := by
        linarith [show 0 ≤ α + c₀ / lg by positivity]
      have : c₁ * X / lg ≤ X := by
        calc c₁ * (X : ℝ) / lg = (c₁ / lg) * X := by ring
          _ ≤ 1 * X := mul_le_mul_of_nonneg_right hc1_le (Nat.cast_nonneg _)
          _ = X := one_mul _
      have hf : ⌊c₁ * X / lg⌋₊ ≤ X := Nat.floor_le_of_le this
      exact max_le (by omega) hf
    calc B_tgt.card
        ≤ ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).card := card_filter_le _ _
      _ ≤ ∑ a ∈ Ico X (2 * X), ((Ico (Y a) (Y a + H)).image (a, ·)).card := card_biUnion_le
      _ ≤ ∑ _a ∈ Ico X (2 * X), H := sum_le_sum fun a _ =>
          le_trans card_image_le (by simp [Nat.card_Ico])
      _ = X * H := by simp [Nat.card_Ico]; omega
      _ ≤ X * X := Nat.mul_le_mul_left X hH_le_X
      _ = X ^ 2 := by ring
  have hB_boxM : ∀ x ∈ B_tgt,
      let M := ⌊(P : ℝ) / (2 : ℝ) ^ (5000 * U)⌋₊
      M < x.1 ∧ x.1 + M < P ∧ M < x.2 ∧ x.2 + M < P := by
    intro ⟨a, b⟩ hx
    rw [hB_eq] at hx
    have ⟨ha1, ha2⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp hx).1).1
    have ⟨hb1, hb2, _⟩ := (mem_filter.mp hx).2
    set qK : ℝ := (2 : ℝ) ^ (5000 * U)
    have hqK_ge8 : (8 : ℝ) ≤ qK := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (5000 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hX_gt_qK : 2 * qK < (X : ℝ) := by
      have hsepR : 4 * (K : ℝ) * (Q₀ : ℝ) ^ 2 < (P : ℝ) := by
        have h1 : 4 * K * Q₀ ^ 2 ≤ 4 * K * Q ^ 2 :=
          Nat.mul_le_mul_left (4 * K) (Nat.pow_le_pow_left hQ₀_le_Q 2)
        exact_mod_cast lt_of_le_of_lt h1 hsep
      have hPR : (P : ℝ) = 4 * (X : ℝ) := by exact_mod_cast (rfl : P = 4 * X)
      have hKR : (K : ℝ) = (2 : ℝ) ^ (20000 * U) := by push_cast [K]; rfl
      have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 Q₀ (by positivity)
      have h2qK_le_K : 2 * qK ≤ (K : ℝ) := by
        rw [hKR]; simp only [qK]
        calc 2 * (2 : ℝ) ^ (5000 * U) = (2 : ℝ) ^ (5000 * U) * 2 := mul_comm _ _
          _ = (2 : ℝ) ^ (5000 * U + 1) := (pow_succ (2 : ℝ) (5000 * U)).symm
          _ ≤ (2 : ℝ) ^ (20000 * U) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4K : 4 * (K : ℝ) < 4 * (X : ℝ) := by
        calc 4 * (K : ℝ) = 4 * (K : ℝ) * 1 := (mul_one _).symm
          _ ≤ 4 * (K : ℝ) * (Q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg (by norm_num) (Nat.cast_nonneg K))
          _ < (P : ℝ) := hsepR
          _ = 4 * (X : ℝ) := hPR
      linarith
    set M := ⌊(P : ℝ) / qK⌋₊
    have hM_le : (M : ℝ) ≤ 4 * (X : ℝ) / qK := by
      have : (P : ℝ) = 4 * (X : ℝ) := by exact_mod_cast (rfl : P = 4 * X)
      rw [← this]; exact Nat.floor_le (by positivity)
    have hM_lt_X : M < X := by
      have : (M : ℝ) < (X : ℝ) := by
        calc (M : ℝ) ≤ 4 * (X : ℝ) / qK := hM_le
          _ ≤ 4 * (X : ℝ) / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqK_ge8
          _ < (X : ℝ) := by linarith [show (0 : ℝ) < X by exact_mod_cast (by omega : 0 < X)]
      exact_mod_cast this
    have hM_lt_b : M < b := by
      have hαX : (M : ℝ) + 2 < α * (X : ℝ) := by
        have h1 : 5 * (X : ℝ) / qK ≤ α * (X : ℝ) := by
          have hqK_pos : 0 < qK := by positivity
          calc 5 * (X : ℝ) / qK = (5 / qK) * X := by ring
            _ ≤ α * X := mul_le_mul_of_nonneg_right ((div_le_iff₀ hqK_pos).mpr hα_lb) (Nat.cast_nonneg _)
        have h2 : 2 < (X : ℝ) / qK := (lt_div_iff₀ (by positivity : 0 < qK)).mpr hX_gt_qK
        have h3 : 5 * (X : ℝ) / qK = 4 * (X : ℝ) / qK + (X : ℝ) / qK := by ring
        linarith
      have hfl : M + 1 ≤ ⌊(α + c₀ / lg) * a⌋₊ := by
        refine Nat.le_floor ?_
        have haX : (X : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hle : α * (X : ℝ) ≤ (α + c₀ / lg) * a := by
          calc α * X ≤ (α + c₀ / lg) * X := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ c₀ / lg by positivity]) (Nat.cast_nonneg _)
            _ ≤ (α + c₀ / lg) * a := mul_le_mul_of_nonneg_left haX (by positivity)
        push_cast; linarith
      dsimp only [Y] at hb1; omega
    have hb_le : b ≤ 2 * X := by
      have := hY_H_le a (mem_Ico.mpr ⟨ha1, ha2⟩); dsimp only [Y, H] at this hb2; omega
    exact ⟨by omega, by omega, hM_lt_b, by omega⟩
  have hB_cop : ∀ x ∈ B_tgt, ∀ q ∈ Icc 1 Q₀, ∀ p ≤ q, p.Prime → ¬(p ∣ x.1 ∧ p ∣ x.2) := by
    intro x hx q hq p hp hpr
    exact (mem_filter.mp hx).2 p (le_trans hp (le_trans (mem_Icc.mp hq).2 hQ₀_le_Q)) hpr
  by_cases hB_empty : B_tgt.card = 0
  · refine ⟨fun _ => 0, fun _ _ _ => rfl, ?_⟩
    have hemp : B_tgt = ∅ := card_eq_zero.mp hB_empty
    change ∑ q ∈ B_tgt, ((0 : ℝ) - 1 / (B_tgt.card : ℝ)) ^ 2 ≤ 1 / ((B_tgt.card : ℝ) * (2 : ℝ) ^ (500 * U))
    rw [hemp]; simp
  have hB_pos' : 0 < B_tgt.card := Nat.pos_of_ne_zero hB_empty
  -- Deduce R ≥ X^(1/20) from hR_X and N₂ log l ≤ (9/10) log X
  have hR_lb : (X : ℝ) ^ (1 / 20 : ℝ) ≤ (R : ℝ) := by
    have hXposR : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
    have h2U_20 : ((2 : ℝ) ^ U) ^ 20 ≤ (X : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 * U) ≤ (2 : ℝ) ^ (20000 * U) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (20000 * U) ≤ (Q : ℝ) := by exact_mod_cast hK_le_Q
      have h3 : (Q : ℝ) ≤ (X : ℝ) ^ η := Nat.floor_le (Real.rpow_nonneg hXposR.le _)
      have h4 : (X : ℝ) ^ η ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith [hη_lt])
      rw [Real.rpow_one] at h4
      rw [← pow_mul, mul_comm]
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    have h2U_le : (2 : ℝ) ^ U ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ U := pow_nonneg (by norm_num) U
      calc (2 : ℝ) ^ U = (((2 : ℝ) ^ U) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_mul hpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
            apply Real.rpow_le_rpow (Real.rpow_nonneg hpos _) _ (by norm_num)
            exact_mod_cast h2U_20
    have hlg_le : (lg : ℝ) ^ (2 * s₀) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
      le_trans (pow_le_pow_right₀ (by exact_mod_cast hlg1 : (1 : ℝ) ≤ lg) (by omega))
        (le_trans hlg_bd h2U_le)
    have hlN_le : l ^ N₂ ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_natCast l N₂, Real.rpow_def_of_pos hl_pos, Real.rpow_def_of_pos hXposR]
      exact Real.exp_le_exp.mpr (by linarith [hN₂_hi])
    have hden_pos : 0 < l ^ N₂ * (lg : ℝ) ^ (2 * s₀) :=
      mul_pos (pow_pos hl_pos N₂) (pow_pos (Nat.cast_pos.mpr hlg1) (2 * s₀))
    have hden_le : l ^ N₂ * (lg : ℝ) ^ (2 * s₀) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
      calc l ^ N₂ * (lg : ℝ) ^ (2 * s₀)
          ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) :=
            mul_le_mul hlN_le hlg_le (pow_nonneg (Nat.cast_nonneg lg) _) (Real.rpow_nonneg hXposR.le _)
        _ = (X : ℝ) ^ (19 / 20 : ℝ) := by rw [← Real.rpow_add hXposR]; norm_num
    have hdiv_ge : (X : ℝ) ^ (1 / 20 : ℝ) ≤ (X : ℝ) / (l ^ N₂ * (lg : ℝ) ^ (2 * s₀)) := by
      rw [le_div_iff₀ hden_pos]
      calc (X : ℝ) ^ (1 / 20 : ℝ) * (l ^ N₂ * (lg : ℝ) ^ (2 * s₀))
          ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hXposR.le _)
        _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hXposR]; norm_num
        _ = (X : ℝ) := Real.rpow_one _
    have hR_ge : (X : ℝ) / (l ^ N₂ * (lg : ℝ) ^ (2 * s₀)) ≤ (R : ℝ) := by
      rw [div_le_iff₀ hden_pos]; linarith [hR_X]
    exact le_trans hdiv_ge hR_ge
  -- Deduce H2 decoupling bound `hdec` for μ by averaging over slices j ∈ I
  let eR_f (f : ℕ × ℕ → ℝ) (β : ℝ × ℝ) : ℂ :=
    ∑ a ∈ range P, ∑ b ∈ range P, (f (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β.1 * a + β.2 * b))
  have heR_avg : ∀ β : ℝ × ℝ, eR_f μ β = (1 / (I.card : ℂ)) * ∑ j ∈ I, eR_f (μ_j j) β := by
    intro β
    simp only [eR_f, μ, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum, sum_mul]
    rw [sum_comm]; conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hdec : ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ a b : ℤ, Int.gcd (Int.gcd a b) q = 1 →
      ∀ r : ZMod P × ZMod P, |(q : ℤ) * r.1.val - a * P| ≤ K * q → |(q : ℤ) * r.2.val - b * P| ≤ K * q →
        ‖eR_f μ (r.1.val / P, r.2.val / P) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ) *
            eR_f μ (r.1.val / P - a / q, r.2.val / P - b / q)‖ ≤ (C * (1 - c') ^ k) * q ^ 2 := by
    intro q _ hqQ a b hgab r ha hb
    set fac : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)
    have hdiff_avg : eR_f μ (r.1.val / P, r.2.val / P) - fac * eR_f μ (r.1.val / P - a / q, r.2.val / P - b / q) =
        (1 / (I.card : ℂ)) * ∑ j ∈ I,
          (eR_f (μ_j j) (r.1.val / P, r.2.val / P) - fac * eR_f (μ_j j) (r.1.val / P - a / q, r.2.val / P - b / q)) := by
      rw [heR_avg, heR_avg, sum_sub_distrib, ← mul_sum, mul_sub]; ring
    have hslice_dec : ∀ j ∈ I,
        ‖eR_f (μ_j j) (r.1.val / P, r.2.val / P) - fac * eR_f (μ_j j) (r.1.val / P - a / q, r.2.val / P - b / q)‖ ≤
          (C * (1 - c') ^ k) * q ^ 2 := by
      intro j hj
      have ⟨hAj_pos_raw, hbm_bd_raw⟩ := hslice_bd j hj
      have hAj_pos : 0 < (A₂ j).card := by rwa [← hA₂_eq j]
      let eqv := (A₂ j).equivFin
      let M_gl : Fin (A₂ j).card → Matrix (Fin 2) (Fin 2) ℤ := fun i => bm (eqv.symm i).1
      have hM_det : ∀ i, ∀ p ≤ Q, p.Prime → ¬((p : ℤ) ∣ (M_gl i).det) := by
        intro i p hp hpr
        have hS := (mem_filter.mp (eqv.symm i).2).2.2.2 p hp hpr
        dsimp only [M_gl]; rwa [hbm_det_eq]
      have hM_bd : ∀ i a' b', 0 ≤ M_gl i a' b' ∧ (M_gl i a' b' : ℝ) ≤ (X : ℝ) ^ (91 / 100 : ℝ) := by
        intro i a' b'
        have hmem : (eqv.symm i).1 ∈ A₂_h4 j := (hA₂_eq j).symm ▸ (eqv.symm i).2
        exact hbm_bd_raw (eqv.symm i).1 hmem a' b'
      have hH2_app := hH2 X Q K k (A₂ j).card R η M_gl v₀ hX16 hη_pos hη_le_η₁ rfl rfl hK_le_Q hsep hR_lb
        hAj_pos hS₁_gcd hv₀_bd hM_bd hM_det
      have hW₀_card' : 2 ^ (m₀ * k) ≤
          2 * ((univ : Finset (Fin k → Fin m₀ → Bool)).filter fun w =>
            let vw := ((List.ofFn w).map hm).prod.mulVec v₀; (R : ℤ) ≤ vw 0 ∧ (R : ℤ) ≤ vw 1).card := hW₀_card_eq
      have hH2_r := hH2_app hW₀_card' q hqQ a b hgab r ha hb
      have hμj_eq : ∀ q' : ℕ × ℕ,
          (((univ : Finset (Fin (A₂ j).card × (Fin k → Fin m₀ → Bool))).filter fun t =>
            t.2 ∈ W₀ ∧ (M_gl t.1).mulVec (v t.2) = ![↑q'.1, ↑q'.2]).card : ℝ) /
            (((A₂ j).card : ℝ) * (W₀.card : ℝ)) = μ_j j q' := by
        intro q'
        simp only [μ_j]; congr 2
        refine card_bij (fun t _ => ((eqv.symm t.1).1, t.2)) ?_ ?_ ?_
        · intro ⟨i, w⟩ ht
          have ⟨hw, hvec⟩ := (mem_filter.mp ht).2
          have ⟨h0, h1⟩ := (hbm_iff_gen (D 0 0 (eqv.symm i).1) (D 1 0 (eqv.symm i).1)
            (D 0 1 (eqv.symm i).1) (D 1 1 (eqv.symm i).1) (v w) ↑q'.1 ↑q'.2).mp hvec
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(eqv.symm i).2, hw⟩, h0, h1⟩
        · intro ⟨i1, w1⟩ _ ⟨i2, w2⟩ _ heq
          have h1 : eqv.symm i1 = eqv.symm i2 := Subtype.ext (congr_arg Prod.fst heq)
          exact Prod.ext (eqv.symm.injective h1) (by simpa using congr_arg Prod.snd heq)
        · intro ⟨S, w⟩ hSw
          simp only [mem_filter, mem_product] at hSw
          obtain ⟨⟨hS, hw⟩, h0, h1⟩ := hSw
          refine ⟨(eqv ⟨S, hS⟩, w), mem_filter.mpr ⟨mem_univ _, hw, ?_⟩, ?_⟩
          · dsimp only [M_gl]; rw [Equiv.symm_apply_apply]
            exact (hbm_iff_gen (D 0 0 S) (D 1 0 S) (D 0 1 S) (D 1 1 S) (v w) ↑q'.1 ↑q'.2).mpr ⟨h0, h1⟩
          · simp only [Equiv.symm_apply_apply]
      have heR_eq_h2 : ∀ β : ℝ × ℝ, eR_f (μ_j j) β =
          ∑ x ∈ range (4 * X), ∑ x_1 ∈ range (4 * X),
            ((((univ : Finset (Fin (A₂ j).card × (Fin k → Fin m₀ → Bool))).filter fun t =>
              t.2 ∈ W₀ ∧ (M_gl t.1).mulVec (((List.ofFn t.2).map hm).prod.mulVec v₀) = ![↑x, ↑x_1]).card : ℝ) /
              (((A₂ j).card : ℝ) * (W₀.card : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((β.1 : ℂ) * x + (β.2 : ℂ) * x_1)) := by
        intro β
        change ∑ x ∈ range P, ∑ x_1 ∈ range P, (μ_j j (x, x_1) : ℂ) * _ = _
        refine sum_congr rfl fun x _ => sum_congr rfl fun x_1 _ => ?_
        rw [← hμj_eq (x, x_1)]
        congr 1; simp only [v, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
      refine (le_of_eq ?_).trans hH2_r
      congr 1
      rw [heR_eq_h2, heR_eq_h2]
      dsimp only [fac, P, primCard]
      congr 1
      · refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
        congr 1; push_cast; rfl
      · congr 1
        refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
        congr 1; push_cast; rfl
    rw [hdiff_avg, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hinv_nn : (0 : ℝ) ≤ (I.card : ℝ)⁻¹ := inv_nonneg.mpr hI_pos.le
    calc (I.card : ℝ)⁻¹ * ‖∑ j ∈ I, (eR_f (μ_j j) (r.1.val / P, r.2.val / P) - fac * eR_f (μ_j j) (r.1.val / P - a / q, r.2.val / P - b / q))‖
        ≤ (I.card : ℝ)⁻¹ * ∑ j ∈ I, ‖eR_f (μ_j j) (r.1.val / P, r.2.val / P) - fac * eR_f (μ_j j) (r.1.val / P - a / q, r.2.val / P - b / q)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le I _) hinv_nn
      _ ≤ (I.card : ℝ)⁻¹ * ∑ _j ∈ I, ((C * (1 - c') ^ k) * q ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hslice_dec) hinv_nn
      _ = (C * (1 - c') ^ k) * q ^ 2 := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul]
  -- Deduce H3 minor-arc L² bound `hminor` for μ by averaging ν(·; w) over w ∈ W₀!
  let maj_tight : Finset (ZMod P × ZMod P) := (univ : Finset (ZMod P × ZMod P)).filter fun r =>
    ∃ q ∈ Icc 1 Q, ∃ a₁ a₂ : ℤ, Int.gcd (Int.gcd a₁ a₂) q = 1 ∧
      |(q : ℤ) * r.1.val - a₁ * P| ≤ K₀ * q ∧ |(q : ℤ) * r.2.val - a₂ * P| ≤ K₀ * q
  let eF (f : ℕ × ℕ → ℝ) (r : ZMod P × ZMod P) : ℂ :=
    ∑ a ∈ range P, ∑ b ∈ range P, (f (a, b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r.1.val * a + r.2.val * b : ℕ) : ℂ) / P))
  have hminor : (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖eF μ r‖ ^ 2 ≤
      (lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) := by
    let ν (w : Fin k → Fin m₀ → Bool) (q' : ℕ × ℕ) : ℝ :=
      (1 / (I.card : ℝ)) * ∑ j ∈ I,
        (((A₂ j).filter fun S =>
          v w 0 * (D 0 0 S + D 1 0 S) + v w 1 * D 0 0 S = q'.1 ∧
          v w 0 * (D 0 1 S + D 1 1 S) + v w 1 * D 0 1 S = q'.2).card : ℝ) / ((A₂ j).card : ℝ)
    have hμ_avg : ∀ q' : ℕ × ℕ, μ q' = (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀, ν w q' := by
      intro q'
      simp only [μ, μ_j, ν, ← mul_sum]
      rw [sum_comm]
      rw [show (1 / (W₀.card : ℝ)) * ((1 / (I.card : ℝ)) * ∑ j ∈ I, ∑ w ∈ W₀,
          (((A₂ j).filter fun S =>
            v w 0 * (D 0 0 S + D 1 0 S) + v w 1 * D 0 0 S = q'.1 ∧
            v w 0 * (D 0 1 S + D 1 1 S) + v w 1 * D 0 1 S = q'.2).card : ℝ) / ((A₂ j).card : ℝ)) =
          (∑ j ∈ I, (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀,
            (((A₂ j).filter fun S =>
              v w 0 * (D 0 0 S + D 1 0 S) + v w 1 * D 0 0 S = q'.1 ∧
              v w 0 * (D 0 1 S + D 1 1 S) + v w 1 * D 0 1 S = q'.2).card : ℝ) / ((A₂ j).card : ℝ)) / (I.card : ℝ) by
        rw [div_eq_inv_mul, ← mul_sum]; ring]
      congr 1; refine sum_congr rfl fun j hj => ?_
      have hAj_pos : 0 < (A₂ j).card := by have := (hslice_bd j hj).1; rwa [← hA₂_eq j]
      rw [← sum_div]
      have hcnt : ((A₂ j ×ˢ W₀).filter fun t =>
          v t.2 0 * (D 0 0 t.1 + D 1 0 t.1) + v t.2 1 * D 0 0 t.1 = q'.1 ∧
          v t.2 0 * (D 0 1 t.1 + D 1 1 t.1) + v t.2 1 * D 0 1 t.1 = q'.2).card =
          ∑ w ∈ W₀, ((A₂ j).filter fun S =>
            v w 0 * (D 0 0 S + D 1 0 S) + v w 1 * D 0 0 S = q'.1 ∧
            v w 0 * (D 0 1 S + D 1 1 S) + v w 1 * D 0 1 S = q'.2).card := by
        rw [card_filter, sum_product_right]
        refine sum_congr rfl fun w _ => (card_filter _ _).symm
      rw [hcnt, Nat.cast_sum]
      have hWne : (W₀.card : ℝ) ≠ 0 := by exact_mod_cast hW₀_pos_n.ne'
      have hAne : ((A₂ j).card : ℝ) ≠ 0 := by exact_mod_cast hAj_pos.ne'
      field_simp [hWne, hAne]
    have heF_avg : ∀ r : ZMod P × ZMod P, eF μ r = (1 / (W₀.card : ℂ)) * ∑ w ∈ W₀, eF (ν w) r := by
      intro r; simp only [eF, hμ_avg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum, sum_mul]
      rw [sum_comm]; conv_lhs => arg 2; ext a; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have hjensen : ∀ r : ZMod P × ZMod P, ‖eF μ r‖ ^ 2 ≤ (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 := by
      intro r; rw [heF_avg r, norm_mul, mul_pow]
      have hWposR : (0 : ℝ) < W₀.card := Nat.cast_pos.mpr hW₀_pos_n
      have h1 : ‖(1 / (W₀.card : ℂ))‖ ^ 2 = 1 / (W₀.card : ℝ) ^ 2 := by
        rw [one_div, norm_inv, Complex.norm_natCast, inv_pow, one_div]
      have h2 : ‖∑ w ∈ W₀, eF (ν w) r‖ ^ 2 ≤ (W₀.card : ℝ) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 := by
        calc ‖∑ w ∈ W₀, eF (ν w) r‖ ^ 2
            ≤ (∑ w ∈ W₀, ‖eF (ν w) r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ w ∈ W₀, (1 : ℝ) * ‖eF (ν w) r‖) ^ 2 := by simp only [one_mul]
          _ ≤ (∑ _w ∈ W₀, (1 : ℝ) ^ 2) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (W₀.card : ℝ) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 := by simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      calc (1 / (W₀.card : ℝ) ^ 2) * ‖∑ w ∈ W₀, eF (ν w) r‖ ^ 2
          ≤ (1 / (W₀.card : ℝ) ^ 2) * ((W₀.card : ℝ) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (sq_nonneg _))
        _ = (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 := by
            rw [← mul_assoc]; congr 1
            rw [one_div, one_div, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hWposR.ne', mul_one]
    have hnu_bd : ∀ w ∈ W₀, (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖eF (ν w) r‖ ^ 2 ≤
        (lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) := by
      intro w hw
      have ⟨hw0, hw1⟩ := (mem_filter.mp hw).2
      have hv0_bd : (X : ℝ) ≤ l ^ N₂ * (v w 0 : ℝ) * (lg : ℝ) ^ (2 * s₀) := by
        have hR0 : (R : ℝ) ≤ (v w 0 : ℝ) := by exact_mod_cast hw0
        calc (X : ℝ) ≤ l ^ N₂ * (R : ℝ) * (lg : ℝ) ^ (2 * s₀) := hR_X
          _ ≤ l ^ N₂ * (v w 0 : ℝ) * (lg : ℝ) ^ (2 * s₀) := by gcongr
      have hv1_bd : (X : ℝ) ≤ l ^ N₂ * (v w 1 : ℝ) * (lg : ℝ) ^ (2 * s₀) := by
        have hR1 : (R : ℝ) ≤ (v w 1 : ℝ) := by exact_mod_cast hw1
        calc (X : ℝ) ≤ l ^ N₂ * (R : ℝ) * (lg : ℝ) ^ (2 * s₀) := hR_X
          _ ≤ l ^ N₂ * (v w 1 : ℝ) * (lg : ℝ) ^ (2 * s₀) := by gcongr
      have hgcd_vw : Int.gcd (v w 0) (v w 1) = 1 := by
        have hdet_prod : ((List.ofFn w).map hm).prod.det = 1 := by
          induction (List.ofFn w) with
          | nil => exact Matrix.det_one
          | cons b bs ih => rw [List.map_cons, List.prod_cons, Matrix.det_mul, hdet_m b, ih, one_mul]
        rw [show v w = ((List.ofFn w).map hm).prod.mulVec v₀ from rfl, sl2_preserves_gcd _ hdet_prod]
        exact hS₁_gcd
      have h3 := hH3_X X hX_3 N₂ hN₂_ge2 (v w) hN₂_lo hN₂_hi hgcd_vw hv0_bd hv1_bd
      rw [← hU_eq] at h3
      refine le_of_eq_of_le ?_ h3
      congr 1
    calc (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖eF μ r‖ ^ 2
        ≤ (1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀, ‖eF (ν w) r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hjensen r) (by positivity)
      _ = (1 / (W₀.card : ℝ)) * ∑ w ∈ W₀, ((1 / (P : ℝ) ^ 2) * ∑ r ∉ maj_tight, ‖eF (ν w) r‖ ^ 2) := by
          rw [← mul_sum, sum_comm, mul_left_comm]; congr 1; rw [mul_sum]
      _ ≤ (1 / (W₀.card : ℝ)) * ∑ _w ∈ W₀, ((lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hnu_bd) (div_nonneg zero_le_one (Nat.cast_nonneg W₀.card))
      _ = (lg : ℝ) ^ (8 * s₀) / ((X : ℝ) ^ 2 * (2 : ℝ) ^ (503 * U)) := by
          have hWne : (W₀.card : ℝ) ≠ 0 := by exact_mod_cast hW₀_pos_n.ne'
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hWne, one_mul]
  -- Define model density ρ, prove L² closeness via four_region_parseval, lower bound via fejer_rho_lower_bound, reweight!
  let ρ (x : ℕ × ℕ) : ℝ := ((1 / (P : ℂ) ^ 2) *
    ∑ q ∈ Icc 1 Q₀, if hq0 : q = 0 then 0 else
      letI : NeZero q := ⟨hq0⟩
      ∑ ab ∈ (range q ×ˢ range q).filter (fun ab : ℕ × ℕ => Nat.gcd (Nat.gcd ab.1 ab.2) q = 1),
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (primCard q : ℂ)) *
        ∑ u ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ), ∑ v ∈ Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
          (((1 - |(u : ℝ)| / (K : ℝ)) * (1 - |(v : ℝ)| / (K : ℝ)) : ℝ) : ℂ) *
          eR_f μ (((u : ℝ) - ((ab.1 : ℝ) * P / q - ⌊(ab.1 : ℝ) * P / q + 1 / 2⌋)) / P,
                  ((v : ℝ) - ((ab.2 : ℝ) * P / q - ⌊(ab.2 : ℝ) * P / q + 1 / 2⌋)) / P) *
          e1 P (-(((⌊(ab.1 : ℝ) * P / q + 1 / 2⌋ + u : ℤ) : ℝ) * x.1 +
                  ((⌊(ab.2 : ℝ) * P / q + 1 / 2⌋ + v : ℤ) : ℝ) * x.2))).re
  have hsep₀ : 4 * K * Q₀ ^ 2 < P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (4 * K) (Nat.pow_le_pow_left hQ₀_le_Q 2)) hsep
  have hμ_nn : ∀ y : ℕ × ℕ, 0 ≤ μ y := fun _ =>
    div_nonneg (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _)
  have hρ_lb : ∀ x ∈ B_tgt, 1 / (lg : ℝ) ^ 2 ≤ (B_tgt.card : ℝ) * ρ x := by
    intro x hx
    have h1 := fejer_rho_lower_bound (rfl : P = 4 * X) hX16 rfl rfl hU hsep₀ hlg1 hlg3_U
      B_tgt hB_card hB_pos' hB_cop hB_boxM μ hμ_nn hμ_l2'
      (fun y hy => by
        have hy4 : y ∈ B_h4 := hB_eq ▸ hy
        have hb := hbox_lb' y hy4
        change 1000 * (2 * (h : ℝ) + 1) ^ 2 ≤ (B_h4.card : ℝ) * (lg : ℝ) ^ 2 * _ at hb
        rwa [← hB_eq] at hb) x hx
    rw [one_div, inv_le_iff_one_le_mul₀ (sq_pos_of_pos (Nat.cast_pos.mpr hlg1))]
    have : (B_tgt.card : ℝ) * ρ x * (lg : ℝ) ^ 2 = (B_tgt.card : ℝ) * (lg : ℝ) ^ 2 * ρ x := by ring
    rwa [this]
  have hl2_ρ : ∑ x ∈ B_tgt, (μ x - ρ x) ^ 2 ≤ ((1 / (lg : ℝ) ^ 2) ^ 2) / ((B_tgt.card : ℝ) * (2 : ℝ) ^ (500 * U)) :=
    four_region_parseval (rfl : P = 4 * X) hX16 hU hlg1 (by omega : 1 ≤ s₀) rfl rfl rfl hQ₀_le_Q hsep
      B_tgt hB_card hB_pos' hB_sub hlg_bd μ hμ_nn hμ_l2'
      (C * (1 - c') ^ k) (mul_nonneg hC_pos.le (pow_nonneg (by linarith) k)) hbv_budget hdec hminor
  let hit := B_tgt.filter fun q => ∃ (N₁' N₂' : ℕ) (_ : 2 ≤ N₁') (_ : 2 ≤ N₂')
    (S₁' : Fin N₁' → Finset (Fin s₀)) (S₂' : Fin N₂' → Finset (Fin s₀)) (w : List (Fin m₀ → Bool)),
    (∀ i, #(S₁' i) = d) ∧ (∀ j, #(S₂' j) = d) ∧
    ↑(N₁' + (m₀ + 1) * w.length + N₂' + 2 * s₀ - 1) ≤ δ * Real.log X ∧
    Int.gcd (D 0 0 S₁') (D 0 1 S₁') = 1 ∧
    let v₁ := (w.map hm).prod.mulVec ![D 0 0 S₁', D 0 1 S₁']
    v₁ 0 * (D 0 0 S₂' + D 1 0 S₂') + v₁ 1 * D 0 0 S₂' = q.1 ∧
    v₁ 0 * (D 0 1 S₂' + D 1 1 S₂') + v₁ 1 * D 0 1 S₂' = q.2
  have hsupp : ∀ q ∈ B_tgt, q ∉ hit → μ q = 0 := by
    intro q hq hnh
    simp only [μ]
    suffices hzero : ∀ j ∈ I, μ_j j q = 0 by
      rw [sum_eq_zero hzero, zero_div]
    intro j _
    suffices hfilt : ((A₂ j ×ˢ W₀).filter fun t =>
        v t.2 0 * (D 0 0 t.1 + D 1 0 t.1) + v t.2 1 * D 0 0 t.1 = q.1 ∧
        v t.2 0 * (D 0 1 t.1 + D 1 1 t.1) + v t.2 1 * D 0 1 t.1 = q.2) = ∅ by
      simp [μ_j, hfilt]
    refine Finset.eq_empty_of_forall_notMem fun ⟨S₂, w⟩ ht => hnh ?_
    simp only [mem_filter, mem_product] at ht
    obtain ⟨hmem, h0, h1⟩ := ht
    exact mem_filter.mpr ⟨hq, N₁, N₂, hN₁_ge2, hN₂_ge2, S₁, S₂, List.ofFn w, hS₁_deg,
      (mem_filter.mp hmem.1).2.1, by rwa [List.length_ofFn], hS₁_gcd, h0, h1⟩
  have hres := reweight_l2_bound B_tgt hit U (1 / (lg : ℝ) ^ 2) μ ρ (by positivity) hsupp hρ_lb hl2_ρ
  rw [hU_eq] at hres
  exact hres

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2_H3_R4
