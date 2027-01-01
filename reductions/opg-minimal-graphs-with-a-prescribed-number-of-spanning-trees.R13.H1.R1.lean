import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H1.R1
-- Splits R13.H1 into three clean, decoupled hypotheses (all ≤ 2000 chars):
--   H1: Exact elementary prefix-toggle complement-Laplacian theorem
--       ∀ m b n, |C(m, b, n).det| = |n| (proved completely in R13.H1.R1.H1.lean!).
--   H2: Complement-Laplacian / Desnanot-Jacobi deduction of det(hkMat b) = 1 from |C.det| = |n|.
--   H3: Kirchhoff graph-theoretic realization of an H_{m+1}(b)-chain glued with S₁ and S₂.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

/-- Elementary prefix-toggle complement-Laplacian determinant theorem: for every `m : ℕ`,
bitstring `b : Fin m → Bool`, and integer `n : ℤ`, replacing column `w` (`0` if `m = 0`, else
`m + 1`) of `A = n I - L(H_comp(m, b))` by `e₀ - e₁` yields `|det| = |n|`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (b : Fin m → Bool) (n : ℤ),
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
      else if i = j then n - #(univ.filter (cadj i ·))
      else if cadj i j then 1 else 0
    |C.det| = |n|

/-- Complement-Laplacian / Desnanot–Jacobi bridge: `|C(m, b, m + 3).det| = m + 3` implies
`det(hkMat m b) = 1` for every `m : ℕ` and `b : Fin m → Bool`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (b : Fin m → Bool),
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
    let adj (i j:Fin (m+3)):Bool:=if hij:i=j then false else let a:=min i.1 j.1;let c:=max i.1 j.1
      if hc:c=m+2 then true else if hc1:c=1 then false else let w':=if c=2 then 0 else c-1
      if b ⟨c-2,by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w') else decide (a≠w')
    let L:Matrix (Fin (m+3)) _ ℤ:=.of fun i j=>if i=j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
    let dl {k} (f:Fin k→Fin (m+3)):=(L.submatrix f f).det
    let s (i:Fin m):Finset (Fin (m+3)):=if i.1=0 then {⟨0,by omega⟩,⟨1,by omega⟩} else {⟨i.1+1,by omega⟩}
    Matrix.det (![![dl fun i:Fin (m+1)=>⟨i.1+2,by omega⟩,dl fun i:Fin (m+2)=>⟨i.1+1,by omega⟩],
       ![(Matrix.of fun i j:Fin m=>∑ r∈s i,∑ t∈s j,L r t).det,dl fun i:Fin (m+1)=>⟨i.1,by omega⟩]]) = 1

/-- Kirchhoff graph-theoretic realization of an `H_{m+1}(b)`-chain acting on `S₁` and
R8-glued with `S₂`. -/
def H3 : Prop :=
  let hm {m} (b:Fin m→Bool):Matrix (Fin 2) _ ℤ:=
    let adj (i j:Fin (m+3)):Bool:=if hij:i=j then false else let a:=min i.1 j.1;let c:=max i.1 j.1
      if hc:c=m+2 then true else if hc1:c=1 then false else let w:=if c=2 then 0 else c-1
      if b ⟨c-2,by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w) else decide (a≠w)
    let L:Matrix (Fin (m+3)) _ ℤ:=.of fun i j=>if i=j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
    let dl {k} (f:Fin k→Fin (m+3)):=(L.submatrix f f).det
    let s (i:Fin m):Finset (Fin (m+3)):=if i.1=0 then {⟨0,by omega⟩,⟨1,by omega⟩} else {⟨i.1+1,by omega⟩}
    ![![dl fun i:Fin (m+1)=>⟨i.1+2,by omega⟩,dl fun i:Fin (m+2)=>⟨i.1+1,by omega⟩],
      ![(Matrix.of fun i j:Fin m=>∑ r∈s i,∑ t∈s j,L r t).det,dl fun i:Fin (m+1)=>⟨i.1,by omega⟩]]
  ∀ (m N₁ N₂ d s₀:ℕ) (S₁:Fin N₁→Finset (Fin s₀)) (S₂:Fin N₂→Finset (Fin s₀)) (w:List (Fin m→Bool)),
  2 ≤ m→2 ≤ N₁→2 ≤ N₂→1 ≤ d→4 ≤ s₀→(∀ i,#(S₁ i)=d)→(∀ j,#(S₂ j)=d)→
  let M {N} (S:Fin N→Finset (Fin s₀)):Matrix (Fin N⊕Fin (s₀-1)) _ ℤ:=.of fun
  | .inl i,.inl j=>if i=j then d+(if i.1=0 then 0 else 1)+(if i.1+1=N then 0 else 1) else if i.1+1=j.1∨j.1+1=i.1 then -1 else 0
  | .inl i,.inr a|.inr a,.inl i=>if ⟨a.1+1,by omega⟩∈S i then -1 else 0
  | .inr a,.inr b=>if a=b then #(univ.filter (⟨a.1+1,by omega⟩∈S ·)) else 0
  let D {N} a b (S:Fin N→Finset (Fin s₀)):=let f:=Sum.map (⟨·.1+a,by omega⟩:Fin (N-a-b)→_) id;((M S).submatrix f f).det
  let v₁:=(w.map hm).prod.mulVec ![D 0 0 S₁,D 0 1 S₁];let k:=N₁+(m+1)*w.length+N₂+2*s₀-1
  ∃ (G:SimpleGraph (Fin k)) (h t:Fin k),h≠t∧
  (numSpanningTrees G:ℤ)=v₁ 0*(D 0 0 S₂+D 1 0 S₂)+v₁ 1*D 0 0 S₂∧
  ({T:Set (Sym2 (Fin k))|T⊆G.edgeSet∧s(h,t)∉T∧(SimpleGraph.fromEdgeSet (insert s(h,t) T)).IsTree}.ncard:ℤ)=v₁ 0*(D 0 1 S₂+D 1 1 S₂)+v₁ 1*D 0 1 S₂

theorem main : H1 → H2 → H3 → OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13.H1 := by
  intro h1 h2 h3
  refine ⟨fun m b => h2 m b (by
    have h := h1 m b (m + 3 : ℤ)
    have habs : |(m + 3 : ℤ)| = (m + 3 : ℤ) := abs_of_nonneg (by positivity)
    simpa only [habs] using h), h3⟩

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H1_R1
