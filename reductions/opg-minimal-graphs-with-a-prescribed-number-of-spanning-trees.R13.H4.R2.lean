import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13.H4.R2
-- Splits R13.H4 into three clean, independent, self-contained hypotheses:
--   H1 (100% elementary — proved in R13.H4.R2.H1.lean):
--      Exact left-multiplication recursion hm(snoc b true) = B * hm(b) (B = [[2,1],[1,1]]),
--      m-independent conjugated core {r₂, r₃, r₄, r₅} ⊆ SL₂(ℤ) inside ⟨S_m⟩ for all m ≥ 4,
--      and exact Dickson invariants (Borel gcd = 1, dihedral gcd = 36 = 2²·3²).
--   H2 (100% elementary — proved in R13.H4.R2.H2.lean):
--      L²-variance to box-miss-fraction bridge (Chebyshev on B \ hit).
--   H3 (remaining analytic core):
--      Existence of a probability measure μ supported on hit ⊆ B_shear with normalized
--      L² variance ≤ 1 / (|B| · 2^(500 U)) (requires Bourgain–Varjú on SL₂(ℤ/qℤ),
--      S₂ q > X^η minor-arc / kernel bound, and M_arch flattening).

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

/-- Exact algebraic structure of `hm` for all `m ≥ 4`: left-multiplication recursion
`hm(snoc b true) = B * hm(b)` (`B = [[2,1],[1,1]]`), an `m`-independent conjugated 4-tuple
`{r₂, r₃, r₄, r₅} ⊆ SL₂(ℤ)` inside `⟨S_m⟩`, and exact Borel/dihedral Dickson invariants
(`gcd = 1` and `gcd = 36`). -/
def H1 : Prop :=
let hm {m} (b:Fin m→Bool):Matrix (Fin 2) _ ℤ:=
  let adj (i j:Fin (m+3)):Bool:=if hij:i=j then false else let a:=min i.1 j.1;let c:=max i.1 j.1
    if hc:c=m+2 then true else if hc1:c=1 then false else let w:=if c=2 then 0 else c-1
    if b ⟨c-2,by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w) else decide (a≠w)
  let L:Matrix (Fin (m+3)) _ ℤ:=.of fun i j=>if i=j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
  let dl {k} (f:Fin k→Fin (m+3)):=(L.submatrix f f).det
  let s (i:Fin m):Finset (Fin (m+3)):=if i.1=0 then {⟨0,by omega⟩,⟨1,by omega⟩} else {⟨i.1+1,by omega⟩}
  ![![dl fun i:Fin (m+1)=>⟨i.1+2,by omega⟩,dl fun i:Fin (m+2)=>⟨i.1+1,by omega⟩],
    ![(Matrix.of fun i j:Fin m=>∑ r∈s i,∑ t∈s j,L r t).det,dl fun i:Fin (m+1)=>⟨i.1,by omega⟩]]
let B:Matrix (Fin 2) _ ℤ:=![![2,1],![1,1]]
let Bi:Matrix (Fin 2) _ ℤ:=![![1,-1],![-1,2]]
let r₂:Matrix (Fin 2) _ ℤ:=![![-3277,5305],![-2015,3262]]
let r₃:Matrix (Fin 2) _ ℤ:=![![-6010,9729],![-3489,5648]]
let r₄:Matrix (Fin 2) _ ℤ:=![![-17067,27623],![-9890,16007]]
let r₅:Matrix (Fin 2) _ ℤ:=![![-11267,18239],![-3628,5873]]
let inv (A:Matrix (Fin 2) _ ℤ):Matrix (Fin 2) _ ℤ:=![![A 1 1,-A 0 1],![-A 1 0,A 0 0]]
let cm (A C:Matrix (Fin 2) _ ℤ):=((A*C*inv A*inv C).trace-2).natAbs
(∀ m,2 ≤ m→∀ b:Fin m→Bool,hm (Fin.snoc b true)=B*hm b)∧
(∀ m,4 ≤ m→∃ b₁ b₂ b₃ b₄ b₅:Fin m→Bool,hm b₁=B^(m+1)∧
  hm b₂*inv (hm b₁)=B^(m-4)*r₂*Bi^(m-4)∧hm b₃*inv (hm b₁)=B^(m-4)*r₃*Bi^(m-4)∧
  hm b₄*inv (hm b₁)=B^(m-4)*r₄*Bi^(m-4)∧hm b₅*inv (hm b₁)=B^(m-4)*r₅*Bi^(m-4))∧
r₂.det=1∧r₃.det=1∧r₄.det=1∧r₅.det=1∧
Nat.gcd (Nat.gcd (cm r₂ r₃) (cm r₂ r₄)) (cm r₃ r₅)=1∧
Nat.gcd (Nat.gcd (cm (r₂^2) (r₃^2)) (cm (r₂^2) (r₄^2))) (cm (r₃^2) (r₅^2))=36

/-- Elementary `L²`-variance to miss-fraction bridge: any nonnegative function supported on
`hit ⊆ B` whose `L²` distance from the uniform weight `1 / |B|` is at most `1 / (|B| · 2^(500 U))`
covers all but at most `|B| / 2^(500 U)` elements of `B`. -/
def H2 : Prop :=
∀ (B hit:Finset (ℕ×ℕ)) (U:ℕ) (μ:(ℕ×ℕ)→ℝ),
hit⊆B→(∀ q∈B,q∉hit→μ q=0)→
∑ q∈B,(μ q-1/(B.card:ℝ))^2≤1/((B.card:ℝ)*(2:ℝ)^(500*U))→
(B.card-hit.card)*2^(500*U)≤B.card

open Classical in
/-- Existence of a probability measure `μ` supported on the `E_w(S₁) ∘ S₂` sheared-band image
`hit ⊆ B` with `L²` distance from uniform at most `1 / (|B| · 2^(500 U))`. -/
def H3 : Prop :=
∀ δ:ℝ,0<δ→∃ (m d s₀ X₀:ℕ)(α c₀ c₁ η:ℝ),4 ≤ m∧0<d∧4 ≤ s₀∧0<α∧0≤c₀∧0<c₁∧0<η∧η<1/4∧
let hm (b:Fin m→Bool):Matrix (Fin 2) _ ℤ:=
let adj(i j:Fin (m+3)):Bool:=if hij:i=j then false else let a:=min i.1 j.1;let c:=max i.1 j.1
if hc:c=m+2 then true else if hc1:c=1 then false else let w:=if c=2 then 0 else c-1
if b ⟨c-2,by have:i.1≠j.1:=fun h=>hij (Fin.ext h);omega⟩ then decide (a=w) else decide (a≠w)
let L:Matrix (Fin (m+3)) _ ℤ:=.of fun i j=>if i=j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
let dl {k} (f:Fin k→Fin (m+3)):=(L.submatrix f f).det
let s (i:Fin m):Finset (Fin (m+3)):=if i.1=0 then {⟨0,by omega⟩,⟨1,by omega⟩} else {⟨i.1+1,by omega⟩}
![![dl fun i:Fin (m+1)=>⟨i.1+2,by omega⟩,dl fun i:Fin (m+2)=>⟨i.1+1,by omega⟩],
![(Matrix.of fun i j:Fin m=>∑ r∈s i,∑ t∈s j,L r t).det,dl fun i:Fin (m+1)=>⟨i.1,by omega⟩]]
let A n:=Fin n→Finset (Fin s₀)
let M {N} (S:A N):Matrix (Fin N⊕Fin (s₀-1)) _ ℤ:=.of fun
| .inl i,.inl j=>if i=j then d+(if i.1=0 then 0 else 1)+(if i.1+1=N then 0 else 1) else if i.1+1=j.1∨j.1+1=i.1 then -1 else 0
| .inl i,.inr a|.inr a,.inl i=>if ⟨a.1+1,by omega⟩∈S i then -1 else 0
| .inr a,.inr b=>if a=b then #(univ.filter (⟨a.1+1,by omega⟩∈S ·)) else 0
let D {N} a b (S:A N):=let f:=Sum.map (⟨·.1+a,by omega⟩:Fin (N-a-b)→_) id;((M S).submatrix f f).det
∀ X≥X₀,let lg:=Nat.log 2 X+1;let U:=(Nat.log 2 (Nat.log 2 X+2)+10)^2;let Q:=⌊(X:ℝ)^η⌋₊
let Y (a:ℕ):=⌊(α+c₀/lg)*a⌋₊;let H:=max 1 ⌊c₁*X/lg⌋₊
let B:=((Ico X (2*X)).biUnion fun a=>(Ico (Y a) (Y a+H)).image (a,·)).filter fun q=>∀ p≤Q,p.Prime→¬(p∣q.1∧p∣q.2)
let hit:=B.filter fun q=>∃ (N₁ N₂:ℕ)(_:2 ≤ N₁)(_:2 ≤ N₂)(S₁:A N₁)(S₂:A N₂)(w:List (Fin m→Bool)),
(∀ i,#(S₁ i)=d)∧(∀ j,#(S₂ j)=d)∧↑(N₁+(m+1)*w.length+N₂+2*s₀-1)≤δ*Real.log X∧Int.gcd (D 0 0 S₁) (D 0 1 S₁)=1∧
let v₁:=(w.map hm).prod.mulVec ![D 0 0 S₁,D 0 1 S₁];v₁ 0*(D 0 0 S₂+D 1 0 S₂)+v₁ 1*D 0 0 S₂=q.1∧v₁ 0*(D 0 1 S₂+D 1 1 S₂)+v₁ 1*D 0 1 S₂=q.2
∃ μ:ℕ×ℕ→ℝ,(∀ q∈B,q∉hit→μ q=0)∧∑ q∈B,(μ q-1/(B.card:ℝ))^2≤1/(B.card*(2:ℝ)^(500*U))

open Classical in
theorem main : H1 → H2 → H3 →
  OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13.H4 := by
  intro _ hcheb hmeas δ hδ
  obtain ⟨m, d, s₀, X₀, α, c₀, c₁, η, hm, hd, hs₀, hα, hc₀, hc₁, hη, hη4, hX₀⟩ := hmeas δ hδ
  refine ⟨m, d, s₀, X₀, α, c₀, c₁, η, hm, hd, hs₀, hα, hc₀, hc₁, hη, hη4, fun X hX => ?_⟩
  obtain ⟨μ, hsupp, hl2⟩ := hX₀ X hX
  exact hcheb _ _ _ μ (Finset.filter_subset _ _) hsupp hl2

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13_H4_R2
