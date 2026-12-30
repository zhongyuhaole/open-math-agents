import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R13
-- Same sheared-band H_k(b)-amplified E_w(S₁) ∘ S₂ construction as R12 (4 ≤ m, Q = ⌊X^η⌋₊,
-- H = max 1 ⌊c₁ X / lg⌋₊, strict gcd(D₀₀ S₁, D₀₁ S₁) = 1), tightening only the miss
-- fraction from 1/lg³ to 1/2^(500 U) (U = (log₂(log₂ X + 2) + 10)²) so H3 avoids
-- incomplete Kloosterman sums on Range C and is 100% elementary via R10.H3's Bonferroni/CRT.
-- H4 still follows with huge margin from H_k(b)'s power-saving equidistribution X^{-γ}.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Finset

/-- Graph-theoretic realization of an `H_{m+1}(b)`-chain acting on `S₁` and R8-glued with `S₂`,
together with exact unimodularity `det(M_k(b)) = 1` for every `m` and `b`. -/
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
(∀ m (b:Fin m→Bool),(hm b).det=1)∧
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

/-- Simple 1-shared-hub + bridge-edge composition of two 2-terminal graphs on `k₁ + k₂ - 1`
vertices with `τ(G) = τ₁ τ₂ + τ₁ f₂ + f₁ τ₂`. -/
def H2 : Prop :=
∀ (k₁ k₂:ℕ) (G₁:SimpleGraph (Fin k₁)) (h₁ t₁:Fin k₁) (G₂:SimpleGraph (Fin k₂)) (h₂ t₂:Fin k₂),
1 ≤ k₁→1 ≤ k₂→h₁≠t₁→h₂≠t₂→
∃ G:SimpleGraph (Fin (k₁+k₂-1)),
numSpanningTrees G=numSpanningTrees G₁*numSpanningTrees G₂+
numSpanningTrees G₁*{T:Set (Sym2 (Fin k₂))|T⊆G₂.edgeSet∧s(h₂,t₂)∉T∧(SimpleGraph.fromEdgeSet (insert s(h₂,t₂) T)).IsTree}.ncard+
{T:Set (Sym2 (Fin k₁))|T⊆G₁.edgeSet∧s(h₁,t₁)∉T∧(SimpleGraph.fromEdgeSet (insert s(h₁,t₁) T)).IsTree}.ncard*numSpanningTrees G₂

open Classical in
/-- Sheared-band 2D-to-1D bilinear covering with `H = max 1 ⌊c₁ X / lg⌋₊`, `Q = ⌊X^η⌋₊`, and
miss fraction `≤ 1 / 2^(500 U)` (`U = (log₂(log₂ X + 2) + 10)²`). -/
def H3 : Prop :=
∀ (α c₀ c₁ η:ℝ) (X₀:ℕ) (hit:ℕ→Finset (ℕ×ℕ)),0<α→0≤c₀→0<c₁→0<η→η<1/4→
(∀ X≥X₀,let lg:=Nat.log 2 X+1;let U:=(Nat.log 2 (Nat.log 2 X+2)+10)^2;let Q:=⌊(X:ℝ)^η⌋₊
  let Y (a:ℕ):=⌊(α+c₀/(lg:ℝ))*(a:ℝ)⌋₊;let H:=max 1 ⌊c₁*(X:ℝ)/(lg:ℝ)⌋₊
  let B:=((Ico X (2*X)).biUnion fun a=>(Ico (Y a) (Y a+H)).image (a,·)).filter fun q=>
    ∀ p≤Q,p.Prime→¬(p∣q.1∧p∣q.2)
  hit X⊆B∧(B.card-(hit X).card)*2^(500*U)≤B.card)→
∃ N₀:ℕ,∀ n≥N₀,∃ X₁ X₂:ℕ,X₀≤X₁∧X₀≤X₂∧1≤X₁∧1≤X₂∧X₁*X₂≤n∧
  ∃ p₁∈hit X₁,∃ p₂∈hit X₂,n=p₁.1*p₂.1+p₁.1*p₂.2+p₁.2*p₂.1

open Classical in
/-- Sheared-band `H_k(b)`-amplified `E_w(S₁) ∘ S₂` box density with `m ≥ 4`, `Q = ⌊X^η⌋₊`,
`H = max 1 ⌊c₁ X / lg⌋₊`, miss fraction `≤ 1/2^(500 U)`, and strict `gcd(D₀₀ S₁, D₀₁ S₁) = 1`. -/
def H4 : Prop :=
∀ δ:ℝ,0<δ→∃ (m d s₀ X₀:ℕ) (α c₀ c₁ η:ℝ),4 ≤ m∧0<d∧4 ≤ s₀∧0<α∧0≤c₀∧0<c₁∧0<η∧η<1/4∧
let hm (b:Fin m→Bool):Matrix (Fin 2) _ ℤ:=
  let adj (i j:Fin (m+3)):Bool:=if hij:i=j then false else let a:=min i.1 j.1;let c:=max i.1 j.1
    if hc:c=m+2 then true else if hc1:c=1 then false else let w:=if c=2 then 0 else c-1
    if b ⟨c-2,by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w) else decide (a≠w)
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
let Y (a:ℕ):=⌊(α+c₀/(lg:ℝ))*(a:ℝ)⌋₊;let H:=max 1 ⌊c₁*(X:ℝ)/(lg:ℝ)⌋₊
let B:=((Ico X (2*X)).biUnion fun a=>(Ico (Y a) (Y a+H)).image (a,·)).filter fun q=>
  ∀ p≤Q,p.Prime→¬(p∣q.1∧p∣q.2)
let hit:=B.filter fun q=>∃ (N₁ N₂:ℕ) (_:2 ≤ N₁) (_:2 ≤ N₂) (S₁:A N₁) (S₂:A N₂) (w:List (Fin m→Bool)),
  (∀ i,#(S₁ i)=d)∧(∀ j,#(S₂ j)=d)∧↑(N₁+(m+1)*w.length+N₂+2*s₀-1)≤δ*Real.log X∧Int.gcd (D 0 0 S₁) (D 0 1 S₁)=1∧
  let v₁:=(w.map hm).prod.mulVec ![D 0 0 S₁,D 0 1 S₁]
  v₁ 0*(D 0 0 S₂+D 1 0 S₂)+v₁ 1*D 0 0 S₂=q.1∧v₁ 0*(D 0 1 S₂+D 1 1 S₂)+v₁ 1*D 0 1 S₂=q.2
(B.card-hit.card)*2^(500*U)≤B.card

open Filter Asymptotics Classical in
theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro ⟨_, hreal⟩ hcomp hcov hbox
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, d, s₀, X₀, α₀, c₀, c₁, η, hm, hd, hs₀, hα₀, hc₀, hc₁, hη, hη4, hX₀⟩ := hbox ε hε
  let hmMat (b : Fin m → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
    let adj (i j : Fin (m + 3)) : Bool :=
      if hij : i = j then false else let a := min i.1 j.1; let c := max i.1 j.1
      if hc:c=m+2 then true else if hc1:c=1 then false else let w:=if c=2 then 0 else c-1
      if b ⟨c-2,by have : i.1≠j.1 := fun h => hij (Fin.ext h); omega⟩ then decide (a=w) else decide (a≠w)
    let L : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ := .of fun i j =>
      if i = j then #(univ.filter (adj i ·)) else if adj i j then -1 else 0
    let dl {k} (f : Fin k → Fin (m + 3)) := (L.submatrix f f).det
    let s (i : Fin m) : Finset (Fin (m + 3)) :=
      if i.1 = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.1 + 1, by omega⟩}
    ![![dl fun i : Fin (m + 1) => ⟨i.1 + 2, by omega⟩, dl fun i : Fin (m + 2) => ⟨i.1 + 1, by omega⟩],
      ![(Matrix.of fun i j : Fin m => ∑ r ∈ s i, ∑ t ∈ s j, L r t).det, dl fun i : Fin (m + 1) => ⟨i.1, by omega⟩]]
  let M {N} (S : Fin N → Finset (Fin s₀)) : Matrix (Fin N ⊕ Fin (s₀ - 1)) (Fin N ⊕ Fin (s₀ - 1)) ℤ := .of fun
    | .inl i, .inl j => if i = j then (d : ℤ) + (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = N then 0 else 1)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
    | .inl i, .inr a | .inr a, .inl i => if ⟨a.1 + 1, by omega⟩ ∈ S i then -1 else 0
    | .inr a, .inr b => if a = b then ((univ.filter (⟨a.1 + 1, by omega⟩ ∈ S ·)).card : ℤ) else 0
  let D {N} a b (S : Fin N → Finset (Fin s₀)) :=
    let f : Fin (N - a - b) ⊕ Fin (s₀ - 1) → Fin N ⊕ Fin (s₀ - 1) := Sum.map (fun i => ⟨i.1 + a, by omega⟩) id
    ((M S).submatrix f f).det
  let hit : ℕ → Finset (ℕ × ℕ) := fun X =>
    let lg := Nat.log 2 X + 1
    let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
    let Q := ⌊(X : ℝ) ^ η⌋₊
    let Y (a : ℕ) := ⌊(α₀ + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
    let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
    let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
      ∀ p ≤ Q, p.Prime → ¬ (p ∣ q.1 ∧ p ∣ q.2)
    B.filter fun q => ∃ (N₁ N₂ : ℕ) (_ : 2 ≤ N₁) (_ : 2 ≤ N₂)
      (S₁ : Fin N₁ → Finset (Fin s₀)) (S₂ : Fin N₂ → Finset (Fin s₀)) (w : List (Fin m → Bool)),
      (∀ i, (S₁ i).card = d) ∧ (∀ j, (S₂ j).card = d) ∧
      ((N₁ + (m + 1) * w.length + N₂ + 2 * s₀ - 1 : ℕ) : ℝ) ≤ ε * Real.log X ∧
      Int.gcd (D 0 0 S₁) (D 0 1 S₁) = 1 ∧
      let v₁ := (w.map hmMat).prod.mulVec ![D 0 0 S₁, D 0 1 S₁]
      v₁ 0 * (D 0 0 S₂ + D 1 0 S₂) + v₁ 1 * D 0 0 S₂ = q.1 ∧
      v₁ 0 * (D 0 1 S₂ + D 1 1 S₂) + v₁ 1 * D 0 1 S₂ = q.2
  have hhit_prop : ∀ X ≥ X₀,
      let lg := Nat.log 2 X + 1
      let U := (Nat.log 2 (Nat.log 2 X + 2) + 10) ^ 2
      let Q := ⌊(X : ℝ) ^ η⌋₊
      let Y (a : ℕ) := ⌊(α₀ + c₀ / (lg : ℝ)) * (a : ℝ)⌋₊
      let H := max 1 ⌊c₁ * (X : ℝ) / (lg : ℝ)⌋₊
      let B := ((Ico X (2 * X)).biUnion fun a => (Ico (Y a) (Y a + H)).image (a, ·)).filter fun q =>
        ∀ p ≤ Q, p.Prime → ¬ (p ∣ q.1 ∧ p ∣ q.2)
      hit X ⊆ B ∧ (B.card - (hit X).card) * 2 ^ (500 * U) ≤ B.card := fun X hX =>
    ⟨Finset.filter_subset _ _, hX₀ X hX⟩
  obtain ⟨N₀, hN₀⟩ := hcov α₀ c₀ c₁ η X₀ hit hα₀ hc₀ hc₁ hη hη4 hhit_prop
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨X₁, X₂, _, _, hX₁_pos, hX₂_pos, hprod_le, p₁, hp₁, p₂, hp₂, heq_n⟩ := hN₀ n hn0
  obtain ⟨_, N₁a, N₂a, hN₁a, hN₂a, S₁a, S₂a, wa, hc₁a, hc₂a, hloga, _, hτa, hFa⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨_, N₁b, N₂b, hN₁b, hN₂b, S₁b, S₂b, wb, hc₁b, hc₂b, hlogb, _, hτb, hFb⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨G₁, h₁, t₁, hne₁, hτG₁, hFG₁⟩ := hreal m N₁a N₂a d s₀ S₁a S₂a wa (by omega) hN₁a hN₂a hd hs₀ hc₁a hc₂a
  obtain ⟨G₂, h₂, t₂, hne₂, hτG₂, hFG₂⟩ := hreal m N₁b N₂b d s₀ S₁b S₂b wb (by omega) hN₁b hN₂b hd hs₀ hc₁b hc₂b
  have hG₁_τ : numSpanningTrees G₁ = p₁.1 := by exact_mod_cast (hτG₁.trans hτa)
  have hG₁_F : {T : Set (Sym2 (Fin (N₁a + (m + 1) * wa.length + N₂a + 2 * s₀ - 1))) |
      T ⊆ G₁.edgeSet ∧ s(h₁, t₁) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T)).IsTree}.ncard = p₁.2 := by
    exact_mod_cast (hFG₁.trans hFa)
  have hG₂_τ : numSpanningTrees G₂ = p₂.1 := by exact_mod_cast (hτG₂.trans hτb)
  have hG₂_F : {T : Set (Sym2 (Fin (N₁b + (m + 1) * wb.length + N₂b + 2 * s₀ - 1))) |
      T ⊆ G₂.edgeSet ∧ s(h₂, t₂) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T)).IsTree}.ncard = p₂.2 := by
    exact_mod_cast (hFG₂.trans hFb)
  let k₁ := N₁a + (m + 1) * wa.length + N₂a + 2 * s₀ - 1
  let k₂ := N₁b + (m + 1) * wb.length + N₂b + 2 * s₀ - 1
  obtain ⟨G, hG⟩ := hcomp k₁ k₂ G₁ h₁ t₁ G₂ h₂ t₂ (by omega) (by omega) hne₁ hne₂
  rw [hG₁_τ, hG₁_F, hG₂_τ, hG₂_F, ← heq_n] at hG
  have hα_le : α n ≤ k₁ + k₂ - 1 := Nat.sInf_le ⟨G, hG⟩
  have hlog_sum : Real.log (X₁ : ℝ) + Real.log (X₂ : ℝ) ≤ Real.log (n : ℝ) := by
    have hx1 : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast hX₁_pos
    have hx2 : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast hX₂_pos
    rw [← Real.log_mul hx1.ne' hx2.ne']
    exact Real.log_le_log (mul_pos hx1 hx2) (by exact_mod_cast hprod_le)
  have hk_le : ((k₁ + k₂ - 1 : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have hnat : k₁ + k₂ - 1 ≤ k₁ + k₂ := Nat.sub_le _ _
    have h1 : ((k₁ + k₂ - 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hnat
    have h2 : ε * (Real.log (X₁ : ℝ) + Real.log (X₂ : ℝ)) ≤ ε * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_sum hε.le
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  exact le_trans (by exact_mod_cast hα_le) hk_le

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R13
