import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14

-- Proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H2
-- Simple 1-shared-hub + bridge-edge composition of two 2-terminal graphs:
-- identifying h₁ = h₂ and adding bridge edge s(t₁, t₂) yields a simple graph on k₁ + k₂ - 1
-- vertices with τ(G) = τ₁ * τ₂ + τ₁ * f₂ + f₁ * τ₂.

namespace OMA.R9H2Proof

open SimpleGraph Finset Set OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section Composition

private def emb1 (k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) : Fin k₁ ↪ Fin (k₁ + k₂ - 1) :=
  ⟨fun v => ⟨v.1, by omega⟩, fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def emb2 (k₁ k₂ : ℕ) (h₂ : Fin k₂) (h₁ : Fin k₁) : Fin k₂ ↪ Fin (k₁ + k₂ - 1) :=
  ⟨fun v =>
    if hv : v = h₂ then ⟨h₁.1, by omega⟩
    else ⟨k₁ + (if v.1 < h₂.1 then v.1 else v.1 - 1), by
      have := v.2; have := h₂.2; have : v.1 ≠ h₂.1 := fun h => hv (Fin.ext h); split_ifs <;> omega⟩,
  fun u v huv => by
    by_cases hu : u = h₂ <;> by_cases hv : v = h₂
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceDIte, Fin.ext_iff] at huv
      have := h₁.2; omega
    · simp only [hu, hv, ↓reduceDIte, Fin.ext_iff] at huv
      have := h₁.2; omega
    · simp only [hu, hv, ↓reduceDIte, Fin.ext_iff] at huv
      have hune : u.1 ≠ h₂.1 := fun h => hu (Fin.ext h)
      have hvne : v.1 ≠ h₂.1 := fun h => hv (Fin.ext h)
      apply Fin.ext
      split_ifs at huv <;> omega⟩

private lemma emb2_h2 {k₁ k₂ : ℕ} (h₂ : Fin k₂) (h₁ : Fin k₁) (hk₂ : 1 ≤ k₂) :
    emb2 k₁ k₂ h₂ h₁ h₂ = emb1 k₁ k₂ hk₂ h₁ := by
  apply Fin.ext
  change (if hv : h₂ = h₂ then (⟨h₁.1, by omega⟩ : Fin (k₁ + k₂ - 1)) else _).1 = h₁.1
  simp

private lemma emb1_lt {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (u : Fin k₁) :
    (emb1 k₁ k₂ hk₂ u).1 < k₁ := u.2

private lemma emb2_val_ne {k₁ k₂ : ℕ} (h₂ : Fin k₂) (h₁ : Fin k₁) {v : Fin k₂} (hv : v ≠ h₂) :
    (emb2 k₁ k₂ h₂ h₁ v).1 = k₁ + (if v.1 < h₂.1 then v.1 else v.1 - 1) := by
  change (if hv' : v = h₂ then _ else (⟨k₁ + (if v.1 < h₂.1 then v.1 else v.1 - 1), _⟩ : Fin (k₁ + k₂ - 1))).1 = _
  simp [hv]

private lemma emb2_ge_of_ne {k₁ k₂ : ℕ} (h₂ : Fin k₂) (h₁ : Fin k₁) {v : Fin k₂} (hv : v ≠ h₂) :
    k₁ ≤ (emb2 k₁ k₂ h₂ h₁ v).1 := by
  rw [emb2_val_ne h₂ h₁ hv]
  omega

private lemma emb1_eq_emb2_iff {k₁ k₂ : ℕ} (h₁ : Fin k₁) (h₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (u : Fin k₁) (v : Fin k₂) :
    emb1 k₁ k₂ hk₂ u = emb2 k₁ k₂ h₂ h₁ v ↔ u = h₁ ∧ v = h₂ := by
  constructor
  · intro h
    by_cases hv : v = h₂
    · subst hv
      rw [emb2_h2 v h₁ hk₂] at h
      exact ⟨(emb1 k₁ k₂ hk₂).injective h, rfl⟩
    · have h1 := emb1_lt hk₂ u
      have h2 := emb2_ge_of_ne h₂ h₁ hv
      have hv' : (emb1 k₁ k₂ hk₂ u).1 = (emb2 k₁ k₂ h₂ h₁ v).1 := congrArg Fin.val h
      omega
  · rintro ⟨rfl, rfl⟩
    exact (emb2_h2 _ _ hk₂).symm

private lemma map_emb_isDiag_iff {α β : Type*} (e : α ↪ β) (x : Sym2 α) :
    (Sym2.map e x).IsDiag ↔ x.IsDiag := by
  induction x using Sym2.ind with
  | _ a b => simp [Sym2.map_mk, e.injective.eq_iff]

private lemma map_emb_injective {α β : Type*} (e : α ↪ β) :
    Function.Injective (Sym2.map e) :=
  Sym2.map.injective e.injective

/-- From any walk in a graph formed by `T₁ ∪ T₂` (no bridge edge) connecting two vertices in
`range e₁`, we can extract a walk in `fromEdgeSet T₁`. -/
private lemma walk_restrict_left {k₁ k₂ : ℕ} (h₁ : Fin k₁) (h₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (T₁ : Set (Sym2 (Fin k₁))) (T₂ : Set (Sym2 (Fin k₂)))
    (hnd₂ : ∀ e ∈ T₂, ¬ e.IsDiag)
    (u v : Fin k₁)
    (p : (SimpleGraph.fromEdgeSet (Sym2.map (emb1 k₁ k₂ hk₂) '' T₁ ∪
          Sym2.map (emb2 k₁ k₂ h₂ h₁) '' T₂)).Reachable (emb1 k₁ k₂ hk₂ u) (emb1 k₁ k₂ hk₂ v)) :
    (SimpleGraph.fromEdgeSet T₁).Reachable u v := by
  let e₁ := emb1 k₁ k₂ hk₂
  let e₂ := emb2 k₁ k₂ h₂ h₁
  let H := SimpleGraph.fromEdgeSet (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂)
  let H₁ := SimpleGraph.fromEdgeSet T₁
  let φ : Fin (k₁ + k₂ - 1) → Fin k₁ := fun x =>
    if hx : x.1 < k₁ then ⟨x.1, hx⟩ else h₁
  have hφ_e1 : ∀ w : Fin k₁, φ (e₁ w) = w := fun w => by
    apply Fin.ext; dsimp only [φ]; rw [dif_pos (emb1_lt hk₂ w)]; rfl
  have hφ_e2 : ∀ w : Fin k₂, φ (e₂ w) = h₁ := fun w => by
    by_cases hw : w = h₂
    · subst hw; rw [emb2_h2 w h₁ hk₂, hφ_e1]
    · have hge := emb2_ge_of_ne h₂ h₁ hw
      dsimp only [φ]; rw [dif_neg (not_lt.mpr hge)]
  have hstep : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Adj a b → H₁.Reachable (φ a) (φ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with h1 | h2
    · obtain ⟨x, hxT, hxeq⟩ := h1
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ_e1, hφ_e1]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨hxT, fun hcd => hab.2 (by rw [hcd])⟩)
        · rw [hφ_e1, hφ_e1]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨by rwa [Sym2.eq_swap], fun hcd => hab.2 (by rw [hcd])⟩)
    · obtain ⟨x, _, hxeq⟩ := h2
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hφ_e2]
  obtain ⟨w⟩ := p
  have hw : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Walk a b → H₁.Reachable (φ a) (φ b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hres := hw w
  rwa [hφ_e1, hφ_e1] at hres

/-- Symmetric restriction to the right side when the bridge edge is absent. -/
private lemma walk_restrict_right {k₁ k₂ : ℕ} (h₁ : Fin k₁) (h₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (T₁ : Set (Sym2 (Fin k₁))) (T₂ : Set (Sym2 (Fin k₂)))
    (u v : Fin k₂)
    (p : (SimpleGraph.fromEdgeSet (Sym2.map (emb1 k₁ k₂ hk₂) '' T₁ ∪
          Sym2.map (emb2 k₁ k₂ h₂ h₁) '' T₂)).Reachable (emb2 k₁ k₂ h₂ h₁ u) (emb2 k₁ k₂ h₂ h₁ v)) :
    (SimpleGraph.fromEdgeSet T₂).Reachable u v := by
  let e₁ := emb1 k₁ k₂ hk₂
  let e₂ := emb2 k₁ k₂ h₂ h₁
  let H := SimpleGraph.fromEdgeSet (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂)
  let H₂ := SimpleGraph.fromEdgeSet T₂
  let ψ : Fin (k₁ + k₂ - 1) → Fin k₂ := fun x =>
    if hx : x.1 < k₁ then h₂
    else
      let r := x.1 - k₁
      if hr : r < h₂.1 then ⟨r, by omega⟩ else ⟨r + 1, by have := x.2; omega⟩
  have hψ_e1 : ∀ w : Fin k₁, ψ (e₁ w) = h₂ := fun w => by
    dsimp only [ψ]; rw [dif_pos (emb1_lt hk₂ w)]
  have hψ_e2 : ∀ w : Fin k₂, ψ (e₂ w) = w := fun w => by
    by_cases hw : w = h₂
    · subst hw; rw [emb2_h2 w h₁ hk₂, hψ_e1]
    · have hge := emb2_ge_of_ne h₂ h₁ hw
      have hval := emb2_val_ne h₂ h₁ hw
      have hwne : w.1 ≠ h₂.1 := fun h => hw (Fin.ext h)
      apply Fin.ext
      dsimp only [ψ]
      rw [dif_neg (not_lt.mpr hge)]
      have hval' : (e₂ w).1 = k₁ + (if w.1 < h₂.1 then w.1 else w.1 - 1) := hval
      by_cases hlt : w.1 < h₂.1
      · rw [if_pos hlt] at hval'
        have hr : (e₂ w).1 - k₁ < h₂.1 := by omega
        rw [dif_pos hr]; dsimp only; omega
      · rw [if_neg hlt] at hval'
        have hr : ¬ ((e₂ w).1 - k₁ < h₂.1) := by omega
        rw [dif_neg hr]; dsimp only; omega
  have hstep : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Adj a b → H₂.Reachable (ψ a) (ψ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with h1 | h2
    · obtain ⟨x, _, hxeq⟩ := h1
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hψ_e1]
    · obtain ⟨x, hxT, hxeq⟩ := h2
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hψ_e2, hψ_e2]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨hxT, fun hcd => hab.2 (by rw [hcd])⟩)
        · rw [hψ_e2, hψ_e2]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨by rwa [Sym2.eq_swap], fun hcd => hab.2 (by rw [hcd])⟩)
  obtain ⟨w⟩ := p
  have hw : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Walk a b → H₂.Reachable (ψ a) (ψ b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hres := hw w
  rwa [hψ_e2, hψ_e2] at hres

/-- When the bridge edge `s(e₁ t₁, e₂ t₂)` IS present, a walk in `H` projects to a walk in
`fromEdgeSet (insert s(h₁, t₁) T₁)` (mapping all of `range e₂ \ {h'}` to `t₁` — wait: edges
incident to `h₂` in `T₂` project to `s(h₁, t₁)`!). -/
private lemma walk_project_left_bridge {k₁ k₂ : ℕ} (h₁ t₁ : Fin k₁) (h₂ t₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (T₁ : Set (Sym2 (Fin k₁))) (T₂ : Set (Sym2 (Fin k₂)))
    (u v : Fin k₁)
    (p : (SimpleGraph.fromEdgeSet (insert s(emb1 k₁ k₂ hk₂ t₁, emb2 k₁ k₂ h₂ h₁ t₂)
          (Sym2.map (emb1 k₁ k₂ hk₂) '' T₁ ∪ Sym2.map (emb2 k₁ k₂ h₂ h₁) '' T₂))).Reachable
          (emb1 k₁ k₂ hk₂ u) (emb1 k₁ k₂ hk₂ v)) :
    (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).Reachable u v := by
  let e₁ := emb1 k₁ k₂ hk₂
  let e₂ := emb2 k₁ k₂ h₂ h₁
  let e₀ : Sym2 (Fin (k₁ + k₂ - 1)) := s(e₁ t₁, e₂ t₂)
  let H := SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))
  let H₁ := SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)
  let φ : Fin (k₁ + k₂ - 1) → Fin k₁ := fun x =>
    if hx : x.1 < k₁ then ⟨x.1, hx⟩ else t₁
  have hφ_e1 : ∀ w : Fin k₁, φ (e₁ w) = w := fun w => by
    apply Fin.ext; dsimp only [φ]; rw [dif_pos (emb1_lt hk₂ w)]; rfl
  have hφ_e2_h : φ (e₂ h₂) = h₁ := by rw [emb2_h2 h₂ h₁ hk₂, hφ_e1]
  have hφ_e2_ne : ∀ {w : Fin k₂}, w ≠ h₂ → φ (e₂ w) = t₁ := fun hw => by
    have hge := emb2_ge_of_ne h₂ h₁ hw
    dsimp only [φ]; rw [dif_neg (not_lt.mpr hge)]
  have hreach_ht : ∀ (hne : h₁ ≠ t₁), H₁.Reachable h₁ t₁ := fun hne =>
    SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inl rfl, hne⟩)
  have hstep : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Adj a b → H₁.Reachable (φ a) (φ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with he0 | (h1 | h2)
    · rw [Sym2.eq_iff] at he0
      rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hφ_e1]
        by_cases hne : t₂ = h₂
        · subst hne; rw [hφ_e2_h]
          by_cases h1ne : h₁ = t₁
          · subst h1ne; rfl
          · exact (hreach_ht h1ne).symm
        · rw [hφ_e2_ne hne]
      · rw [hφ_e1]
        by_cases hne : t₂ = h₂
        · subst hne; rw [hφ_e2_h]
          by_cases h1ne : h₁ = t₁
          · subst h1ne; rfl
          · exact hreach_ht h1ne
        · rw [hφ_e2_ne hne]
    · obtain ⟨x, hxT, hxeq⟩ := h1
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ_e1, hφ_e1]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inr hxT, fun hcd => hab.2 (by rw [hcd])⟩)
        · rw [hφ_e1, hφ_e1]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inr (by rwa [Sym2.eq_swap]), fun hcd => hab.2 (by rw [hcd])⟩)
    · obtain ⟨x, _, hxeq⟩ := h2
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hc : c = h₂ <;> by_cases hd : d = h₂
          · subst hc; subst hd; simp [hφ_e2_h]
          · subst hc; rw [hφ_e2_h, hφ_e2_ne hd]
            by_cases h1ne : h₁ = t₁
            · subst h1ne; rfl
            · exact hreach_ht h1ne
          · subst hd; rw [hφ_e2_ne hc, hφ_e2_h]
            by_cases h1ne : h₁ = t₁
            · subst h1ne; rfl
            · exact (hreach_ht h1ne).symm
          · rw [hφ_e2_ne hc, hφ_e2_ne hd]
        · by_cases hc : c = h₂ <;> by_cases hd : d = h₂
          · subst hc; subst hd; simp [hφ_e2_h]
          · subst hc; rw [hφ_e2_ne hd, hφ_e2_h]
            by_cases h1ne : h₁ = t₁
            · subst h1ne; rfl
            · exact (hreach_ht h1ne).symm
          · subst hd; rw [hφ_e2_h, hφ_e2_ne hc]
            by_cases h1ne : h₁ = t₁
            · subst h1ne; rfl
            · exact hreach_ht h1ne
          · rw [hφ_e2_ne hd, hφ_e2_ne hc]
  obtain ⟨w⟩ := p
  have hw : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Walk a b → H₁.Reachable (φ a) (φ b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hres := hw w
  rwa [hφ_e1, hφ_e1] at hres

/-- Symmetric bridge-edge projection onto the right side. -/
private lemma walk_project_right_bridge {k₁ k₂ : ℕ} (h₁ t₁ : Fin k₁) (h₂ t₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (T₁ : Set (Sym2 (Fin k₁))) (T₂ : Set (Sym2 (Fin k₂)))
    (u v : Fin k₂)
    (p : (SimpleGraph.fromEdgeSet (insert s(emb1 k₁ k₂ hk₂ t₁, emb2 k₁ k₂ h₂ h₁ t₂)
          (Sym2.map (emb1 k₁ k₂ hk₂) '' T₁ ∪ Sym2.map (emb2 k₁ k₂ h₂ h₁) '' T₂))).Reachable
          (emb2 k₁ k₂ h₂ h₁ u) (emb2 k₁ k₂ h₂ h₁ v)) :
    (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).Reachable u v := by
  let e₁ := emb1 k₁ k₂ hk₂
  let e₂ := emb2 k₁ k₂ h₂ h₁
  let e₀ : Sym2 (Fin (k₁ + k₂ - 1)) := s(e₁ t₁, e₂ t₂)
  let H := SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))
  let H₂ := SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)
  let ψ : Fin (k₁ + k₂ - 1) → Fin k₂ := fun x =>
    if hx : x.1 < k₁ then
      if x.1 = h₁.1 then h₂ else t₂
    else
      let r := x.1 - k₁
      if hr : r < h₂.1 then ⟨r, by omega⟩ else ⟨r + 1, by have := x.2; omega⟩
  have hψ_e1_h : ψ (e₁ h₁) = h₂ := by
    dsimp only [ψ]; rw [dif_pos (emb1_lt hk₂ h₁)]
    have hval : (e₁ h₁).1 = h₁.1 := rfl
    rw [hval, if_pos rfl]
  have hψ_e1_ne : ∀ {w : Fin k₁}, w ≠ h₁ → ψ (e₁ w) = t₂ := fun {w} hw => by
    have hne : w.1 ≠ h₁.1 := fun h => hw (Fin.ext h)
    dsimp only [ψ]; rw [dif_pos (emb1_lt hk₂ w)]
    have hval : (e₁ w).1 = w.1 := rfl
    rw [hval, if_neg hne]
  have hψ_e2 : ∀ w : Fin k₂, ψ (e₂ w) = w := fun w => by
    by_cases hw : w = h₂
    · subst hw; rw [emb2_h2 w h₁ hk₂, hψ_e1_h]
    · have hge := emb2_ge_of_ne h₂ h₁ hw
      have hval := emb2_val_ne h₂ h₁ hw
      have hwne : w.1 ≠ h₂.1 := fun h => hw (Fin.ext h)
      apply Fin.ext
      dsimp only [ψ]
      rw [dif_neg (not_lt.mpr hge)]
      have hval' : (e₂ w).1 = k₁ + (if w.1 < h₂.1 then w.1 else w.1 - 1) := hval
      by_cases hlt : w.1 < h₂.1
      · rw [if_pos hlt] at hval'
        have hr : (e₂ w).1 - k₁ < h₂.1 := by omega
        rw [dif_pos hr]; dsimp only; omega
      · rw [if_neg hlt] at hval'
        have hr : ¬ ((e₂ w).1 - k₁ < h₂.1) := by omega
        rw [dif_neg hr]; dsimp only; omega
  have hreach_ht : ∀ (hne : h₂ ≠ t₂), H₂.Reachable h₂ t₂ := fun hne =>
    SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inl rfl, hne⟩)
  have hstep : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Adj a b → H₂.Reachable (ψ a) (ψ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with he0 | (h1 | h2)
    · rw [Sym2.eq_iff] at he0
      rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hψ_e2]
        by_cases hne : t₁ = h₁
        · subst hne; rw [hψ_e1_h]
          by_cases h2ne : h₂ = t₂
          · subst h2ne; rfl
          · exact hreach_ht h2ne
        · rw [hψ_e1_ne hne]
      · rw [hψ_e2]
        by_cases hne : t₁ = h₁
        · subst hne; rw [hψ_e1_h]
          by_cases h2ne : h₂ = t₂
          · subst h2ne; rfl
          · exact (hreach_ht h2ne).symm
        · rw [hψ_e1_ne hne]
    · obtain ⟨x, _, hxeq⟩ := h1
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hc : c = h₁ <;> by_cases hd : d = h₁
          · subst hc; subst hd; simp [hψ_e1_h]
          · subst hc; rw [hψ_e1_h, hψ_e1_ne hd]
            by_cases h2ne : h₂ = t₂
            · subst h2ne; rfl
            · exact hreach_ht h2ne
          · subst hd; rw [hψ_e1_ne hc, hψ_e1_h]
            by_cases h2ne : h₂ = t₂
            · subst h2ne; rfl
            · exact (hreach_ht h2ne).symm
          · rw [hψ_e1_ne hc, hψ_e1_ne hd]
        · by_cases hc : c = h₁ <;> by_cases hd : d = h₁
          · subst hc; subst hd; simp [hψ_e1_h]
          · subst hc; rw [hψ_e1_ne hd, hψ_e1_h]
            by_cases h2ne : h₂ = t₂
            · subst h2ne; rfl
            · exact (hreach_ht h2ne).symm
          · subst hd; rw [hψ_e1_h, hψ_e1_ne hc]
            by_cases h2ne : h₂ = t₂
            · subst h2ne; rfl
            · exact hreach_ht h2ne
          · rw [hψ_e1_ne hd, hψ_e1_ne hc]
    · obtain ⟨x, hxT, hxeq⟩ := h2
      induction x using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
        rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hψ_e2, hψ_e2]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inr hxT, fun hcd => hab.2 (by rw [hcd])⟩)
        · rw [hψ_e2, hψ_e2]
          exact SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Or.inr (by rwa [Sym2.eq_swap]), fun hcd => hab.2 (by rw [hcd])⟩)
  obtain ⟨w⟩ := p
  have hw : ∀ {a b : Fin (k₁ + k₂ - 1)}, H.Walk a b → H₂.Reachable (ψ a) (ψ b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hres := hw w
  rwa [hψ_e2, hψ_e2] at hres

/-- If `T ∪ {s(h, t)}` is connected on `Fin k` (with `h ≠ t`), then every vertex reaches `h` or `t`
in `fromEdgeSet T`. -/
private lemma reach_endpoint_of_insert_connected {k : ℕ} (h t : Fin k) (T : Set (Sym2 (Fin k)))
    (hconn : (SimpleGraph.fromEdgeSet (insert s(h, t) T)).Connected) (v : Fin k) :
    (SimpleGraph.fromEdgeSet T).Reachable v h ∨ (SimpleGraph.fromEdgeSet T).Reachable v t := by
  obtain ⟨w⟩ := hconn.preconnected v h
  have hwalk : ∀ {a b : Fin k} (_ : (SimpleGraph.fromEdgeSet (insert s(h, t) T)).Walk a b),
      (b = h ∨ b = t) →
      (SimpleGraph.fromEdgeSet T).Reachable a h ∨ (SimpleGraph.fromEdgeSet T).Reachable a t := by
    intro a b p hb
    induction p with
    | nil =>
      rcases hb with rfl | rfl
      · exact Or.inl (SimpleGraph.Reachable.refl _)
      · exact Or.inr (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      rcases hab.1 with he | hT
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hadj : (SimpleGraph.fromEdgeSet T).Adj a b :=
          (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨hT, hab.2⟩
        rcases ih hb with hbh | hbt
        · exact Or.inl (hadj.reachable.trans hbh)
        · exact Or.inr (hadj.reachable.trans hbt)
  exact hwalk w (Or.inl rfl)

/-- A connected graph on `Fin k` (`k ≥ 1`) with `T` non-diagonal has `T.ncard ≥ k - 1`. -/
private lemma ncard_ge_of_connected {k : ℕ} (hk : 1 ≤ k) (T : Set (Sym2 (Fin k)))
    (hconn : (SimpleGraph.fromEdgeSet T).Connected) :
    k - 1 ≤ T.ncard := by
  obtain ⟨T₀, hle, htree⟩ := hconn.exists_isTree_le
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
  rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at hcard
  have hsub : T₀.edgeSet ⊆ T := fun e he => by
    have := SimpleGraph.edgeSet_mono hle he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  have hle_c : Nat.card T₀.edgeSet ≤ T.ncard := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Lifting a walk along an embedding `e` into a graph containing `Sym2.map e '' T`. -/
private lemma lift_walk {α β : Type*} (e : α ↪ β) (T : Set (Sym2 α)) (E : Set (Sym2 β))
    (hsub : Sym2.map e '' T ⊆ E) {u v : α}
    (hr : (SimpleGraph.fromEdgeSet T).Reachable u v) :
    (SimpleGraph.fromEdgeSet E).Reachable (e u) (e v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hadj _ ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    have hstep : (SimpleGraph.fromEdgeSet E).Adj (e a) (e b) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hsub ⟨s(a, b), hadj.1, by simp [Sym2.map_mk]⟩, fun h => hadj.2 (e.injective h)⟩
    exact hstep.reachable.trans ih

/-- Every `x : Fin (k₁ + k₂ - 1)` lies in `range emb1` or `range emb2`. -/
private lemma mem_range_emb1_or_emb2 {k₁ k₂ : ℕ} (h₁ : Fin k₁) (h₂ : Fin k₂) (hk₂ : 1 ≤ k₂)
    (x : Fin (k₁ + k₂ - 1)) :
    (∃ u : Fin k₁, emb1 k₁ k₂ hk₂ u = x) ∨ (∃ v : Fin k₂, emb2 k₁ k₂ h₂ h₁ v = x) := by
  by_cases hx : x.1 < k₁
  · exact Or.inl ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
  · right
    let r := x.1 - k₁
    by_cases hr : r < h₂.1
    · refine ⟨⟨r, by omega⟩, ?_⟩
      have hne : (⟨r, by omega⟩ : Fin k₂) ≠ h₂ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hval := emb2_val_ne h₂ h₁ hne
      rw [if_pos hr] at hval
      exact Fin.ext (hval.trans (by dsimp [r]; omega))
    · refine ⟨⟨r + 1, by have := x.2; omega⟩, ?_⟩
      have hne : (⟨r + 1, by have := x.2; omega⟩ : Fin k₂) ≠ h₂ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hnotlt : ¬ (r + 1 < h₂.1) := by omega
      have hval := emb2_val_ne h₂ h₁ hne
      rw [if_neg hnotlt] at hval
      exact Fin.ext (hval.trans (by dsimp [r]; omega))

/-- Exact characterization of spanning trees of `fromEdgeSet (E₁ ∪ E₂ ∪ {e₀})`. -/
private lemma compose_isTree_iff {k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin k₁)) (h₁ t₁ : Fin k₁)
    (G₂ : SimpleGraph (Fin k₂)) (h₂ t₂ : Fin k₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne₁ : h₁ ≠ t₁) (hne₂ : h₂ ≠ t₂)
    (T₁ : Set (Sym2 (Fin k₁))) (T₂ : Set (Sym2 (Fin k₂))) (b : Bool)
    (hT₁ : T₁ ⊆ G₁.edgeSet) (hT₂ : T₂ ⊆ G₂.edgeSet) :
    let e₁ := emb1 k₁ k₂ hk₂
    let e₂ := emb2 k₁ k₂ h₂ h₁
    let e₀ : Sym2 (Fin (k₁ + k₂ - 1)) := s(e₁ t₁, e₂ t₂)
    let T := (if b then insert e₀ else id) (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂)
    (SimpleGraph.fromEdgeSet T).IsTree ↔
      (b = false ∧ (SimpleGraph.fromEdgeSet T₁).IsTree ∧ (SimpleGraph.fromEdgeSet T₂).IsTree) ∨
      (b = true ∧ (SimpleGraph.fromEdgeSet T₁).IsTree ∧
        s(h₂, t₂) ∉ T₂ ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).IsTree) ∨
      (b = true ∧ s(h₁, t₁) ∉ T₁ ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).IsTree ∧
        (SimpleGraph.fromEdgeSet T₂).IsTree) := by
  intro e₁ e₂ e₀ T
  haveI : Nonempty (Fin k₁) := ⟨h₁⟩
  haveI : Nonempty (Fin k₂) := ⟨h₂⟩
  have hnd₁ : ∀ e ∈ T₁, ¬ e.IsDiag := fun e he => G₁.not_isDiag_of_mem_edgeSet (hT₁ he)
  have hnd₂ : ∀ e ∈ T₂, ¬ e.IsDiag := fun e he => G₂.not_isDiag_of_mem_edgeSet (hT₂ he)
  have hnd₀ : ¬ e₀.IsDiag := by
    simp only [e₀, Sym2.isDiag_iff_proj_eq]
    intro h
    have := (emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ t₂).mp h
    exact hne₁ this.1.symm
  have hdisj : Disjoint (Sym2.map e₁ '' T₁) (Sym2.map e₂ '' T₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    induction x using Sym2.ind with
    | _ a b =>
      induction y using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc := ((emb1_eq_emb2_iff h₁ h₂ hk₂ a c).mp h1.symm).2
          have hd := ((emb1_eq_emb2_iff h₁ h₂ hk₂ b d).mp h2.symm).2
          exact hnd₂ s(c, d) hy (by simp [hc, hd])
        · have hd := ((emb1_eq_emb2_iff h₁ h₂ hk₂ a d).mp h2.symm).2
          have hc := ((emb1_eq_emb2_iff h₁ h₂ hk₂ b c).mp h1.symm).2
          exact hnd₂ s(c, d) hy (by simp [hc, hd])
  have he₀_not_union : e₀ ∉ Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂ := by
    rintro (⟨x, _, hx⟩ | ⟨y, _, hy⟩)
    · induction x using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hx
        rcases hx with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ b t₂).mp hb).2.symm
        · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ a t₂).mp ha).2.symm
    · induction y using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hy
        rcases hy with ⟨hc, _⟩ | ⟨_, hd⟩
        · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ c).mp hc.symm).1.symm
        · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ d).mp hd.symm).1.symm
  have hT₁_es : (SimpleGraph.fromEdgeSet T₁).edgeSet = T₁ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag => hnd₁ e he hdiag).sdiff_eq_left
  have hT₂_es : (SimpleGraph.fromEdgeSet T₂).edgeSet = T₂ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag => hnd₂ e he hdiag).sdiff_eq_left
  have hT₁_ins_es : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).edgeSet = insert s(h₁, t₁) T₁ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag => by
      rcases he with rfl | h
      · exact hne₁ (Sym2.isDiag_iff_proj_eq.mp hdiag)
      · exact hnd₁ e h hdiag).sdiff_eq_left
  have hT₂_ins_es : (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).edgeSet = insert s(h₂, t₂) T₂ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag => by
      rcases he with rfl | h
      · exact hne₂ (Sym2.isDiag_iff_proj_eq.mp hdiag)
      · exact hnd₂ e h hdiag).sdiff_eq_left
  have hT_es : (SimpleGraph.fromEdgeSet T).edgeSet = T := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag => by
      cases b
      · simp only [T, Bool.false_eq_true, ↓reduceIte, id_eq] at he
        rcases he with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact hnd₁ x hx ((map_emb_isDiag_iff e₁ x).mp hdiag)
        · exact hnd₂ y hy ((map_emb_isDiag_iff e₂ y).mp hdiag)
      · simp only [T, ↓reduceIte] at he
        rcases he with rfl | (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hnd₀ hdiag
        · exact hnd₁ x hx ((map_emb_isDiag_iff e₁ x).mp hdiag)
        · exact hnd₂ y hy ((map_emb_isDiag_iff e₂ y).mp hdiag)).sdiff_eq_left
  have hcard_union : (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂).ncard = T₁.ncard + T₂.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective T₁ (map_emb_injective e₁),
      Set.ncard_image_of_injective T₂ (map_emb_injective e₂)]
  have hcard_fin : ∀ (m : ℕ) (S : Set (Sym2 (Fin m))),
      Nat.card S = S.ncard := fun _ _ => Nat.card_coe_set_eq _
  cases b
  · -- Case b = false (bridge edge absent)
    simp only [Bool.false_eq_true, false_and, or_false, true_and, T, ↓reduceIte, id_eq] at hT_es ⊢
    rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
      SimpleGraph.isTree_iff_connected_and_card, hT_es, hT₁_es, hT₂_es,
      hcard_fin, hcard_fin, hcard_fin, hcard_union]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    constructor
    · rintro ⟨hconn, hcard⟩
      have hc1 : (SimpleGraph.fromEdgeSet T₁).Connected :=
        ⟨fun u v => walk_restrict_left h₁ h₂ hk₂ T₁ T₂ hnd₂ u v (hconn.preconnected (e₁ u) (e₁ v))⟩
      have hc2 : (SimpleGraph.fromEdgeSet T₂).Connected :=
        ⟨fun u v => walk_restrict_right h₁ h₂ hk₂ T₁ T₂ u v (hconn.preconnected (e₂ u) (e₂ v))⟩
      have hge1 := ncard_ge_of_connected hk₁ T₁ hc1
      have hge2 := ncard_ge_of_connected hk₂ T₂ hc2
      exact ⟨⟨hc1, by omega⟩, ⟨hc2, by omega⟩⟩
    · rintro ⟨⟨hc1, hcard1⟩, ⟨hc2, hcard2⟩⟩
      have hto_h : ∀ x : Fin (k₁ + k₂ - 1),
          (SimpleGraph.fromEdgeSet (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂)).Reachable x (e₁ h₁) := by
        intro x
        rcases mem_range_emb1_or_emb2 h₁ h₂ hk₂ x with ⟨u, rfl⟩ | ⟨v, rfl⟩
        · exact lift_walk e₁ T₁ _ Set.subset_union_left (hc1.preconnected u h₁)
        · rw [← emb2_h2 h₂ h₁ hk₂]
          exact lift_walk e₂ T₂ _ Set.subset_union_right (hc2.preconnected v h₂)
      haveI : Nonempty (Fin (k₁ + k₂ - 1)) := ⟨⟨0, by omega⟩⟩
      exact ⟨⟨fun x y => (hto_h x).trans (hto_h y).symm⟩, by omega⟩
  · -- Case b = true (bridge edge present)
    simp only [Bool.true_eq_false, false_and, false_or, true_and, T, ↓reduceIte] at hT_es ⊢
    rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
      SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
      SimpleGraph.isTree_iff_connected_and_card,
      hT_es, hT₁_es, hT₂_es, hT₁_ins_es, hT₂_ins_es,
      hcard_fin, hcard_fin, hcard_fin, hcard_fin, hcard_fin,
      Set.ncard_insert_of_notMem he₀_not_union (Set.toFinite _), hcard_union]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hreach_e0 : (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Reachable
        (e₁ t₁) (e₂ t₂) :=
      SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨Or.inl rfl, by
        intro h; exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ t₂).mp h).1.symm⟩)
    constructor
    · rintro ⟨hconn, hcard⟩
      have hc1_ins : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).Connected :=
        ⟨fun u v => walk_project_left_bridge h₁ t₁ h₂ t₂ hk₂ T₁ T₂ u v (hconn.preconnected (e₁ u) (e₁ v))⟩
      have hc2_ins : (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).Connected :=
        ⟨fun u v => walk_project_right_bridge h₁ t₁ h₂ t₂ hk₂ T₁ T₂ u v (hconn.preconnected (e₂ u) (e₂ v))⟩
      have hge1_ins := ncard_ge_of_connected hk₁ (insert s(h₁, t₁) T₁) hc1_ins
      have hge2_ins := ncard_ge_of_connected hk₂ (insert s(h₂, t₂) T₂) hc2_ins
      have hle1_ins : (insert s(h₁, t₁) T₁).ncard ≤ T₁.ncard + 1 :=
        Set.ncard_insert_le _ _
      have hle2_ins : (insert s(h₂, t₂) T₂).ncard ≤ T₂.ncard + 1 :=
        Set.ncard_insert_le _ _
      have hcases : (T₁.ncard = k₁ - 1 ∧ T₂.ncard = k₂ - 2) ∨ (T₁.ncard = k₁ - 2 ∧ T₂.ncard = k₂ - 1) := by
        omega
      rcases hcases with ⟨hc1_eq, hc2_eq⟩ | ⟨hc1_eq, hc2_eq⟩
      · left
        have hnot2 : s(h₂, t₂) ∉ T₂ := by
          intro hmem
          have : (insert s(h₂, t₂) T₂).ncard = T₂.ncard := by
            rw [Set.insert_eq_of_mem hmem]
          omega
        have hcard2_ins : (insert s(h₂, t₂) T₂).ncard = k₂ - 1 := by
          rw [Set.ncard_insert_of_notMem hnot2 (Set.toFinite _)]; omega
        have ht2_ins : (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).IsTree := by
          rw [SimpleGraph.isTree_iff_connected_and_card, hT₂_ins_es, hcard_fin]
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
          exact ⟨hc2_ins, by omega⟩
        have hnot_r2 : ¬ (SimpleGraph.fromEdgeSet T₂).Reachable h₂ t₂ := by
          intro hr
          obtain ⟨p⟩ := hr
          have hadj_ins : (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).Adj h₂ t₂ :=
            (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨Or.inl rfl, hne₂⟩
          let hp' : (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).Walk h₂ t₂ :=
            p.map (SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)))
          have huniq : hp'.toPath = (SimpleGraph.Walk.cons hadj_ins .nil).toPath :=
            Subtype.ext ((ht2_ins.existsUnique_path h₂ t₂).unique hp'.toPath.2 (SimpleGraph.Walk.cons hadj_ins .nil).toPath.2)
          have he_mem : s(h₂, t₂) ∈ hp'.edges := by
            have h1 : s(h₂, t₂) ∈ (SimpleGraph.Walk.cons hadj_ins .nil).toPath.1.edges := by
              simp [SimpleGraph.Walk.toPath, SimpleGraph.Walk.bypass, hne₂]
            exact hp'.edges_toPath_subset_edges (huniq ▸ h1)
          have hmem_T2 : s(h₂, t₂) ∈ T₂ := by
            have : s(h₂, t₂) ∈ p.edges := by
              have hm : hp'.edges = p.edges := by
                simp [hp', SimpleGraph.Walk.edges_map, SimpleGraph.Hom.ofLE]
              rwa [← hm]
            have := p.edges_subset_edgeSet this
            rwa [hT₂_es] at this
          exact hnot2 hmem_T2
        -- Show H₁ is connected: otherwise h₁ and t₁ are disconnected in H₁, disconnecting H!
        have hc1 : (SimpleGraph.fromEdgeSet T₁).Connected := by
          by_contra hnc1
          have hnot_r1 : ¬ (SimpleGraph.fromEdgeSet T₁).Reachable h₁ t₁ := by
            intro hr
            apply hnc1
            haveI : Nonempty (Fin k₁) := ⟨h₁⟩
            refine ⟨fun u v => ?_⟩
            have h1 : ∀ w, (SimpleGraph.fromEdgeSet T₁).Reachable w h₁ := fun w => by
              rcases reach_endpoint_of_insert_connected h₁ t₁ T₁ hc1_ins w with h | h
              · exact h
              · exact h.trans hr.symm
            exact (h1 u).trans (h1 v).symm
          -- Build separation predicate on H: reachable from h₁ in H₁ or from h₂ in H₂.
          let P : Fin (k₁ + k₂ - 1) → Prop := fun x =>
            (∃ u : Fin k₁, e₁ u = x ∧ (SimpleGraph.fromEdgeSet T₁).Reachable u h₁) ∨
            (∃ v : Fin k₂, e₂ v = x ∧ (SimpleGraph.fromEdgeSet T₂).Reachable v h₂)
          have hP_h : P (e₁ h₁) := Or.inl ⟨h₁, rfl, SimpleGraph.Reachable.refl h₁⟩
          have hnotP_t1 : ¬ P (e₁ t₁) := by
            rintro (⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩)
            · have := e₁.injective hu; subst this; exact hnot_r1 hru.symm
            · have ⟨h1, _⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ v).mp hv.symm
              exact hne₁ h1.symm
          have hP_closed : ∀ {a b},
              (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Adj a b →
              P a → P b := by
            intro a b hab hPa
            rw [SimpleGraph.fromEdgeSet_adj] at hab
            rcases hab.1 with he0 | (h1 | h2)
            · rw [Sym2.eq_iff] at he0
              rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd hPa hnotP_t1
              · exfalso
                rcases hPa with ⟨u, hu, _⟩ | ⟨v, hv, hrv⟩
                · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ u t₂).mp hu).2.symm
                · have := e₂.injective hv; subst this; exact hnot_r2 hrv.symm
            · obtain ⟨x, hxT, hxeq⟩ := h1
              induction x using Sym2.ind with
              | _ c d =>
                rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
                have hadj : (SimpleGraph.fromEdgeSet T₁).Adj c d :=
                  (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨hxT, fun hcd => hab.2 (by rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcd])⟩
                rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have := e₁.injective hu; subst this
                    exact Or.inl ⟨d, rfl, hadj.symm.reachable.trans hru⟩
                  · have ⟨hc, _⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ c v).mp hv.symm
                    subst hc
                    exact Or.inl ⟨d, rfl, hadj.symm.reachable⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have := e₁.injective hu; subst this
                    exact Or.inl ⟨c, rfl, hadj.reachable.trans hru⟩
                  · have ⟨hd, _⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ d v).mp hv.symm
                    subst hd
                    exact Or.inl ⟨c, rfl, hadj.reachable⟩
            · obtain ⟨x, hxT, hxeq⟩ := h2
              induction x using Sym2.ind with
              | _ c d =>
                rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
                have hadj : (SimpleGraph.fromEdgeSet T₂).Adj c d :=
                  (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨hxT, fun hcd => hab.2 (by rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcd])⟩
                rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have ⟨_, hc⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ u c).mp hu
                    subst hc
                    exact Or.inr ⟨d, rfl, hadj.symm.reachable⟩
                  · have := e₂.injective hv; subst this
                    exact Or.inr ⟨d, rfl, hadj.symm.reachable.trans hrv⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have ⟨_, hd⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ u d).mp hu
                    subst hd
                    exact Or.inr ⟨c, rfl, hadj.reachable⟩
                  · have := e₂.injective hv; subst this
                    exact Or.inr ⟨c, rfl, hadj.reachable.trans hrv⟩
          have hP_walk : ∀ {a b},
              (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Walk a b →
              P a → P b := by
            intro a b w hPa
            induction w with
            | nil => exact hPa
            | cons hadj _ ih => exact ih (hP_closed hadj hPa)
          obtain ⟨w⟩ := hconn.preconnected (e₁ h₁) (e₁ t₁)
          exact hnotP_t1 (hP_walk w hP_h)
        exact ⟨⟨hc1, by omega⟩, hnot2, ⟨hc2_ins, by omega⟩⟩
      · right
        have hnot1 : s(h₁, t₁) ∉ T₁ := by
          intro hmem
          have : (insert s(h₁, t₁) T₁).ncard = T₁.ncard := by
            rw [Set.insert_eq_of_mem hmem]
          omega
        have hcard1_ins : (insert s(h₁, t₁) T₁).ncard = k₁ - 1 := by
          rw [Set.ncard_insert_of_notMem hnot1 (Set.toFinite _)]; omega
        have ht1_ins : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).IsTree := by
          rw [SimpleGraph.isTree_iff_connected_and_card, hT₁_ins_es, hcard_fin]
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
          exact ⟨hc1_ins, by omega⟩
        have hnot_r1 : ¬ (SimpleGraph.fromEdgeSet T₁).Reachable h₁ t₁ := by
          intro hr
          obtain ⟨p⟩ := hr
          have hadj_ins : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).Adj h₁ t₁ :=
            (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨Or.inl rfl, hne₁⟩
          let hp' : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).Walk h₁ t₁ :=
            p.map (SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)))
          have huniq : hp'.toPath = (SimpleGraph.Walk.cons hadj_ins .nil).toPath :=
            Subtype.ext ((ht1_ins.existsUnique_path h₁ t₁).unique hp'.toPath.2 (SimpleGraph.Walk.cons hadj_ins .nil).toPath.2)
          have he_mem : s(h₁, t₁) ∈ hp'.edges := by
            have h1 : s(h₁, t₁) ∈ (SimpleGraph.Walk.cons hadj_ins .nil).toPath.1.edges := by
              simp [SimpleGraph.Walk.toPath, SimpleGraph.Walk.bypass, hne₁]
            exact hp'.edges_toPath_subset_edges (huniq ▸ h1)
          have hmem_T1 : s(h₁, t₁) ∈ T₁ := by
            have : s(h₁, t₁) ∈ p.edges := by
              have hm : hp'.edges = p.edges := by
                simp [hp', SimpleGraph.Walk.edges_map, SimpleGraph.Hom.ofLE]
              rwa [← hm]
            have := p.edges_subset_edgeSet this
            rwa [hT₁_es] at this
          exact hnot1 hmem_T1
        have hc2 : (SimpleGraph.fromEdgeSet T₂).Connected := by
          by_contra hnc2
          have hnot_r2 : ¬ (SimpleGraph.fromEdgeSet T₂).Reachable h₂ t₂ := by
            intro hr
            apply hnc2
            haveI : Nonempty (Fin k₂) := ⟨h₂⟩
            refine ⟨fun u v => ?_⟩
            have h2 : ∀ w, (SimpleGraph.fromEdgeSet T₂).Reachable w h₂ := fun w => by
              rcases reach_endpoint_of_insert_connected h₂ t₂ T₂ hc2_ins w with h | h
              · exact h
              · exact h.trans hr.symm
            exact (h2 u).trans (h2 v).symm
          let P : Fin (k₁ + k₂ - 1) → Prop := fun x =>
            (∃ u : Fin k₁, e₁ u = x ∧ (SimpleGraph.fromEdgeSet T₁).Reachable u h₁) ∨
            (∃ v : Fin k₂, e₂ v = x ∧ (SimpleGraph.fromEdgeSet T₂).Reachable v h₂)
          have hP_h : P (e₂ h₂) := Or.inr ⟨h₂, rfl, SimpleGraph.Reachable.refl h₂⟩
          have hnotP_t2 : ¬ P (e₂ t₂) := by
            rintro (⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩)
            · have ⟨_, h2⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ u t₂).mp hu
              exact hne₂ h2.symm
            · have := e₂.injective hv; subst this; exact hnot_r2 hrv.symm
          have hP_closed : ∀ {a b},
              (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Adj a b →
              P a → P b := by
            intro a b hab hPa
            rw [SimpleGraph.fromEdgeSet_adj] at hab
            rcases hab.1 with he0 | (h1 | h2)
            · rw [Sym2.eq_iff] at he0
              rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso
                rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, _⟩
                · have := e₁.injective hu; subst this; exact hnot_r1 hru.symm
                · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ v).mp hv.symm).1.symm
              · exact absurd hPa hnotP_t2
            · obtain ⟨x, hxT, hxeq⟩ := h1
              induction x using Sym2.ind with
              | _ c d =>
                rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
                have hadj : (SimpleGraph.fromEdgeSet T₁).Adj c d :=
                  (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨hxT, fun hcd => hab.2 (by rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcd])⟩
                rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have := e₁.injective hu; subst this
                    exact Or.inl ⟨d, rfl, hadj.symm.reachable.trans hru⟩
                  · have ⟨hc, _⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ c v).mp hv.symm
                    subst hc
                    exact Or.inl ⟨d, rfl, hadj.symm.reachable⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have := e₁.injective hu; subst this
                    exact Or.inl ⟨c, rfl, hadj.reachable.trans hru⟩
                  · have ⟨hd, _⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ d v).mp hv.symm
                    subst hd
                    exact Or.inl ⟨c, rfl, hadj.reachable⟩
            · obtain ⟨x, hxT, hxeq⟩ := h2
              induction x using Sym2.ind with
              | _ c d =>
                rw [Sym2.map_mk, Sym2.eq_iff] at hxeq
                have hadj : (SimpleGraph.fromEdgeSet T₂).Adj c d :=
                  (SimpleGraph.fromEdgeSet_adj ..).mpr ⟨hxT, fun hcd => hab.2 (by rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcd])⟩
                rcases hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have ⟨_, hc⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ u c).mp hu
                    subst hc
                    exact Or.inr ⟨d, rfl, hadj.symm.reachable⟩
                  · have := e₂.injective hv; subst this
                    exact Or.inr ⟨d, rfl, hadj.symm.reachable.trans hrv⟩
                · rcases hPa with ⟨u, hu, hru⟩ | ⟨v, hv, hrv⟩
                  · have ⟨_, hd⟩ := (emb1_eq_emb2_iff h₁ h₂ hk₂ u d).mp hu
                    subst hd
                    exact Or.inr ⟨c, rfl, hadj.reachable⟩
                  · have := e₂.injective hv; subst this
                    exact Or.inr ⟨c, rfl, hadj.reachable.trans hrv⟩
          have hP_walk : ∀ {a b},
              (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Walk a b →
              P a → P b := by
            intro a b w hPa
            induction w with
            | nil => exact hPa
            | cons hadj _ ih => exact ih (hP_closed hadj hPa)
          obtain ⟨w⟩ := hconn.preconnected (e₂ h₂) (e₂ t₂)
          exact hnotP_t2 (hP_walk w hP_h)
        exact ⟨hnot1, ⟨hc1_ins, by omega⟩, ⟨hc2, by omega⟩⟩
    · rintro (⟨⟨hc1, hcard1⟩, hnot2, ⟨hc2_ins, hcard2_ins⟩⟩ |
              ⟨hnot1, ⟨hc1_ins, hcard1_ins⟩, ⟨hc2, hcard2⟩⟩)
      · rw [Set.ncard_insert_of_notMem hnot2 (Set.toFinite _)] at hcard2_ins
        have hto_h : ∀ x : Fin (k₁ + k₂ - 1),
            (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Reachable x (e₁ h₁) := by
          intro x
          rcases mem_range_emb1_or_emb2 h₁ h₂ hk₂ x with ⟨u, rfl⟩ | ⟨v, rfl⟩
          · exact lift_walk e₁ T₁ _ (Set.subset_union_left.trans (Set.subset_insert _ _)) (hc1.preconnected u h₁)
          · rcases reach_endpoint_of_insert_connected h₂ t₂ T₂ hc2_ins v with hvh | hvt
            · rw [← emb2_h2 h₂ h₁ hk₂]
              exact lift_walk e₂ T₂ _ (Set.subset_union_right.trans (Set.subset_insert _ _)) hvh
            · exact (lift_walk e₂ T₂ _ (Set.subset_union_right.trans (Set.subset_insert _ _)) hvt).trans
                (hreach_e0.symm.trans (lift_walk e₁ T₁ _ (Set.subset_union_left.trans (Set.subset_insert _ _))
                  (hc1.preconnected t₁ h₁)))
        haveI : Nonempty (Fin (k₁ + k₂ - 1)) := ⟨⟨0, by omega⟩⟩
        exact ⟨⟨fun x y => (hto_h x).trans (hto_h y).symm⟩, by omega⟩
      · rw [Set.ncard_insert_of_notMem hnot1 (Set.toFinite _)] at hcard1_ins
        have hto_h : ∀ x : Fin (k₁ + k₂ - 1),
            (SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂))).Reachable x (e₁ h₁) := by
          intro x
          rcases mem_range_emb1_or_emb2 h₁ h₂ hk₂ x with ⟨u, rfl⟩ | ⟨v, rfl⟩
          · rcases reach_endpoint_of_insert_connected h₁ t₁ T₁ hc1_ins u with huh | hut
            · exact lift_walk e₁ T₁ _ (Set.subset_union_left.trans (Set.subset_insert _ _)) huh
            · exact (lift_walk e₁ T₁ _ (Set.subset_union_left.trans (Set.subset_insert _ _)) hut).trans
                (hreach_e0.trans (by
                  rw [← emb2_h2 h₂ h₁ hk₂]
                  exact lift_walk e₂ T₂ _ (Set.subset_union_right.trans (Set.subset_insert _ _))
                    (hc2.preconnected t₂ h₂)))
          · rw [← emb2_h2 h₂ h₁ hk₂]
            exact lift_walk e₂ T₂ _ (Set.subset_union_right.trans (Set.subset_insert _ _)) (hc2.preconnected v h₂)
        haveI : Nonempty (Fin (k₁ + k₂ - 1)) := ⟨⟨0, by omega⟩⟩
        exact ⟨⟨fun x y => (hto_h x).trans (hto_h y).symm⟩, by omega⟩

end Composition

end OMA.R9H2Proof

open Classical SimpleGraph Finset Set OMA.R9H2Proof OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R14.H2 := by
  intro k₁ k₂ G₁ h₁ t₁ G₂ h₂ t₂ hk₁ hk₂ hne₁ hne₂
  let e₁ := emb1 k₁ k₂ hk₂
  let e₂ := emb2 k₁ k₂ h₂ h₁
  let e₀ : Sym2 (Fin (k₁ + k₂ - 1)) := s(e₁ t₁, e₂ t₂)
  let G : SimpleGraph (Fin (k₁ + k₂ - 1)) :=
    SimpleGraph.fromEdgeSet (insert e₀ (Sym2.map e₁ '' G₁.edgeSet ∪ Sym2.map e₂ '' G₂.edgeSet))
  have hG_es : G.edgeSet = insert e₀ (Sym2.map e₁ '' G₁.edgeSet ∪ Sym2.map e₂ '' G₂.edgeSet) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine (Set.disjoint_left.mpr fun e he hdiag => ?_).sdiff_eq_left
    rcases he with rfl | (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · have := Sym2.isDiag_iff_proj_eq.mp hdiag
      exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ t₂).mp this).1.symm
    · exact G₁.not_isDiag_of_mem_edgeSet hx ((map_emb_isDiag_iff e₁ x).mp hdiag)
    · exact G₂.not_isDiag_of_mem_edgeSet hy ((map_emb_isDiag_iff e₂ y).mp hdiag)
  refine ⟨G, ?_⟩
  let ST₁ : Set (Set (Sym2 (Fin k₁))) := {T | T ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let ST₂ : Set (Set (Sym2 (Fin k₂))) := {T | T ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let F₁ : Set (Set (Sym2 (Fin k₁))) := {T | T ⊆ G₁.edgeSet ∧ s(h₁, t₁) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T)).IsTree}
  let F₂ : Set (Set (Sym2 (Fin k₂))) := {T | T ⊆ G₂.edgeSet ∧ s(h₂, t₂) ∉ T ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T)).IsTree}
  let ST : Set (Set (Sym2 (Fin (k₁ + k₂ - 1)))) := {T | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  have hnum_eq : ∀ {m : ℕ} (H : SimpleGraph (Fin m)),
      numSpanningTrees H = ({T : Set (Sym2 (Fin m)) | T ⊆ H.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}).ncard :=
    fun _ => rfl
  rw [hnum_eq G, hnum_eq G₁, hnum_eq G₂]
  have hbij : Set.ncard ST = (ST₁ ×ˢ ST₂).ncard + (ST₁ ×ˢ F₂).ncard + (F₁ ×ˢ ST₂).ncard := by
    let φ : (Set (Sym2 (Fin k₁)) × Set (Sym2 (Fin k₂))) × Bool → Set (Sym2 (Fin (k₁ + k₂ - 1))) :=
      fun p => (if p.2 then insert e₀ else id) (Sym2.map e₁ '' p.1.1 ∪ Sym2.map e₂ '' p.1.2)
    let Dom : Set ((Set (Sym2 (Fin k₁)) × Set (Sym2 (Fin k₂))) × Bool) :=
      ((ST₁ ×ˢ ST₂) ×ˢ {false}) ∪ ((ST₁ ×ˢ F₂) ×ˢ {true}) ∪ ((F₁ ×ˢ ST₂) ×ˢ {true})
    have hST_eq : ST = φ '' Dom := by
      ext T
      constructor
      · intro ⟨hTsub, hTtr⟩
        let T₁ := {e ∈ G₁.edgeSet | Sym2.map e₁ e ∈ T}
        let T₂ := {e ∈ G₂.edgeSet | Sym2.map e₂ e ∈ T}
        let b := decide (e₀ ∈ T)
        have hT₁sub : T₁ ⊆ G₁.edgeSet := fun _ h => h.1
        have hT₂sub : T₂ ⊆ G₂.edgeSet := fun _ h => h.1
        have hTeq : T = φ ((T₁, T₂), b) := by
          ext e
          constructor
          · intro he
            have hmemG := hTsub he
            rw [hG_es] at hmemG
            rcases hmemG with rfl | (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
            · have hb : b = true := decide_eq_true he
              simp [φ, hb]
            · cases hb : b
              · simp only [φ, hb, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inl ⟨x, ⟨hx, he⟩, rfl⟩
              · simp only [φ, hb, ↓reduceIte]; exact Or.inr (Or.inl ⟨x, ⟨hx, he⟩, rfl⟩)
            · cases hb : b
              · simp only [φ, hb, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inr ⟨y, ⟨hy, he⟩, rfl⟩
              · simp only [φ, hb, ↓reduceIte]; exact Or.inr (Or.inr ⟨y, ⟨hy, he⟩, rfl⟩)
          · intro he
            cases hb : b
            · simp only [φ, hb, Bool.false_eq_true, ↓reduceIte, id_eq] at he
              rcases he with ⟨x, ⟨_, hx⟩, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩ <;> assumption
            · simp only [φ, hb, ↓reduceIte] at he
              rcases he with rfl | (⟨x, ⟨_, hx⟩, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩)
              · exact of_decide_eq_true hb
              · exact hx
              · exact hy
        rw [hTeq] at hTtr
        have hiff := (compose_isTree_iff G₁ h₁ t₁ G₂ h₂ t₂ hk₁ hk₂ hne₁ hne₂ T₁ T₂ b hT₁sub hT₂sub).mp hTtr
        refine ⟨((T₁, T₂), b), ?_, hTeq.symm⟩
        rcases hiff with ⟨hb, h1, h2⟩ | ⟨hb, h1, hn2, h2⟩ | ⟨hb, hn1, h1, h2⟩
        · exact Or.inl (Or.inl ⟨⟨⟨hT₁sub, h1⟩, ⟨hT₂sub, h2⟩⟩, hb⟩)
        · exact Or.inl (Or.inr ⟨⟨⟨hT₁sub, h1⟩, ⟨hT₂sub, hn2, h2⟩⟩, hb⟩)
        · exact Or.inr ⟨⟨⟨hT₁sub, hn1, h1⟩, ⟨hT₂sub, h2⟩⟩, hb⟩
      · rintro ⟨⟨⟨T₁, T₂⟩, b⟩, hdom, rfl⟩
        have hsub_and_tr : T₁ ⊆ G₁.edgeSet ∧ T₂ ⊆ G₂.edgeSet ∧
            ((b = false ∧ (SimpleGraph.fromEdgeSet T₁).IsTree ∧ (SimpleGraph.fromEdgeSet T₂).IsTree) ∨
             (b = true ∧ (SimpleGraph.fromEdgeSet T₁).IsTree ∧ s(h₂, t₂) ∉ T₂ ∧ (SimpleGraph.fromEdgeSet (insert s(h₂, t₂) T₂)).IsTree) ∨
             (b = true ∧ s(h₁, t₁) ∉ T₁ ∧ (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) T₁)).IsTree ∧ (SimpleGraph.fromEdgeSet T₂).IsTree)) := by
          rcases hdom with (⟨⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩, hb⟩ | ⟨⟨⟨hs1, ht1⟩, ⟨hs2, hn2, ht2⟩⟩, hb⟩) | ⟨⟨⟨hs1, hn1, ht1⟩, ⟨hs2, ht2⟩⟩, hb⟩
          · exact ⟨hs1, hs2, Or.inl ⟨hb, ht1, ht2⟩⟩
          · exact ⟨hs1, hs2, Or.inr (Or.inl ⟨hb, ht1, hn2, ht2⟩)⟩
          · exact ⟨hs1, hs2, Or.inr (Or.inr ⟨hb, hn1, ht1, ht2⟩)⟩
        refine ⟨?_, (compose_isTree_iff G₁ h₁ t₁ G₂ h₂ t₂ hk₁ hk₂ hne₁ hne₂ T₁ T₂ b hsub_and_tr.1 hsub_and_tr.2.1).mpr hsub_and_tr.2.2⟩
        rw [hG_es]
        intro e he
        cases b
        · simp only [φ, Bool.false_eq_true, ↓reduceIte, id_eq] at he
          rcases he with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · exact Or.inr (Or.inl ⟨x, hsub_and_tr.1 hx, rfl⟩)
          · exact Or.inr (Or.inr ⟨y, hsub_and_tr.2.1 hy, rfl⟩)
        · simp only [φ, ↓reduceIte] at he
          rcases he with rfl | (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨x, hsub_and_tr.1 hx, rfl⟩)
          · exact Or.inr (Or.inr ⟨y, hsub_and_tr.2.1 hy, rfl⟩)
    have hinj : Set.InjOn φ Dom := by
      have hsubD : ∀ p ∈ Dom, p.1.1 ⊆ G₁.edgeSet ∧ p.1.2 ⊆ G₂.edgeSet := by
        rintro ⟨⟨T₁, T₂⟩, b⟩ ((⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩ | ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩) | ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩) <;>
          exact ⟨h1, h2⟩
      intro p hp q hq heq
      have hps := hsubD p hp
      have hqs := hsubD q hq
      have hnot_e0 : ∀ {T₁ T₂}, T₁ ⊆ G₁.edgeSet → T₂ ⊆ G₂.edgeSet →
          e₀ ∉ Sym2.map e₁ '' T₁ ∪ Sym2.map e₂ '' T₂ := by
        intro T₁ T₂ hs1 hs2
        rintro (⟨x, _, hx⟩ | ⟨y, _, hy⟩)
        · induction x using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hx
            rcases hx with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ b t₂).mp hb).2.symm
            · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ a t₂).mp ha).2.symm
        · induction y using Sym2.ind with
          | _ c d =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hy
            rcases hy with ⟨hc, _⟩ | ⟨_, hd⟩
            · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ c).mp hc.symm).1.symm
            · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ d).mp hd.symm).1.symm
      have hmem_e0 : ∀ r, r.1.1 ⊆ G₁.edgeSet → r.1.2 ⊆ G₂.edgeSet → (e₀ ∈ φ r ↔ r.2 = true) := by
        intro r h1 h2
        cases hr : r.2
        · simp [φ, hr, hnot_e0 h1 h2]
        · simp [φ, hr]
      have hb_eq : p.2 = q.2 := by
        have h1 : p.2 = true ↔ q.2 = true := by
          rw [← hmem_e0 p hps.1 hps.2, heq, hmem_e0 q hqs.1 hqs.2]
        exact Bool.eq_iff_iff.mpr h1
      have hT1_eq : p.1.1 = q.1.1 := by
        ext x
        have hnot_r2 : ∀ {T₂ : Set (Sym2 (Fin k₂))}, T₂ ⊆ G₂.edgeSet →
            x ∈ G₁.edgeSet → Sym2.map e₁ x ∉ Sym2.map e₂ '' T₂ := by
          intro T₂ hs2 hx ⟨y, hy, hxy⟩
          induction x using Sym2.ind with
          | _ a b =>
            induction y using Sym2.ind with
            | _ c d =>
              rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hxy
              rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G₂.not_isDiag_of_mem_edgeSet (hs2 hy)
                  (by simp [((emb1_eq_emb2_iff h₁ h₂ hk₂ a c).mp h1.symm).2, ((emb1_eq_emb2_iff h₁ h₂ hk₂ b d).mp h2.symm).2])
              · exact G₂.not_isDiag_of_mem_edgeSet (hs2 hy)
                  (by simp [((emb1_eq_emb2_iff h₁ h₂ hk₂ b c).mp h1.symm).2, ((emb1_eq_emb2_iff h₁ h₂ hk₂ a d).mp h2.symm).2])
        have hne_e0 : Sym2.map e₁ x ≠ e₀ := by
          intro he
          induction x using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ b t₂).mp hb).2.symm
            · exact hne₂ ((emb1_eq_emb2_iff h₁ h₂ hk₂ a t₂).mp ha).2.symm
        constructor
        · intro hx
          have hmem : Sym2.map e₁ x ∈ φ p := by
            cases hp2 : p.2
            · simp only [φ, hp2, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inl ⟨x, hx, rfl⟩
            · simp only [φ, hp2, ↓reduceIte]; exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
          rw [heq] at hmem
          cases hq2 : q.2
          · simp only [φ, hq2, Bool.false_eq_true, ↓reduceIte, id_eq] at hmem
            rcases hmem with ⟨x', hx', hxx'⟩ | h2
            · rwa [map_emb_injective e₁ hxx'] at hx'
            · exact absurd h2 (hnot_r2 hqs.2 (hps.1 hx))
          · simp only [φ, hq2, ↓reduceIte] at hmem
            rcases hmem with h0 | (⟨x', hx', hxx'⟩ | h2)
            · exact absurd h0 hne_e0
            · rwa [map_emb_injective e₁ hxx'] at hx'
            · exact absurd h2 (hnot_r2 hqs.2 (hps.1 hx))
        · intro hx
          have hmem : Sym2.map e₁ x ∈ φ q := by
            cases hq2 : q.2
            · simp only [φ, hq2, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inl ⟨x, hx, rfl⟩
            · simp only [φ, hq2, ↓reduceIte]; exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
          rw [← heq] at hmem
          cases hp2 : p.2
          · simp only [φ, hp2, Bool.false_eq_true, ↓reduceIte, id_eq] at hmem
            rcases hmem with ⟨x', hx', hxx'⟩ | h2
            · rwa [map_emb_injective e₁ hxx'] at hx'
            · exact absurd h2 (hnot_r2 hps.2 (hqs.1 hx))
          · simp only [φ, hp2, ↓reduceIte] at hmem
            rcases hmem with h0 | (⟨x', hx', hxx'⟩ | h2)
            · exact absurd h0 hne_e0
            · rwa [map_emb_injective e₁ hxx'] at hx'
            · exact absurd h2 (hnot_r2 hps.2 (hqs.1 hx))
      have hT2_eq : p.1.2 = q.1.2 := by
        ext y
        have hnot_r1 : ∀ {T₁ : Set (Sym2 (Fin k₁))}, T₁ ⊆ G₁.edgeSet →
            y ∈ G₂.edgeSet → Sym2.map e₂ y ∉ Sym2.map e₁ '' T₁ := by
          intro T₁ hs1 hy ⟨x, hx, hxy⟩
          induction x using Sym2.ind with
          | _ a b =>
            induction y using Sym2.ind with
            | _ c d =>
              rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hxy
              rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G₂.not_isDiag_of_mem_edgeSet hy
                  (by simp [((emb1_eq_emb2_iff h₁ h₂ hk₂ a c).mp h1).2, ((emb1_eq_emb2_iff h₁ h₂ hk₂ b d).mp h2).2])
              · exact G₂.not_isDiag_of_mem_edgeSet hy
                  (by simp [((emb1_eq_emb2_iff h₁ h₂ hk₂ b c).mp h2).2, ((emb1_eq_emb2_iff h₁ h₂ hk₂ a d).mp h1).2])
        have hne_e0 : Sym2.map e₂ y ≠ e₀ := by
          intro he
          induction y using Sym2.ind with
          | _ c d =>
            rw [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨hc, _⟩ | ⟨_, hd⟩
            · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ c).mp hc.symm).1.symm
            · exact hne₁ ((emb1_eq_emb2_iff h₁ h₂ hk₂ t₁ d).mp hd.symm).1.symm
        constructor
        · intro hy
          have hmem : Sym2.map e₂ y ∈ φ p := by
            cases hp2 : p.2
            · simp only [φ, hp2, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inr ⟨y, hy, rfl⟩
            · simp only [φ, hp2, ↓reduceIte]; exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
          rw [heq] at hmem
          cases hq2 : q.2
          · simp only [φ, hq2, Bool.false_eq_true, ↓reduceIte, id_eq] at hmem
            rcases hmem with h1 | ⟨y', hy', hyy'⟩
            · exact absurd h1 (hnot_r1 hqs.1 (hps.2 hy))
            · rwa [map_emb_injective e₂ hyy'] at hy'
          · simp only [φ, hq2, ↓reduceIte] at hmem
            rcases hmem with h0 | (h1 | ⟨y', hy', hyy'⟩)
            · exact absurd h0 hne_e0
            · exact absurd h1 (hnot_r1 hqs.1 (hps.2 hy))
            · rwa [map_emb_injective e₂ hyy'] at hy'
        · intro hy
          have hmem : Sym2.map e₂ y ∈ φ q := by
            cases hq2 : q.2
            · simp only [φ, hq2, Bool.false_eq_true, ↓reduceIte, id_eq]; exact Or.inr ⟨y, hy, rfl⟩
            · simp only [φ, hq2, ↓reduceIte]; exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
          rw [← heq] at hmem
          cases hp2 : p.2
          · simp only [φ, hp2, Bool.false_eq_true, ↓reduceIte, id_eq] at hmem
            rcases hmem with h1 | ⟨y', hy', hyy'⟩
            · exact absurd h1 (hnot_r1 hps.1 (hqs.2 hy))
            · rwa [map_emb_injective e₂ hyy'] at hy'
          · simp only [φ, hp2, ↓reduceIte] at hmem
            rcases hmem with h0 | (h1 | ⟨y', hy', hyy'⟩)
            · exact absurd h0 hne_e0
            · exact absurd h1 (hnot_r1 hps.1 (hqs.2 hy))
            · rwa [map_emb_injective e₂ hyy'] at hy'
      exact Prod.ext (Prod.ext hT1_eq hT2_eq) hb_eq
    have hd12 : Disjoint ((ST₁ ×ˢ ST₂) ×ˢ {false}) ((ST₁ ×ˢ F₂) ×ˢ {true}) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by
        have := h1.2; have := h2.2; simp_all
    have hd12_3 : Disjoint (((ST₁ ×ˢ ST₂) ×ˢ {false}) ∪ ((ST₁ ×ˢ F₂) ×ˢ {true})) ((F₁ ×ˢ ST₂) ×ˢ {true}) :=
      Set.disjoint_left.mpr fun p h1 h2 => by
        rcases h1 with h1a | h1b
        · have := h1a.2; have := h2.2; simp_all
        · have htr1 : (SimpleGraph.fromEdgeSet p.1.1).IsTree := h1b.1.1.2
          have hnot1 : s(h₁, t₁) ∉ p.1.1 := h2.1.1.2.1
          have htr1_ins : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) p.1.1)).IsTree := h2.1.1.2.2
          have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp htr1).2
          have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp htr1_ins).2
          have hnd1 : ∀ e ∈ p.1.1, ¬ e.IsDiag := fun e he => G₁.not_isDiag_of_mem_edgeSet (h1b.1.1.1 he)
          have he1 : (SimpleGraph.fromEdgeSet p.1.1).edgeSet = p.1.1 := by
            rw [SimpleGraph.edgeSet_fromEdgeSet]
            exact (Set.disjoint_left.mpr fun e he hd => hnd1 e he hd).sdiff_eq_left
          have he2 : (SimpleGraph.fromEdgeSet (insert s(h₁, t₁) p.1.1)).edgeSet = insert s(h₁, t₁) p.1.1 := by
            rw [SimpleGraph.edgeSet_fromEdgeSet]
            exact (Set.disjoint_left.mpr fun e he hd => by
              rcases he with rfl | h
              · exact hne₁ (Sym2.isDiag_iff_proj_eq.mp hd)
              · exact hnd1 e h hd).sdiff_eq_left
          rw [he1, Nat.card_coe_set_eq] at hc1
          rw [he2, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot1 (Set.toFinite _)] at hc2
          omega
    rw [hST_eq, hinj.ncard_image]
    dsimp only [Dom]
    rw [Set.ncard_union_eq hd12_3 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _)]
    simp [Set.ncard_prod]
  rw [hbij, Set.ncard_prod, Set.ncard_prod, Set.ncard_prod]
