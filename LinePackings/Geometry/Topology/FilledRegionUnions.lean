module

public import LinePackings.Geometry.Topology.NestedPolygonRegions
public import LinePackings.Geometry.Topology.PolygonLocalSides
public import LinePackings.Geometry.TwoLocalSides

/-! # The actual closed child regions fill the original bounded region

At a shared diagonal point off the parent curve, both child traces are
locally identical. Their disjoint bounded sides must be opposite local
pieces, so the diagonal is interior to the closed union. The closed union
then has no frontier in the connected parent interior and fills it exactly.
-/

public section

namespace LinePackings

private theorem opposite_pieces_subset_union {U₁ U₂ V₁ V₂ W S T : Set ℂ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hdis : Disjoint U₁ U₂)
    (hcase₁ : (U₁ ∩ W = S ∧ V₁ ∩ W = T) ∨ (U₁ ∩ W = T ∧ V₁ ∩ W = S))
    (hcase₂ : (U₂ ∩ W = S ∧ V₂ ∩ W = T) ∨ (U₂ ∩ W = T ∧ V₂ ∩ W = S)) :
    S ∪ T ⊆ U₁ ∪ U₂ := by
  rcases hcase₁ with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;> rcases hcase₂ with ⟨h₂,_⟩ | ⟨h₂,_⟩
  · obtain ⟨x,hx⟩ := hS
    exact False.elim (Set.disjoint_left.mp hdis
      (((h₁.symm ▸ hx) : x ∈ U₁ ∩ W).1) (((h₂.symm ▸ hx) : x ∈ U₂ ∩ W).1))
  · rintro x (hx | hx)
    · exact Or.inl (((h₁.symm ▸ hx) : x ∈ U₁ ∩ W).1)
    · exact Or.inr (((h₂.symm ▸ hx) : x ∈ U₂ ∩ W).1)
  · rintro x (hx | hx)
    · exact Or.inr (((h₂.symm ▸ hx) : x ∈ U₂ ∩ W).1)
    · exact Or.inl (((h₁.symm ▸ hx) : x ∈ U₁ ∩ W).1)
  · obtain ⟨x,hx⟩ := hT
    exact False.elim (Set.disjoint_left.mp hdis
      (((h₁.symm ▸ hx) : x ∈ U₁ ∩ W).1) (((h₂.symm ▸ hx) : x ∈ U₂ ∩ W).1))

theorem shared_boundary_interior_closed_union {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    {B B₂ D U V U₁ V₁ U₂ V₂ : Set ℂ}
    (hoU : IsOpen U) (hcover : U ∪ V = Bᶜ) (hfU : frontier U = B)
    (hD : D ⊆ closure U) (hcurves : Set.range c ∪ B₂ = B ∪ D) (hinter : Set.range c ∩ B₂ = D)
    (ho₁ : IsOpen U₁) (he₁ : IsOpen V₁) (hdis₁ : Disjoint U₁ V₁)
    (hc₁ : U₁ ∪ V₁ = (Set.range c)ᶜ) (hf₁ : frontier U₁ = Set.range c) (hg₁ : frontier V₁ = Set.range c)
    (ho₂ : IsOpen U₂) (he₂ : IsOpen V₂) (hdis₂ : Disjoint U₂ V₂)
    (hc₂ : U₂ ∪ V₂ = B₂ᶜ) (hf₂ : frontier U₂ = B₂) (hg₂ : frontier V₂ = B₂)
    (hchildren : Disjoint U₁ U₂) : D \ B ⊆ interior (closure U₁ ∪ closure U₂) := by
  rintro x ⟨hxD,hxB⟩
  have hxcl := hD hxD
  rw [closure_eq_self_union_frontier,hfU] at hxcl
  have hxU : x ∈ U := hxcl.resolve_right hxB
  have hxBoth : x ∈ Set.range c ∩ B₂ := hinter.symm ▸ hxD
  obtain ⟨W,S,T,hW,hxW,hWU,hS,hT,hSp,hTp,hdis,hlocal₁⟩ :=
    exists_cyclicPolygon_local_sides hn c hc hseg x hxBoth.1 U hoU hxU
  have htrace (z : ℂ) (hzW : z ∈ W) : z ∈ Set.range c ↔ z ∈ B₂ := by
    have hznotB : z ∉ B := by
      have hm : z ∈ U ∪ V := Or.inl (hWU hzW)
      rw [hcover] at hm
      exact hm
    constructor
    · intro hz₁
      have hm : z ∈ B ∪ D := hcurves ▸ Or.inl hz₁
      have hzD := hm.resolve_left hznotB
      exact ((hinter.symm ▸ hzD) : z ∈ Set.range c ∩ B₂).2
    · intro hz₂
      have hm : z ∈ B ∪ D := hcurves ▸ Or.inr hz₂
      have hzD := hm.resolve_left hznotB
      exact ((hinter.symm ▸ hzD) : z ∈ Set.range c ∩ B₂).1
  have hlocal₂ : W \ B₂ = S ∪ T := by
    have heq : W \ B₂ = W \ Set.range c := by
      ext z
      constructor
      · rintro ⟨hz,hn⟩; exact ⟨hz,fun h => hn ((htrace z hz).mp h)⟩
      · rintro ⟨hz,hn⟩; exact ⟨hz,fun h => hn ((htrace z hz).mpr h)⟩
    exact heq.trans hlocal₁
  have hcase₁ := local_sides_eq_of_two_preconnected_pieces ho₁ he₁ hdis₁ hc₁ hW hxW
    (frontier_subset_closure (hf₁.symm ▸ hxBoth.1))
    (frontier_subset_closure (hg₁.symm ▸ hxBoth.1))
    hSp.isConnected.isPreconnected hTp.isConnected.isPreconnected hlocal₁
  have hcase₂ := local_sides_eq_of_two_preconnected_pieces ho₂ he₂ hdis₂ hc₂ hW hxW
    (frontier_subset_closure (hf₂.symm ▸ hxBoth.2))
    (frontier_subset_closure (hg₂.symm ▸ hxBoth.2))
    hSp.isConnected.isPreconnected hTp.isConnected.isPreconnected hlocal₂
  have hpieces := opposite_pieces_subset_union hSp.isConnected.nonempty hTp.isConnected.nonempty
    hchildren hcase₁ hcase₂
  have hfill : W ⊆ closure U₁ ∪ closure U₂ := by
    intro z hz
    by_cases hzcurve : z ∈ Set.range c
    · exact Or.inl (frontier_subset_closure (hf₁.symm ▸ hzcurve))
    · have hm : z ∈ S ∪ T := hlocal₁ ▸ ⟨hz,hzcurve⟩
      exact (hpieces hm).elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h))
  exact interior_maximal hfill hW hxW

theorem closed_child_union_fills_parent {B B₁ B₂ D U U₁ U₂ : Set ℂ}
    (ho : IsOpen U) (hU : IsPreconnected U) (hf : frontier U = B)
    (ho₁ : IsOpen U₁) (hU₁ : U₁.Nonempty) (hinside₁ : U₁ ⊆ U) (hinside₂ : U₂ ⊆ U)
    (hf₁ : frontier U₁ = B₁) (hf₂ : frontier U₂ = B₂)
    (hcurves : B₁ ∪ B₂ = B ∪ D)
    (hshared : D \ B ⊆ interior (closure U₁ ∪ closure U₂)) :
    closure U₁ ∪ closure U₂ = closure U := by
  let K := closure U₁ ∪ closure U₂
  have hKclosed : IsClosed K := isClosed_closure.union isClosed_closure
  have hfront : frontier K ⊆ B := by
    intro z hz
    have hm : z ∈ B₁ ∪ B₂ := by
      rcases frontier_union_subset (closure U₁) (closure U₂) hz with h₁ | h₂
      · exact Or.inl (hf₁ ▸ frontier_closure_subset h₁.1)
      · exact Or.inr (hf₂ ▸ frontier_closure_subset h₂.2)
    have hBD : z ∈ B ∪ D := hcurves ▸ hm
    by_cases hzB : z ∈ B
    · exact hzB
    · have hzD := hBD.resolve_left hzB
      exact False.elim (hz.2 (hshared ⟨hzD,hzB⟩))
  have hsub : U ⊆ interior K ∪ Kᶜ := by
    intro z hzU
    have hznot : z ∉ frontier K := by
      intro hzK
      have hzB := hfront hzK
      have hzF : z ∈ frontier U := hf.symm ▸ hzB
      rw [ho.frontier_eq] at hzF
      exact hzF.2 hzU
    have hm : z ∈ (frontier K)ᶜ := hznot
    rw [compl_frontier_eq_union_interior,hKclosed.isOpen_compl.interior_eq] at hm
    exact hm
  have hdis : Disjoint (interior K) Kᶜ := Set.disjoint_left.mpr
    (fun _ hI hnot => hnot (interior_subset hI))
  have hU₁int : U₁ ⊆ interior K := interior_maximal
    (fun _ h => Or.inl (subset_closure h)) ho₁
  obtain ⟨x,hx⟩ := hU₁
  have hUin : U ⊆ interior K := hU.subset_left_of_subset_union isOpen_interior hKclosed.isOpen_compl
    hdis hsub ⟨x,hinside₁ hx,hU₁int hx⟩
  apply Set.Subset.antisymm
  · exact Set.union_subset (closure_mono hinside₁) (closure_mono hinside₂)
  · exact closure_minimal (hUin.trans interior_subset) hKclosed

end LinePackings
