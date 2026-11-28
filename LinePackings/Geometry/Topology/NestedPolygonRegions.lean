module

public import LinePackings.Geometry.Convex.ExteriorHalfspaces

/-! # Containment and disjointness of actual bounded child regions

The connected unbounded parent exterior is disjoint from each child curve.
It therefore lies in that child's unbounded component. A nonshared original
boundary point excludes nesting of the two bounded child components.
-/

public section

namespace LinePackings

theorem child_region_inside_parent {B B₁ D U V U₁ V₁ : Set ℂ}
    (hcover : U ∪ V = Bᶜ) (hclU : closure U = Vᶜ) (hclV : closure V = Uᶜ)
    (hV : IsPreconnected V) (hunbounded : ¬ Bornology.IsBounded V)
    (hcurve : B₁ ⊆ B ∪ D) (hD : D ⊆ closure U)
    (hcover₁ : U₁ ∪ V₁ = B₁ᶜ) (hclV₁ : closure V₁ = U₁ᶜ)
    (hbounded₁ : Bornology.IsBounded U₁)
    (hcomponent₁ : ∀ x ∈ U₁, connectedComponentIn B₁ᶜ x = U₁) :
    V ⊆ V₁ ∧ U₁ ⊆ U ∧ closure U₁ ⊆ closure U := by
  have havoid : V ⊆ B₁ᶜ := by
    intro z hz hzB₁
    have hznotB : z ∉ B := by
      have hm : z ∈ U ∪ V := Or.inr hz
      rw [hcover] at hm
      exact hm
    rcases hcurve hzB₁ with hzB | hzD
    · exact hznotB hzB
    · have hm := hD hzD
      rw [hclU] at hm
      exact hm hz
  have hVV₁ : V ⊆ V₁ := preconnected_unbounded_subset_exterior hcover₁ hbounded₁
    hcomponent₁ hV havoid hunbounded
  have hUU₁ : U₁ ⊆ U := by
    intro z hz₁
    by_contra hz
    have hm : z ∈ closure V := hclV.symm ▸ hz
    have hm₁ := closure_mono hVV₁ hm
    rw [hclV₁] at hm₁
    exact hm₁ hz₁
  exact ⟨hVV₁,hUU₁,closure_mono hUU₁⟩

theorem bounded_child_regions_disjoint {B B₁ B₂ D U V U₁ V₁ U₂ V₂ : Set ℂ}
    (hcover : U ∪ V = Bᶜ) (hinside₁ : U₁ ⊆ U) (hinside₂ : U₂ ⊆ U)
    (hcurves : B₁ ∪ B₂ = B ∪ D) (hinter : B₁ ∩ B₂ = D)
    (hcover₁ : U₁ ∪ V₁ = B₁ᶜ) (hcover₂ : U₂ ∪ V₂ = B₂ᶜ)
    (ho₂ : IsOpen U₂) (he₂ : IsOpen V₂) (hdis₂ : Disjoint U₂ V₂)
    (hconn₁ : IsPreconnected U₁) (hf₁ : frontier U₁ = B₁) (hf₂ : frontier U₂ = B₂)
    (hwitness : ∃ x ∈ B₁ ∩ B, x ∉ D) : Disjoint U₁ U₂ := by
  have hparent {x : ℂ} (hx : x ∈ U) : x ∉ B := by
    have hm : x ∈ U ∪ V := Or.inl hx
    rw [hcover] at hm
    exact hm
  have hchild {x : ℂ} (hx : x ∈ U₁) : x ∉ B₁ := by
    have hm : x ∈ U₁ ∪ V₁ := Or.inl hx
    rw [hcover₁] at hm
    exact hm
  have hsub : U₁ ⊆ U₂ ∪ V₂ := by
    intro x hx
    rw [hcover₂]
    intro hxB₂
    have hm : x ∈ B ∪ D := hcurves ▸ Or.inr hxB₂
    rcases hm with hxB | hxD
    · exact hparent (hinside₁ hx) hxB
    · have hm₁ : x ∈ B₁ ∩ B₂ := hinter.symm ▸ hxD
      exact hchild hx hm₁.1
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  have hnest : U₁ ⊆ U₂ := hconn₁.subset_left_of_subset_union ho₂ he₂ hdis₂ hsub ⟨z,hz₁,hz₂⟩
  obtain ⟨x,⟨hx₁,hxB⟩,hxD⟩ := hwitness
  have hxcl₁ : x ∈ closure U₁ := frontier_subset_closure (hf₁.symm ▸ hx₁)
  have hxcl₂ := closure_mono hnest hxcl₁
  have hxnot₂ : x ∉ B₂ := fun h => hxD (hinter ▸ ⟨hx₁,h⟩)
  rw [closure_eq_self_union_frontier,hf₂] at hxcl₂
  exact hparent (hinside₂ (hxcl₂.resolve_right hxnot₂)) hxB

theorem closure_inter_of_disjoint_open_frontiers {X : Type*} [TopologicalSpace X]
    {U₁ U₂ B₁ B₂ D : Set X} (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hdis : Disjoint U₁ U₂) (hf₁ : frontier U₁ = B₁) (hf₂ : frontier U₂ = B₂)
    (hinter : B₁ ∩ B₂ = D) : closure U₁ ∩ closure U₂ = D := by
  have hcl₁ : closure U₁ ⊆ U₂ᶜ := closure_minimal
    (fun _ hx₁ hx₂ => Set.disjoint_left.mp hdis hx₁ hx₂) ho₂.isClosed_compl
  have hcl₂ : closure U₂ ⊆ U₁ᶜ := closure_minimal
    (fun _ hx₂ hx₁ => Set.disjoint_left.mp hdis hx₁ hx₂) ho₁.isClosed_compl
  apply Set.Subset.antisymm
  · rintro x ⟨hx₁,hx₂⟩
    have hf₁x : x ∈ frontier U₁ := by rw [ho₁.frontier_eq]; exact ⟨hx₁,hcl₂ hx₂⟩
    have hf₂x : x ∈ frontier U₂ := by rw [ho₂.frontier_eq]; exact ⟨hx₂,hcl₁ hx₁⟩
    rw [hf₁] at hf₁x
    rw [hf₂] at hf₂x
    exact hinter ▸ ⟨hf₁x,hf₂x⟩
  · intro x hx
    have hm : x ∈ B₁ ∩ B₂ := hinter.symm ▸ hx
    exact ⟨frontier_subset_closure (hf₁.symm ▸ hm.1),frontier_subset_closure (hf₂.symm ▸ hm.2)⟩

end LinePackings
