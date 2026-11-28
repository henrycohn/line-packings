module

public import LinePackings.Geometry.CompactClosedCoverGluing
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # A homeomorphism from two actual compact patches with exact overlap fibers -/

public section

namespace LinePackings

theorem exists_homeomorph_compactCover {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (s t : Set X) (hs : IsCompact s) (ht : IsCompact t) (hcover : s ∪ t = Set.univ)
    (f : s → Y) (g : t → Y) (hf : Continuous f) (hg : Continuous g)
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hmatch : ∀ (x : s) (y : t), x.val = y.val → f x = g y)
    (hcross : ∀ y : t, g y ∈ Set.range f ↔ y.val ∈ s)
    (hrange : Set.range f ∪ Set.range g = Set.univ) :
    ∃ e : X ≃ₜ Y, (∀ x : s, e x.val = f x) ∧ ∀ y : t, e y.val = g y := by
  classical
  obtain ⟨F,⟨hF,hleft,hright⟩,_⟩ :=
    existsUnique_continuous_compactCover_lift s t hs ht hcover f g hf hg hmatch
  have hinj : Function.Injective F := by
    intro x y hxy
    have hx : x ∈ s ∪ t := hcover.symm ▸ Set.mem_univ x
    have hy : y ∈ s ∪ t := hcover.symm ▸ Set.mem_univ y
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have heq : f ⟨x,hx⟩ = f ⟨y,hy⟩ := (hleft ⟨x,hx⟩).symm.trans (hxy.trans (hleft ⟨y,hy⟩))
      exact congrArg Subtype.val (hfi heq)
    · have heq : f ⟨x,hx⟩ = g ⟨y,hy⟩ := (hleft ⟨x,hx⟩).symm.trans (hxy.trans (hright ⟨y,hy⟩))
      have hys : y ∈ s := (hcross ⟨y,hy⟩).mp ⟨⟨x,hx⟩,heq⟩
      have hfy : f ⟨y,hys⟩ = g ⟨y,hy⟩ := hmatch _ _ rfl
      exact congrArg Subtype.val (hfi (heq.trans hfy.symm))
    · have heq : f ⟨y,hy⟩ = g ⟨x,hx⟩ := (hleft ⟨y,hy⟩).symm.trans (hxy.symm.trans (hright ⟨x,hx⟩))
      have hxs : x ∈ s := (hcross ⟨x,hx⟩).mp ⟨⟨y,hy⟩,heq⟩
      have hfx : f ⟨x,hxs⟩ = g ⟨x,hx⟩ := hmatch _ _ rfl
      exact (congrArg Subtype.val (hfi (heq.trans hfx.symm))).symm
    · have heq : g ⟨x,hx⟩ = g ⟨y,hy⟩ := (hright ⟨x,hx⟩).symm.trans (hxy.trans (hright ⟨y,hy⟩))
      exact congrArg Subtype.val (hgi heq)
  have hsurj : Function.Surjective F := by
    intro y
    have hy : y ∈ Set.range f ∪ Set.range g := hrange.symm ▸ Set.mem_univ y
    rcases hy with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨x.val,hleft x⟩
    · exact ⟨x.val,hright x⟩
  let : CompactSpace X := isCompact_univ_iff.mp (hcover ▸ hs.union ht)
  let e := IsHomeomorph.homeomorph F
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hF,hinj,hsurj⟩)
  exact ⟨e,hleft,hright⟩

end LinePackings
