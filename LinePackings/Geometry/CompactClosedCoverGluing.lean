module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Constructions.SumProd

/-! # Continuous gluing on an entire finite compact closed cover

The covering maps are the actual subtype inclusions. Compact-to-Hausdorff
quotient descent glues the two supplied maps exactly on their intersection.
-/

public section

namespace LinePackings

theorem existsUnique_continuous_compactCover_lift {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (s t : Set X) (hs : IsCompact s) (ht : IsCompact t) (hcover : s ∪ t = Set.univ)
    (f : s → Y) (g : t → Y) (hf : Continuous f) (hg : Continuous g)
    (hmatch : ∀ (x : s) (y : t), x.val = y.val → f x = g y) :
    ∃! F : X → Y, Continuous F ∧
      (∀ x : s, F x.val = f x) ∧ ∀ y : t, F y.val = g y := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let : CompactSpace t := isCompact_iff_compactSpace.mp ht
  let q : C(s ⊕ t,X) := ⟨Sum.elim Subtype.val Subtype.val,
    continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_subtype_val⟩⟩
  let E : C(s ⊕ t,Y) := ⟨Sum.elim f g,continuous_sum_dom.mpr ⟨hf,hg⟩⟩
  have hqsurj : Function.Surjective q := by
    intro x
    have hx : x ∈ s ∪ t := hcover.symm ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  have hq : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hqsurj q.continuous
  have hfac : Function.FactorsThrough E q := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg f (Subtype.ext hxy)
      | inr y => exact hmatch x y hxy
    | inr x =>
      cases y with
      | inl y => exact (hmatch y x hxy.symm).symm
      | inr y => exact congrArg g (Subtype.ext hxy)
  let F := hq.lift E hfac
  have heq : F.comp q = E := hq.lift_comp E hfac
  have hleft (x : s) : F x.val = f x := congrArg (fun k : C(s ⊕ t,Y) => k (Sum.inl x)) heq
  have hright (x : t) : F x.val = g x := congrArg (fun k : C(s ⊕ t,Y) => k (Sum.inr x)) heq
  refine ⟨F,⟨F.continuous,hleft,hright⟩,?_⟩
  intro G hG
  funext x
  obtain ⟨x,rfl⟩ := hqsurj x
  cases x with
  | inl x => exact (hG.2.1 x).trans (hleft x).symm
  | inr x => exact (hG.2.2 x).trans (hright x).symm

end LinePackings
