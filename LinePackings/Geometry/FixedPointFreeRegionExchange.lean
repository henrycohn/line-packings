module

public import LinePackings.Geometry.FixedPointFreeDiskImages

/-! # A fixed-point-free homeomorphism exchanges the two actual components

The component and disk witnesses are ordinary standing data of this generic
topological step. The original-curve producer constructs them internally.
Both open-region and whole-closure image equalities are proved.
-/

public section

namespace LinePackings

theorem fixedPointFree_homeomorph_exchanges_components {X : Type*} [TopologicalSpace X]
    (A : X ≃ₜ X) (hfixed : ∀ x, A x ≠ x) (Γ U V : Set X)
    (hΓ : A '' Γ = Γ) (hU : U.Nonempty) (hd : Disjoint U V) (hcover : U ∪ V = Γᶜ)
    (hcomponentU : ∀ x ∈ U, connectedComponentIn Γᶜ x = U)
    (hcomponentV : ∀ x ∈ V, connectedComponentIn Γᶜ x = V)
    (H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U) :
    A '' U = V ∧ A '' V = U ∧ A '' closure U = closure V ∧ A '' closure V = closure U := by
  have hcomp : A '' Γᶜ = Γᶜ := by rw [A.image_compl,hΓ]
  obtain ⟨x,hx⟩ := hU
  have hxΓ : x ∈ Γᶜ := hcover ▸ Or.inl hx
  have hAxΓ : A x ∈ Γᶜ := hcomp ▸ Set.mem_image_of_mem A hxΓ
  have hmap : A '' U = connectedComponentIn Γᶜ (A x) := by
    rw [← hcomponentU x hx,A.image_connectedComponentIn hxΓ,hcomp]
  have hfirst : A '' U = V := by
    have hAx : A x ∈ U ∪ V := hcover.symm ▸ hAxΓ
    rcases hAx with hAxU | hAxV
    · have hself : A '' U = U := hmap.trans (hcomponentU _ hAxU)
      have hclself : A '' closure U = closure U := by rw [A.image_closure,hself]
      exact False.elim (not_mapsTo_disk_of_fixedPoint_free A A.continuous hfixed (closure U) H
        (fun y hy => hclself ▸ Set.mem_image_of_mem A hy))
    · exact hmap.trans (hcomponentV _ hAxV)
  have hVdiff : V = Γᶜ \ U := by
    ext y
    constructor
    · intro hy
      exact ⟨hcover ▸ Or.inr hy,fun hyU => Set.disjoint_left.mp hd hyU hy⟩
    · rintro ⟨hy,hnot⟩
      exact (hcover.symm ▸ hy).resolve_left hnot
  have hUdiff : U = Γᶜ \ V := by
    ext y
    constructor
    · intro hy
      exact ⟨hcover ▸ Or.inl hy,fun hyV => Set.disjoint_left.mp hd hy hyV⟩
    · rintro ⟨hy,hnot⟩
      exact (hcover.symm ▸ hy).resolve_right hnot
  have hsecond : A '' V = U := by
    rw [hVdiff,Set.image_sdiff A.injective,hcomp,hfirst,← hUdiff]
  exact ⟨hfirst,hsecond,by rw [A.image_closure,hfirst],by rw [A.image_closure,hsecond]⟩

end LinePackings
