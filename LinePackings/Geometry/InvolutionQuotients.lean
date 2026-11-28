module

public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Separation.Hausdorff

/-! # Literal two-point orbit quotients of involutions

Two points are related exactly when they are equal or are interchanged by
the supplied involution. Equivariant homeomorphisms descend with their full
pointwise projection equation. Fixed points are permitted in the generic API.
-/

public section

namespace LinePackings

/-- The complete two-point orbit relation, without choosing representatives. -/
@[expose] def involutionSetoid {X : Type*} (τ : X → X) (hτ : Function.Involutive τ) : Setoid X where
  r x y := x = y ∨ τ x = y
  iseqv := {
    refl x := Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((congrArg τ h).symm.trans (hτ x))
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inl ((hτ x).symm.trans ((congrArg τ hxy).trans hyz)) }

theorem involutionSetoid_rel {X : Type*} (τ : X → X) (hτ : Function.Involutive τ) (x y : X) :
    involutionSetoid τ hτ x y ↔ x = y ∨ τ x = y := Iff.rfl

theorem involutionQuotient_eq_iff {X : Type*} (τ : X → X) (hτ : Function.Involutive τ) (x y : X) :
    Quotient.mk (involutionSetoid τ hτ) x = Quotient.mk (involutionSetoid τ hτ) y ↔
      x = y ∨ τ x = y := Quotient.eq

theorem involutionQuotient_preimage_image {X : Type*} (τ : X → X)
    (hτ : Function.Involutive τ) (U : Set X) :
    (Quotient.mk (involutionSetoid τ hτ)) ⁻¹' (Quotient.mk (involutionSetoid τ hτ) '' U) =
      U ∪ τ '' U := by
  ext x
  constructor
  · rintro ⟨y,hy,heq⟩
    rcases (involutionQuotient_eq_iff τ hτ y x).mp heq with rfl | h
    · exact Or.inl hy
    · exact Or.inr ⟨y,hy,h⟩
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact ⟨x,hx,rfl⟩
    · exact ⟨y,hy,(involutionQuotient_eq_iff τ hτ y (τ y)).mpr (Or.inr rfl)⟩

theorem isOpenQuotientMap_involutionQuotient {X : Type*} [TopologicalSpace X]
    (τ : X ≃ₜ X) (hτ : Function.Involutive τ) :
    IsOpenQuotientMap (Quotient.mk (involutionSetoid τ hτ)) := by
  refine ⟨Quotient.mk_surjective,continuous_quotient_mk',?_⟩
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := involutionSetoid τ hτ)).isCoinducing.isOpen_preimage.mp
  change IsOpen ((Quotient.mk (involutionSetoid τ hτ)) ⁻¹'
    (Quotient.mk (involutionSetoid τ hτ) '' U))
  rw [involutionQuotient_preimage_image]
  exact hU.union (τ.isOpenMap U hU)

theorem involutionQuotient_t2Space {X : Type*} [TopologicalSpace X] [T2Space X]
    (τ : X ≃ₜ X) (hτ : Function.Involutive τ) : T2Space (Quotient (involutionSetoid τ hτ)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_involutionQuotient τ hτ)).mpr
  have heq : {q : X × X | Quotient.mk (involutionSetoid τ hτ) q.1 =
      Quotient.mk (involutionSetoid τ hτ) q.2} =
      {q : X × X | q.1 = q.2} ∪ {q : X × X | τ q.1 = q.2} := by
    ext q
    exact involutionQuotient_eq_iff τ hτ q.1 q.2
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (τ.continuous.comp continuous_fst) continuous_snd)

theorem existsUnique_involutionQuotient_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : X → X) (hτ : Function.Involutive τ) (σ : Y → Y) (hσ : Function.Involutive σ)
    (H : X ≃ₜ Y) (hH : ∀ x, H (τ x) = σ (H x)) :
    ∃! QH : Quotient (involutionSetoid τ hτ) ≃ₜ Quotient (involutionSetoid σ hσ),
      ∀ x, QH (Quotient.mk _ x) = Quotient.mk _ (H x) := by
  have hrel (x y : X) : involutionSetoid τ hτ x y ↔ involutionSetoid σ hσ (H x) (H y) := by
    change x = y ∨ τ x = y ↔ H x = H y ∨ σ (H x) = H y
    rw [← hH,H.injective.eq_iff,H.injective.eq_iff]
  refine ⟨Homeomorph.Quotient.congr H hrel,(fun _ => rfl),?_⟩
  intro QH hQH
  apply Homeomorph.ext
  intro q
  exact Quotient.inductionOn q hQH

theorem isClosedEmbedding_involutionQuotient_comp
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    (τ : X ≃ₜ X) (hτ : Function.Involutive τ) (f : Y → X)
    (hf : Continuous f) (hinj : Function.Injective f)
    (hdisj : Disjoint (Set.range f) (τ '' Set.range f)) :
    Topology.IsClosedEmbedding (fun y => Quotient.mk (involutionSetoid τ hτ) (f y)) := by
  let : T2Space (Quotient (involutionSetoid τ hτ)) := involutionQuotient_t2Space τ hτ
  apply (continuous_quotient_mk'.comp hf).isClosedEmbedding
  intro a b h
  rcases (involutionQuotient_eq_iff τ hτ (f a) (f b)).mp h with h | h
  · exact hinj h
  · exact False.elim (Set.disjoint_left.mp hdisj (Set.mem_range_self b)
      ⟨f a,Set.mem_range_self a,h⟩)

theorem involutionQuotient_homeomorph_symm_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : X → X) (hτ : Function.Involutive τ) (σ : Y → Y) (hσ : Function.Involutive σ)
    (H : X ≃ₜ Y)
    (QH : Quotient (involutionSetoid τ hτ) ≃ₜ Quotient (involutionSetoid σ hσ))
    (hQH : ∀ x, QH (Quotient.mk _ x) = Quotient.mk _ (H x)) (y : Y) :
    QH.symm (Quotient.mk _ y) = Quotient.mk _ (H.symm y) := by
  apply QH.injective
  rw [QH.apply_symm_apply,hQH,H.apply_symm_apply]

end LinePackings
