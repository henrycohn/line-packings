module

public import LinePackings.Geometry.Contact.ContactWalkArcUnions

/-! # The actual graph-edge cut cannot split any whole contact-face interior

Every actual face lies in the complementary component of the original
walk trace containing its basepoint. The two proved cut components therefore
contain each whole face, and their closures contain its entire closure.
-/

public section

namespace LinePackings

theorem contactFaces_not_split_by_walk_cut {N : ℕ} {ι : Type*} (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v)
    (F : ι → UnitSphere (Space 3)) (hF : Set.range F = contactWalkArcUnion P p)
    (U V : Set (UnitSphere (Space 3))) (hcover : U ∪ V = (Set.range F)ᶜ)
    (hcomponentU : ∀ x ∈ U, connectedComponentIn (Set.range F)ᶜ x = U)
    (hcomponentV : ∀ x ∈ V, connectedComponentIn (Set.range F)ᶜ x = V) :
    ∀ x : ContactFaceBase P,
      (contactFace P x ⊆ U ∧ closure (contactFace P x) ⊆ closure U) ∨
      (contactFace P x ⊆ V ∧ closure (contactFace P x) ⊆ closure V) := by
  intro x
  have hx : x.val ∉ Set.range F := by
    rw [hF]
    exact fun h => x.property (contactWalkArcUnion_subset_trace P p h)
  have hside : x.val ∈ U ∪ V := hcover.symm ▸ hx
  have hsub := contactFace_subset_walkComplement_component P p x
  rw [← hF] at hsub
  rcases hside with hxU | hxV
  · rw [hcomponentU x.val hxU] at hsub
    exact Or.inl ⟨hsub,closure_mono hsub⟩
  · rw [hcomponentV x.val hxV] at hsub
    exact Or.inr ⟨hsub,closure_mono hsub⟩

end LinePackings
