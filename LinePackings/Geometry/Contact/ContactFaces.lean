module

public import LinePackings.Geometry.Contact.ContactTrace
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Actual sphere-relative complementary components of the contact core

The base point belongs to the complement. These are the full connected
components in the unit sphere, with isolated packing points retained.
Convexity, hemispherical closure, polygonal simplicity and disk topology
are separate obligations; none is built into these definitions.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

abbrev ContactFaceBase (P : LinePacking 3 N) :=
  {x : UnitSphere (Space 3) // x ∈ (sphereContactTrace P)ᶜ}

theorem existsUnique_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    ∃! S : Set (UnitSphere (Space 3)), x.val ∈ S ∧ IsPreconnected S ∧
      S ⊆ (sphereContactTrace P)ᶜ ∧
      ∀ T : Set (UnitSphere (Space 3)), x.val ∈ T → IsPreconnected T →
        T ⊆ (sphereContactTrace P)ᶜ → T ⊆ S := by
  let U := connectedComponentIn (sphereContactTrace P)ᶜ x.val
  have hx : x.val ∈ U := mem_connectedComponentIn x.property
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  have hsub : U ⊆ (sphereContactTrace P)ᶜ := connectedComponentIn_subset _ _
  refine ⟨U,⟨hx,hU,hsub,fun _ ht hT hc => hT.subset_connectedComponentIn ht hc⟩,?_⟩
  rintro S ⟨hxs,hS,hsc,hmax⟩
  exact Set.Subset.antisymm (hS.subset_connectedComponentIn hxs hsc) (hmax U hx hU hsub)

noncomputable def contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    Set (UnitSphere (Space 3)) := connectedComponentIn (sphereContactTrace P)ᶜ x.val

theorem contactFace_self_mem (P : LinePacking 3 N) (x : ContactFaceBase P) :
    x.val ∈ contactFace P x := mem_connectedComponentIn x.property

theorem contactFace_subset_complement (P : LinePacking 3 N) (x : ContactFaceBase P) :
    contactFace P x ⊆ (sphereContactTrace P)ᶜ := connectedComponentIn_subset _ _

theorem isConnected_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    IsConnected (contactFace P x) := isConnected_connectedComponentIn_iff.mpr x.property

theorem isOpen_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    IsOpen (contactFace P x) := (isOpen_contactComplement P).connectedComponentIn

theorem isPathConnected_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    IsPathConnected (contactFace P x) :=
  (isOpen_contactFace P x).isConnected_iff_isPathConnected.mp (isConnected_contactFace P x)

theorem preconnected_subset_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P)
    {S : Set (UnitSphere (Space 3))} (hS : IsPreconnected S) (hx : x.val ∈ S)
    (hcomp : S ⊆ (sphereContactTrace P)ᶜ) : S ⊆ contactFace P x :=
  hS.subset_connectedComponentIn hx hcomp

theorem contactFace_eq_iff (P : LinePacking 3 N) (x : ContactFaceBase P)
    (S : Set (UnitSphere (Space 3))) :
    contactFace P x = S ↔ x.val ∈ S ∧ IsPreconnected S ∧ S ⊆ (sphereContactTrace P)ᶜ ∧
      ∀ T : Set (UnitSphere (Space 3)), x.val ∈ T → IsPreconnected T →
        T ⊆ (sphereContactTrace P)ᶜ → T ⊆ S := by
  constructor
  · rintro rfl
    exact ⟨contactFace_self_mem P x,(isConnected_contactFace P x).2,
      contactFace_subset_complement P x,fun _ hx ht hc => preconnected_subset_contactFace P x ht hx hc⟩
  · rintro ⟨hx,hS,hcomp,hmax⟩
    exact Set.Subset.antisymm
      (hmax _ (contactFace_self_mem P x) (isConnected_contactFace P x).2
        (contactFace_subset_complement P x))
      (preconnected_subset_contactFace P x hS hx hcomp)

theorem contactFace_eq_of_mem (P : LinePacking 3 N) (x y : ContactFaceBase P)
    (hy : y.val ∈ contactFace P x) : contactFace P x = contactFace P y :=
  connectedComponentIn_eq hy

theorem disjoint_contactFaces_of_ne (P : LinePacking 3 N) (x y : ContactFaceBase P)
    (hne : contactFace P x ≠ contactFace P y) : Disjoint (contactFace P x) (contactFace P y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

theorem closure_contactFace_inter_complement (P : LinePacking 3 N) (x : ContactFaceBase P) :
    closure (contactFace P x) ∩ (sphereContactTrace P)ᶜ ⊆ contactFace P x := by
  rintro z ⟨hz,hcomp⟩
  let y : ContactFaceBase P := ⟨z,hcomp⟩
  obtain ⟨w,hyw,hxw⟩ := (mem_closure_iff.mp hz) (contactFace P y)
    (isOpen_contactFace P y) (contactFace_self_mem P y)
  have heq : contactFace P x = contactFace P y :=
    (connectedComponentIn_eq hxw).trans (connectedComponentIn_eq hyw).symm
  rw [heq]
  exact contactFace_self_mem P y

theorem frontier_contactFace_subset_trace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    frontier (contactFace P x) ⊆ sphereContactTrace P := by
  intro z hz
  by_contra hnot
  have hmem := closure_contactFace_inter_complement P x ⟨hz.1,hnot⟩
  exact hz.2 (by rwa [(isOpen_contactFace P x).interior_eq])

theorem isCompact_closure_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    IsCompact (closure (contactFace P x)) := by
  let : CompactSpace (UnitSphere (Space 3)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space 3) 1)
  exact isClosed_closure.isCompact

theorem isConnected_closure_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    IsConnected (closure (contactFace P x)) := (isConnected_contactFace P x).closure

theorem isolated_liftedPoint_in_face_interior (P : LinePacking 3 N) (u : LiftedVertex N)
    (hu : (liftedContactGraph P.val).IsIsolated u) :
    ∃ x : ContactFaceBase P, x.val = liftedSpherePoint P u ∧
      liftedSpherePoint P u ∈ interior (contactFace P x) := by
  let x : ContactFaceBase P := ⟨liftedSpherePoint P u,isolated_liftedPoint_not_mem_trace P u hu⟩
  refine ⟨x,rfl,?_⟩
  rw [(isOpen_contactFace P x).interior_eq]
  exact contactFace_self_mem P x

noncomputable def contactFaceBaseAntipode (P : LinePacking 3 N) (x : ContactFaceBase P) :
    ContactFaceBase P :=
  ⟨unitSphereAntipode x.val,fun h => x.property ((antipode_mem_sphereContactTrace_iff P x.val).mp h)⟩

theorem contactFaceBaseAntipode_involutive (P : LinePacking 3 N) :
    Function.Involutive (contactFaceBaseAntipode P) := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact neg_neg x.val.val

theorem antipode_image_contactComplement (P : LinePacking 3 N) :
    unitSphereAntipode '' (sphereContactTrace P)ᶜ = (sphereContactTrace P)ᶜ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ h
    exact hy ((antipode_mem_sphereContactTrace_iff P y).mp h)
  · intro hx
    refine ⟨unitSphereAntipode x,fun h => hx ((antipode_mem_sphereContactTrace_iff P x).mp h),?_⟩
    apply Subtype.ext
    exact neg_neg x.val

theorem antipode_image_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    unitSphereAntipode '' contactFace P x = contactFace P (contactFaceBaseAntipode P x) := by
  have h := (unitSphereAntipode (E := Space 3)).image_connectedComponentIn x.property
  rw [antipode_image_contactComplement] at h
  exact h

end LinePackings
