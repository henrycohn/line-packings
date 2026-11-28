module

public import LinePackings.Geometry.Contact.ContactFaces
public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Algebra.Ring.Action.Pointwise.Set
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum

/-! # The contact-core complement is dense in the actual unit sphere

The finitely many endpoint spans overapproximate the arcs. Their ambient
complement is dense, and the open positive radial cone of a sphere-open set
transfers this density to the sphere. No ambient-density intersection
principle is assumed.
-/

@[expose] public section

namespace LinePackings

open scoped Pointwise

variable {N : ℕ}

noncomputable def contactDartSpan (P : LinePacking 3 N) (e : ContactDart P) :
    Submodule ℝ (Space 3) :=
  Submodule.span ℝ (Set.range (![liftedPoint P.val e.fst,liftedPoint P.val e.snd] : Fin 2 → Space 3))

theorem contactDartSpan_ne_top (P : LinePacking 3 N) (e : ContactDart P) :
    contactDartSpan P e ≠ ⊤ := by
  intro h
  have hd := finrank_le_of_span_eq_top h
  norm_num [Space,finrank_euclideanSpace] at hd

theorem isClosed_contactDartSpan (P : LinePacking 3 N) (e : ContactDart P) :
    IsClosed (contactDartSpan P e : Set (Space 3)) :=
  (contactDartSpan P e).isClosed_of_finiteDimensional

theorem isNowhereDense_contactDartSpan (P : LinePacking 3 N) (e : ContactDart P) :
    IsNowhereDense (contactDartSpan P e : Set (Space 3)) := by
  apply (isClosed_contactDartSpan P e).isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact contactDartSpan_ne_top P e ((contactDartSpan P e).eq_top_of_nonempty_interior' ⟨x,hx⟩)

noncomputable def contactSpanCover (P : LinePacking 3 N) : Set (Space 3) :=
  ⋃ e : ContactDart P, (contactDartSpan P e : Set (Space 3))

theorem contactTrace_subset_spanCover (P : LinePacking 3 N) : contactTrace P ⊆ contactSpanCover P := by
  intro x hx
  obtain ⟨e,_,a,b,_,_,heq⟩ := (mem_contactTrace P x).mp hx
  apply Set.mem_iUnion.mpr
  refine ⟨e,?_⟩
  rw [heq]
  exact (contactDartSpan P e).add_mem
    ((contactDartSpan P e).smul_mem a (Submodule.subset_span ⟨0,rfl⟩))
    ((contactDartSpan P e).smul_mem b (Submodule.subset_span ⟨1,rfl⟩))

theorem isClosed_contactSpanCover (P : LinePacking 3 N) : IsClosed (contactSpanCover P) := by
  classical
  exact isClosed_iUnion_of_finite (isClosed_contactDartSpan P)

theorem isNowhereDense_contactSpanCover (P : LinePacking 3 N) :
    IsNowhereDense (contactSpanCover P) := by
  classical
  exact IsNowhereDense.iUnion (isNowhereDense_contactDartSpan P)

theorem dense_compl_contactSpanCover (P : LinePacking 3 N) : Dense (contactSpanCover P)ᶜ :=
  (isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_contactSpanCover P,isNowhereDense_contactSpanCover P⟩).2

theorem dense_contactComplement (P : LinePacking 3 N) : Dense (sphereContactTrace P)ᶜ := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  let C : Set (Space 3) := Set.Ioi (0 : ℝ) • (V : Set (Space 3))
  have hC : IsOpen C := IsOpen.smul_sphere (by norm_num : (1 : ℝ) ≠ 0)
    isOpen_Ioi (by simp) hV
  have hCne : C.Nonempty := by
    obtain ⟨x,hx⟩ := hVne
    exact ⟨(1 : ℝ) • x.val,Set.smul_mem_smul (by norm_num) ⟨x,hx,rfl⟩⟩
  obtain ⟨z,hzC,hzout⟩ := (dense_compl_contactSpanCover P).inter_open_nonempty C hC hCne
  obtain ⟨r,hr,y,⟨x,hx,rfl⟩,rfl⟩ := hzC
  refine ⟨x,hx,?_⟩
  intro htrace
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp (contactTrace_subset_spanCover P htrace)
  exact hzout (Set.mem_iUnion.mpr ⟨e,(contactDartSpan P e).smul_mem r he⟩)

theorem interior_sphereContactTrace (P : LinePacking 3 N) :
    interior (sphereContactTrace P) = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (dense_contactComplement P)

theorem contactFaceBase_nonempty (P : LinePacking 3 N) : Nonempty (ContactFaceBase P) := by
  let : Nonempty (UnitSphere (Space 3)) := ⟨⟨vector3 1 0 0,by
    simpa only [mem_sphere_zero_iff_norm] using
      (norm_vector3_eq_one (by norm_num : (1 : ℝ)^2+0^2+0^2=1))⟩⟩
  obtain ⟨x,hx⟩ := (dense_contactComplement P).nonempty
  exact ⟨⟨x,hx⟩⟩

end LinePackings
