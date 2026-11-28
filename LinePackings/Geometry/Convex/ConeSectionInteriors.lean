module

public import LinePackings.Geometry.Spherical.UnitSphere
public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # Ambient cone interiors and full sphere-relative interiors

Positive scaling preserves ambient cone interiors. Their nonzero points
normalize into the sphere interior; conversely a nonempty sphere interior
produces a nonempty ambient interior by open positive radial scaling.
-/

public section

namespace LinePackings

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smul_mem_interior_pointedCone (C : PointedCone ℝ E) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ∈ interior (C : Set E)) : t • x ∈ interior (C : Set E) := by
  let f : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  have hopen : IsOpen (f '' interior (C : Set E)) := f.isOpenMap _ isOpen_interior
  have hsub : f '' interior (C : Set E) ⊆ (C : Set E) := by
    rintro y ⟨z,hz,rfl⟩
    exact C.smul_mem ht.le (interior_subset hz)
  exact interior_maximal hsub hopen ⟨x,hx,rfl⟩

theorem normalize_mem_interior_pointedCone (C : PointedCone ℝ E)
    {x : E} (hx : x ∈ interior (C : Set E)) (hx0 : x ≠ 0) :
    NormedSpace.normalize x ∈ interior (C : Set E) := by
  exact smul_mem_interior_pointedCone C (inv_pos.mpr (norm_pos_iff.mpr hx0)) hx

theorem sphere_mem_interior_cone_section (C : PointedCone ℝ E) {z : UnitSphere E}
    (hz : z.val ∈ interior (C : Set E)) :
    z ∈ interior {w : UnitSphere E | w.val ∈ C} :=
  preimage_interior_subset_interior_preimage continuous_subtype_val hz

theorem mem_interior_pointedCone_of_sphere_interior (C : PointedCone ℝ E) {z : UnitSphere E}
    (hz : z ∈ interior {w : UnitSphere E | w.val ∈ C}) :
    z.val ∈ interior (C : Set E) := by
  let U := interior {z : UnitSphere E | z.val ∈ C}
  let W : Set E := Set.Ioi (0 : ℝ) • (U : Set E)
  have hW : IsOpen W := IsOpen.smul_sphere (by norm_num : (1 : ℝ) ≠ 0)
    isOpen_Ioi (by simp) isOpen_interior
  have hsub : W ⊆ (C : Set E) := by
    rintro x ⟨t,ht,y,⟨z,hz,rfl⟩,rfl⟩
    have hzC := interior_subset (s := {z : UnitSphere E | z.val ∈ C}) hz
    exact C.smul_mem ht.le hzC
  have hzW : z.val ∈ W := ⟨1,zero_lt_one,z.val,⟨z,hz,rfl⟩,one_smul ℝ z.val⟩
  exact interior_maximal hsub hW hzW

theorem interior_pointedCone_nonempty_of_sphere_interior (C : PointedCone ℝ E)
    (hne : (interior {z : UnitSphere E | z.val ∈ C}).Nonempty) :
    (interior (C : Set E)).Nonempty := by
  obtain ⟨z,hz⟩ := hne
  exact ⟨z.val,mem_interior_pointedCone_of_sphere_interior C hz⟩

theorem add_mem_interior_pointedCone (C : PointedCone ℝ E) {x y : E}
    (hx : x ∈ interior (C : Set E)) (hy : y ∈ C) : x+y ∈ interior (C : Set E) := by
  let f : E ≃ₜ E := Homeomorph.addRight y
  have hopen : IsOpen (f '' interior (C : Set E)) := f.isOpenMap _ isOpen_interior
  have hsub : f '' interior (C : Set E) ⊆ (C : Set E) := by
    rintro w ⟨z,hz,rfl⟩
    exact C.add_mem (interior_subset hz) hy
  exact interior_maximal hsub hopen ⟨x,hx,rfl⟩

theorem zero_not_mem_interior_pointedCone_of_nonneg (C : PointedCone ℝ E)
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (hpos : ∀ x ∈ C, 0 ≤ f x) :
    (0 : E) ∉ interior (C : Set E) := by
  intro hzero
  have hbad : (0 : ℝ) < 0 := supporting_height_pos (-f) (neg_ne_zero.mpr hf) hzero
    (fun x hx => neg_nonpos.mpr (hpos x hx))
  exact (lt_irrefl (0 : ℝ)) hbad

end LinePackings
