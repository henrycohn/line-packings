module

public import LinePackings.Geometry.Contact.ContactFacetPoles
public import LinePackings.Geometry.Contact.ContactFacetPatches
public import LinePackings.Geometry.Convex.SchlegelHomeomorph
public import LinePackings.Geometry.Convex.SchlegelSegments
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # One actual Schlegel realization for every original contact-core facet

The packing produces all supports, the complete halfspace description, the
all-generator centroid, the explicit exterior pole and both inverse maps.
Every whole chord in the literal closed patch has its exact straight image.
The removed cap remains an entire facet interior, not a missing sphere point.
-/

public section

namespace LinePackings

open scoped Pointwise

theorem exists_contact_schlegel_realization {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    ∃ a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ,
      (∀ F, a F ≠ 0 ∧ (∀ x ∈ contactCoreHull P, a F x ≤ 1) ∧
        F.val = {x ∈ contactCoreHull P | a F x = 1}) ∧
      contactCoreHull P = {x | ∀ F, a F x ≤ 1} ∧
      (∀ F, a ⟨-F.val,contactCoreFacet_neg P F.property⟩ = -a F) ∧
      ∀ F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P},
      let s := ((contactCorePoints_finite P).subset
        (Set.inter_subset_left (t := F₀.val))).toFinset
      let u := s.centroid ℝ id
      u ∈ F₀.val ∧ a F₀ u = 1 ∧ (∀ F, F ≠ F₀ → a F u < 1) ∧
      ∃ M : ℝ, (∀ F, F ≠ F₀ → a F u ≤ M) ∧
        (∃ F, F ≠ F₀ ∧ a F u = M) ∧ M < 1 ∧
        let v := (1+(1-M)/2) • u
        1 < a F₀ v ∧ (∀ F, F ≠ F₀ → a F v < 1) ∧
        Module.finrank ℝ (affineSpan ℝ F₀.val).direction = 2 ∧
        (affineSpan ℝ F₀.val : Set (Space 3)) = {x | a F₀ x = 1} ∧
        ∃ m : F₀.val → ℝ, Continuous m ∧
          (∀ y, (a F₀ v-1)/(a F₀ v+1) ≤ m y ∧ 0 < m y ∧ m y ≤ 1 ∧
            (∀ F, F ≠ F₀ → a F (y.val-v)/(1-a F v) ≤ m y) ∧
            ∃ F, F ≠ F₀ ∧ a F (y.val-v)/(1-a F v) = m y) ∧
        ∃ e : contactFacetPatch P F₀ ≃ₜ F₀.val,
          (∀ x, (e x).val = v+((a F₀ v-1)/(a F₀ v-a F₀ x.val)) • (x.val-v)) ∧
          (∀ y, (e.symm y).val = v+(m y)⁻¹ • (y.val-v)) ∧
          (∀ x : contactFacetPatch P F₀, x.val ∈ F₀.val → (e x).val = x.val) ∧
          ∀ x y : contactFacetPatch P F₀,
            segment ℝ x.val y.val ⊆ contactFacetPatch P F₀ →
            (fun z : contactFacetPatch P F₀ => (e z).val) ''
                {z | z.val ∈ segment ℝ x.val y.val} = segment ℝ (e x).val (e y).val := by
  classical
  obtain ⟨a,ha,hK,hopp⟩ := exists_contactCoreFacet_halfspaces P hc hstar
  refine ⟨a,ha,hK,hopp,?_⟩
  intro F₀
  let I := {F : Set (Space 3) // F ∈ contactCoreFacets P}
  let : Fintype I := (contactCoreFacets_finite P).fintype
  let s := ((contactCorePoints_finite P).subset
    (Set.inter_subset_left (t := F₀.val))).toFinset
  let u := s.centroid ℝ id
  obtain ⟨hu,hheight,hstrict,M,hMb,hMa,hMlt,hv,hother⟩ :=
    exists_contactCoreFacet_centroid_pole P hc hstar a (fun F => (ha F).2) F₀
  let v := (1+(1-M)/2) • u
  have hplane : (affineSpan ℝ F₀.val : Set (Space 3)) = {x | a F₀ x = 1} :=
    affineSpan_contactCoreFacet_eq_height_one P hc hstar F₀.property (a F₀)
      (fun x hx => by rw [(ha F₀).2.2] at hx; exact hx.2)
  refine ⟨hu,hheight,hstrict,M,hMb,hMa,hMlt,hv,hother,
    finrank_direction_contactCoreFacet P hc hstar F₀.property,hplane,?_⟩
  let Fopp : I := ⟨-F₀.val,contactCoreFacet_neg P F₀.property⟩
  have hne : Fopp ≠ F₀ := by
    intro h
    exact contactCoreFacet_ne_neg P hc hstar F₀.property (congrArg Subtype.val h).symm
  obtain ⟨mRaw,hmRaw,hmSpec,eRaw,hprojRaw,hinvRaw⟩ :=
    exists_schlegel_homeomorph a F₀ v hv hother Fopp hne (hopp F₀)
  have hB : contactFacetPatch P F₀ =
      {x | (∀ F, a F x ≤ 1) ∧ ∃ F, F ≠ F₀ ∧ a F x = 1} := by
    rw [contactFacetPatch_eq_active_supports P a (fun F => (ha F).2.2) F₀,hK]
    rfl
  have hF : F₀.val = {y | (∀ F, a F y ≤ 1) ∧ a F₀ y = 1} := by
    rw [(ha F₀).2.2,hK]
    rfl
  let b := Homeomorph.setCongr hB
  let f := Homeomorph.setCongr hF
  let e : contactFacetPatch P F₀ ≃ₜ F₀.val := b.trans (eRaw.trans f.symm)
  let m : F₀.val → ℝ := mRaw ∘ f
  have hproj (x : contactFacetPatch P F₀) :
      (e x).val = v+((a F₀ v-1)/(a F₀ v-a F₀ x.val)) • (x.val-v) := hprojRaw (b x)
  have hinv (y : F₀.val) : (e.symm y).val = v+(m y)⁻¹ • (y.val-v) := hinvRaw (f y)
  refine ⟨m,hmRaw.comp f.continuous,fun y => hmSpec (f y),e,hproj,hinv,?_,?_⟩
  · intro x hx
    have hh : a F₀ x.val = 1 := by rw [(ha F₀).2.2] at hx; exact hx.2
    rw [hproj]
    exact schlegel_projection_fixed (a F₀) v hv x.val hh
  · intro x y hseg
    have himage := schlegel_projection_image_segment (a F₀) v hv x.val y.val
      ((b x).property.1 F₀) ((b y).property.1 F₀)
    have hrestrict : (fun z : contactFacetPatch P F₀ => (e z).val) ''
        {z | z.val ∈ segment ℝ x.val y.val} =
        (fun z : Space 3 => v+((a F₀ v-1)/(a F₀ v-a F₀ z)) • (z-v)) ''
          segment ℝ x.val y.val := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val,hz,(hproj z).symm⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,hseg hz⟩,hz,hproj _⟩
    rw [hrestrict,himage,← hproj x,← hproj y]

end LinePackings
