module

public import LinePackings.Geometry.Contact.ContactSchlegelRealization
public import LinePackings.Geometry.Contact.ContactCyclicChordMaps
public import LinePackings.Geometry.Contact.ContactFacetAffineCharts

/-! # A genuine straight planar polygon for the same complete marked sphere curve

The entire Schlegel patch is identified with one actual affine facet polygon
in the complex plane. The supplied sphere embedding is retained at every
point through its literal hull lift, with every original closed edge
parameter and every whole straight-edge image. Curve vertices need not lie
on the circle containing the selected facet's own generators.
-/

public section

namespace LinePackings

open scoped Pointwise

theorem exists_contact_planar_curve {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    ∃ f : Space 3 →L[ℝ] ℝ, ∃ v : Space 3,
      f ≠ 0 ∧ (∀ x ∈ contactCoreHull P, f x ≤ 1) ∧
      F₀.val = {x ∈ contactCoreHull P | f x = 1} ∧ 1 < f v ∧
      ∃ a : {D : Set (Space 3) // D ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ,
        (∀ D, a D ≠ 0 ∧ (∀ x ∈ contactCoreHull P, a D x ≤ 1) ∧
          D.val = {x ∈ contactCoreHull P | a D x = 1}) ∧
        contactCoreHull P = {x | ∀ D, a D x ≤ 1} ∧
        (∀ D, a ⟨-D.val,contactCoreFacet_neg P D.property⟩ = -a D) ∧ a F₀ = f ∧
        let s := ((contactCorePoints_finite P).subset
          (Set.inter_subset_left (t := F₀.val))).toFinset
        let u := s.centroid ℝ id
        u ∈ F₀.val ∧ f u = 1 ∧ (∀ D, D ≠ F₀ → a D u < 1) ∧
        ∃ M : ℝ, (∀ D, D ≠ F₀ → a D u ≤ M) ∧
          (∃ D, D ≠ F₀ ∧ a D u = M) ∧ M < 1 ∧ v = (1+(1-M)/2) • u ∧
          (∀ D, D ≠ F₀ → a D v < 1) ∧
      ∃ (φ : ℂ →ᵃⁱ[ℝ] Space 3) (r : ℝ) (K : Set ℂ),
        0 < r ∧ K.Finite ∧ 3 ≤ K.ncard ∧ (∀ z ∈ K, ‖z‖ = r) ∧
        Set.range φ = (affineSpan ℝ F₀.val : Set (Space 3)) ∧
        φ '' K = contactCorePoints P ∩ F₀.val ∧ φ '' convexHull ℝ K = F₀.val ∧
        ∃ J : contactFacetPatch P F₀ ≃ₜ convexHull ℝ K,
          (∀ x, φ (J x).val = v+((f v-1)/(f v-f x.val)) • (x.val-v)) ∧
          (∀ x : contactFacetPatch P F₀, x.val ∈ F₀.val → φ (J x).val = x.val) ∧
        ∃ Q : AddCircle (n : ℝ) → contactFacetPatch P F₀,
          Topology.IsClosedEmbedding Q ∧
          (∀ i t, (Q (cyclicIntervalPoint i t)).val = contactChordParam P (d i) t) ∧
          (∀ z, NormedSpace.normalize (Q z).val = (F z).val) ∧
        ∃ c : AddCircle (n : ℝ) → ℂ,
          Topology.IsClosedEmbedding c ∧ (∀ z, c z = (J (Q z)).val) ∧
          Set.range c ⊆ convexHull ℝ K ∧
          (∀ i t, φ (c (cyclicIntervalPoint i t)) =
            v+((f v-1)/(f v-f (contactChordParam P (d i) t))) • (contactChordParam P (d i) t-v)) ∧
          ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
            segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)) := by
  obtain ⟨a,ha,hKcore,hopp,hmodels⟩ := exists_contact_schlegel_realization P hc hstar
  obtain ⟨hu,hheight,hstrict,M,hMb,hMa,hMlt,hv,hother,_,_,_,_,_,e,hproj,_,hfix,hseg⟩ := hmodels F₀
  let u := (((contactCorePoints_finite P).subset
    (Set.inter_subset_left (t := F₀.val))).toFinset).centroid ℝ id
  let v := (1+(1-M)/2) • u
  obtain ⟨φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,H,_,hHinv⟩ :=
    exists_contactCoreFacet_affine_homeomorph P hc hstar F₀.property
  let J : contactFacetPatch P F₀ ≃ₜ convexHull ℝ K := e.trans H.symm
  have hJproj (x : contactFacetPatch P F₀) :
      φ (J x).val = v+((a F₀ v-1)/(a F₀ v-a F₀ x.val)) • (x.val-v) :=
    (hHinv (e x)).trans (hproj x)
  have hJfix (x : contactFacetPatch P F₀) (hx : x.val ∈ F₀.val) : φ (J x).val = x.val :=
    (hHinv (e x)).trans (hfix x hx)
  obtain ⟨Q,hQ,hQmark,hQnorm⟩ := exists_contactCyclic_chord_embedding P hc hstar hn d F hF hmark F₀
  let c (z : AddCircle (n : ℝ)) : ℂ := (J (Q z)).val
  have hcemb : Topology.IsClosedEmbedding c :=
    (hK.isCompact_convexHull ℝ).isClosed.isClosedEmbedding_subtypeVal.comp
      (J.isClosedEmbedding.comp hQ)
  have hcmem : Set.range c ⊆ convexHull ℝ K := by
    rintro _ ⟨z,rfl⟩
    exact (J (Q z)).property
  have hcoord (z : AddCircle (n : ℝ)) : φ (c z) = (e (Q z)).val := hHinv (e (Q z))
  refine ⟨a F₀,v,(ha F₀).1,(ha F₀).2.1,(ha F₀).2.2,hv,
    a,ha,hKcore,hopp,rfl,hu,hheight,hstrict,M,hMb,hMa,hMlt,rfl,hother,
    φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,J,hJproj,hJfix,
    Q,hQ,(fun i t => congrArg Subtype.val (hQmark i t)),hQnorm,
    c,hcemb,fun _ => rfl,hcmem,?_,?_⟩
  · intro i t
    change φ (J (Q (cyclicIntervalPoint i t))).val = _
    rw [hQmark]
    exact hJproj _
  · intro i
    let D (t : unitInterval) : contactFacetPatch P F₀ :=
      ⟨contactChordParam P (d i) t,contactChordParam_mem_facetPatch P hc hstar F₀ (d i) t⟩
    have hD0 : (D 0).val = liftedPoint P.val (d i).fst := contactChordParam_zero P (d i)
    have hD1 : (D 1).val = liftedPoint P.val (d i).snd := contactChordParam_one P (d i)
    have hDseg : segment ℝ (D 0).val (D 1).val ⊆ contactFacetPatch P F₀ := by
      rw [hD0,hD1]
      exact contactChord_subset_facetPatch P hc hstar F₀ (d i)
    have hDrange : Set.range D = {z : contactFacetPatch P F₀ |
        z.val ∈ segment ℝ (D 0).val (D 1).val} := by
      ext z
      rw [hD0,hD1]
      constructor
      · rintro ⟨t,rfl⟩
        exact contactChordParam_mem P (d i) t
      · intro hz
        obtain ⟨t,ht⟩ := (range_contactChordParam P (d i)).symm ▸ hz
        exact ⟨t,Subtype.ext ht⟩
    have hpoint (t : unitInterval) : φ (c (cyclicIntervalPoint i t)) = (e (D t)).val := by
      rw [hcoord,hQmark]
    apply φ.injective.image_injective
    calc
      φ '' Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
          (fun z : contactFacetPatch P F₀ => (e z).val) '' Set.range D := by
        rw [← Set.range_comp,← Set.range_comp]
        exact congrArg Set.range (funext hpoint)
      _ = (fun z : contactFacetPatch P F₀ => (e z).val) ''
          {z | z.val ∈ segment ℝ (D 0).val (D 1).val} := by rw [hDrange]
      _ = segment ℝ (e (D 0)).val (e (D 1)).val := hseg (D 0) (D 1) hDseg
      _ = segment ℝ (φ (c (cyclicIntervalPoint i 0)))
          (φ (c (cyclicIntervalPoint (finRotate n i) 0))) := by
        rw [← hpoint 0,← hpoint 1,cyclicIntervalPoint_seam]
      _ = φ '' segment ℝ (c (cyclicIntervalPoint i 0))
          (c (cyclicIntervalPoint (finRotate n i) 0)) := (image_segment ℝ φ.toAffineMap _ _).symm

end LinePackings
