module

public import LinePackings.Geometry.Contact.ContactChordParameters
public import LinePackings.Geometry.Contact.ContactFacetPatches
public import LinePackings.Geometry.Topology.CyclicIntervalMaps
import Mathlib.Tactic.NormNum

/-! # The same marked sphere curve in the literal hull patch

The inverse of the actual whole-boundary normalization preserves every
original chord parameter. The complete interval cover places every curve
point in the patch of all facets other than the selected cap.
-/

public section

namespace LinePackings

theorem contactChordParam_mem_facetPatch {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (d : ContactDart P)
    (t : unitInterval) : contactChordParam P d t ∈ contactFacetPatch P F₀ :=
  contactChord_subset_facetPatch P hc hstar F₀ d (contactChordParam_mem P d t)

theorem exists_contactCyclic_chord_embedding {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    ∃ Q : AddCircle (n : ℝ) → contactFacetPatch P F₀,
      Topology.IsClosedEmbedding Q ∧
      (∀ i t, Q (cyclicIntervalPoint i t) =
        ⟨contactChordParam P (d i) t,contactChordParam_mem_facetPatch P hc hstar F₀ (d i) t⟩) ∧
      ∀ z, NormedSpace.normalize (Q z).val = (F z).val := by
  let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  let R := IsHomeomorph.homeomorph (contactCoreBoundaryProjection P hc hstar)
    (isHomeomorph_contactCoreBoundaryProjection P hc hstar)
  have hR (e : ContactDart P) (t : unitInterval) :
      R.symm (contactArcParam P e t) = ⟨contactChordParam P e t,contactChordParam_mem_frontier P e t⟩ := by
    apply R.injective
    rw [R.apply_symm_apply]
    exact (contactCoreBoundaryProjection_chord P hc hstar e t).symm
  have hpatch (z : AddCircle (n : ℝ)) : (R.symm (F z)).val ∈ contactFacetPatch P F₀ := by
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn z
    rw [hmark,hR]
    exact contactChordParam_mem_facetPatch P hc hstar F₀ (d i) t
  let Q (z : AddCircle (n : ℝ)) : contactFacetPatch P F₀ := ⟨(R.symm (F z)).val,hpatch z⟩
  have hQc : Continuous Q :=
    (continuous_subtype_val.comp (R.symm.continuous.comp hF.continuous)).subtype_mk _
  have hQi : Function.Injective Q := by
    intro z w h
    have hval := congrArg (fun x : contactFacetPatch P F₀ => x.val) h
    have heq : R.symm (F z) = R.symm (F w) := Subtype.ext hval
    exact hF.injective (R.symm.injective heq)
  refine ⟨Q,hQc.isClosedEmbedding hQi,?_,?_⟩
  · intro i t
    apply Subtype.ext
    change (R.symm (F (cyclicIntervalPoint i t))).val = contactChordParam P (d i) t
    rw [hmark,hR]
  · intro z
    exact congrArg Subtype.val (R.apply_symm_apply (F z))

end LinePackings
