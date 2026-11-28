module

public import LinePackings.Geometry.SuppliedContactPlanarEdges
public import LinePackings.Geometry.Topology.CyclicPrefixArcs

/-! # Any supplied marked contact cycle and finite prefix in the same J,T plane

The supplied sphere cycle is retained at every point. Its literal hull lift
uses the original closed patch; applying the same J gives the whole straight
polygon. The finite prefix keeps every old piece and internal vertex clock.
No new Schlegel realization or sphere map is selected.
-/

public section

namespace LinePackings

theorem exists_supplied_contact_planar_cycle {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (φ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (f : Space 3 →L[ℝ] ℝ) (v : Space 3) (hv : 1 < f v)
    (hbound : ∀ x ∈ contactCoreHull P, f x ≤ 1)
    (hJ : ∀ x : contactFacetPatch P F₀,
      φ (J x).val = v+((f v-1)/(f v-f x.val)) • (x.val-v))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) :
    ∃ Q : AddCircle (n : ℝ) → contactFacetPatch P F₀,
      Topology.IsClosedEmbedding Q ∧
      (∀ i t, (Q (cyclicIntervalPoint i t)).val = contactChordParam P (d i) t) ∧
      (∀ x, NormedSpace.normalize (Q x).val = (F x).val) ∧
    ∃ c : AddCircle (n : ℝ) → ℂ, Topology.IsClosedEmbedding c ∧
      (∀ x, c x = (J (Q x)).val) ∧ Set.range c ⊆ C ∧
      (∀ x, T (F x) = (c x : OnePoint ℂ)) ∧
      (∀ i t, c (cyclicIntervalPoint i t) = contactPlanarEdgeParam P hc hstar F₀ C J (d i) t) ∧
      ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
        segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)) := by
  obtain ⟨Q,hQ,hQmark,hQnorm⟩ := exists_contactCyclic_chord_embedding P hc hstar hn d F hF hmark F₀
  let c (x : AddCircle (n : ℝ)) : ℂ := (J (Q x)).val
  have hcemb : Topology.IsClosedEmbedding c :=
    hC.isClosedEmbedding_subtypeVal.comp (J.isClosedEmbedding.comp hQ)
  have hcurve (x : AddCircle (n : ℝ)) : T (F x) = (c x : OnePoint ℂ) := by
    apply T.symm.injective
    rw [T.symm_apply_apply]
    apply Subtype.ext
    exact (hQnorm x).symm.trans (hT (Q x)).symm
  have hpoint (i : Fin n) (t : unitInterval) : c (cyclicIntervalPoint i t) =
      contactPlanarEdgeParam P hc hstar F₀ C J (d i) t := by
    change (J (Q (cyclicIntervalPoint i t))).val = _
    rw [hQmark]
    rfl
  refine ⟨Q,hQ,(fun i t => congrArg Subtype.val (hQmark i t)),hQnorm,c,hcemb,
    (fun _ => rfl),?_,hcurve,hpoint,?_⟩
  · rintro x ⟨z,rfl⟩
    exact (J (Q z)).property
  · intro i
    rw [show (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      contactPlanarEdgeParam P hc hstar F₀ C J (d i) from funext (hpoint i),
      range_contactPlanarEdgeParam P hc hstar F₀ C φ J f v hv hbound hJ]
    rw [← cyclicIntervalPoint_seam,hpoint i 0,hpoint i 1]

/-- Every nonempty proper finite prefix retains the whole supplied contact
parameters, including all internal joins, in the same planar chart. -/
theorem exists_supplied_contact_planar_prefix_arc {N n m : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hm : 0 < m) (hmn : m < n) (j : Fin n)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (φ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (f : Space 3 →L[ℝ] ℝ) (v : Space 3) (hv : 1 < f v)
    (hbound : ∀ x ∈ contactCoreHull P, f x ≤ 1)
    (hJ : ∀ x : contactFacetPatch P F₀,
      φ (J x).val = v+((f v-1)/(f v-f x.val)) • (x.val-v))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) :
    ∃ c : AddCircle (n : ℝ) → ℂ, Topology.IsClosedEmbedding c ∧ Set.range c ⊆ C ∧
      (∀ x, T (F x) = (c x : OnePoint ℂ)) ∧
      (∀ i t, c (cyclicIntervalPoint i t) = contactPlanarEdgeParam P hc hstar F₀ C J (d i) t) ∧
    ∃ A : unitInterval → ℂ, Topology.IsClosedEmbedding A ∧
      (∀ t, A t = cyclicPrefixArc c m j t) ∧
      A 0 = c (cyclicIntervalPoint j 0) ∧
      A 1 = c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) ∧
      Set.range A = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∧
      (∀ i : Fin m, ∀ t, A (arcIntervalPoint hm i t) =
        contactPlanarEdgeParam P hc hstar F₀ C J (d (finCycle j ⟨i.val,i.isLt.trans hmn⟩)) t) ∧
      (∀ i : Fin m, Set.range (fun t : unitInterval => A (arcIntervalPoint hm i t)) =
        segment ℝ (A (arcIntervalPoint hm i 0)) (A (arcIntervalPoint hm i 1))) ∧
      ∀ t : unitInterval,
        T (F ((((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) =
          (A t : OnePoint ℂ) := by
  obtain ⟨Q,hQ,hQmark,hQnorm,c,hcemb,hcformula,hcmem,hcurve,hpoint,hsegments⟩ :=
    exists_supplied_contact_planar_cycle P hc hstar (hm.trans hmn) F₀ C hC φ J f v hv hbound hJ T hT d F hF hmark
  refine ⟨c,hcemb,hcmem,hcurve,hpoint,cyclicPrefixArc c m j,
    isClosedEmbedding_cyclicPrefixArc hm hmn c hcemb j,(fun _ => rfl),
    cyclicPrefixArc_zero c m j,cyclicPrefixArc_one c m j,
    range_cyclicPrefixArc hm c j,?_,cyclicPrefixArc_piece_straight hm hmn c hsegments j,?_⟩
  · intro i t
    rw [cyclicPrefixArc_piece hm hmn c j i t,hpoint]
  · intro t
    exact hcurve _

end LinePackings
