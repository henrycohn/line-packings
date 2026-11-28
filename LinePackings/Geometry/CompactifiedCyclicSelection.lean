module

public import LinePackings.Geometry.Convex.PlanarCyclicSelection
public import LinePackings.Geometry.Contact.ContactCapCurves

/-! # The same selected planar polygon on the whole compactified sphere

The entire earlier selector, supporting data and marked planar model are
retained. The whole omitted cap fills the compactified exterior, while the
supplied planar coordinates and every original curve parameter are fixed.
-/

public section

namespace LinePackings

open scoped Pointwise

theorem exists_compactified_cyclic_contact_configuration {N : ℕ} (hN : 3 < N)
    {cap : ℝ} (hcap : cap < 1) (C : Set (Configuration 3 N)) (hC : IsCompact C)
    (hopen : IsOpen ((Subtype.val :
      {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration 3 N) ⁻¹' C))
    (hne : ({X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} \ C).Nonempty) :
    ∃ X : Configuration 3 N, ∃ hX : IsLinePacking X,
      coherence X ≤ cap ∧ X ∉ C ∧
      IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 N, (∀ i, ‖Y i‖ = 1) → Y ∉ C →
        coherence Y ≤ coherence X →
          ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        3 ≤ p.length ∧ p.length ≤ N ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle ∧
        Function.Injective (fun i : Fin p.length => (p.getVert i.val).1) ∧
        ∃ F : AddCircle ((2*p.length : ℕ) : ℝ) → UnitSphere (Space 3),
          Topology.IsClosedEmbedding F ∧
          (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam ⟨X,hX⟩ (antipodalCycleDart ⟨X,hX⟩ p i) t) ∧
          Set.range F = contactWalkArcUnion ⟨X,hX⟩ (antipodalDoubleWalk p) ∧
          (∀ z, F (z+((p.length : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ))) =
            unitSphereAntipode (F z)) ∧
          (∀ i : Fin (2*p.length), F ((i.val : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ)) =
            liftedSpherePoint ⟨X,hX⟩ ((antipodalDoubleWalk p).getVert i.val)) ∧
          (∀ v, liftedSpherePoint ⟨X,hX⟩ v ∈ Set.range F ↔
            ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) ∧
        ∃ G : AddCircle (p.length : ℝ) → SphereAntipodalQuotient (Space 3),
          Topology.IsClosedEmbedding G ∧
          (∀ x : ℝ, G (x : AddCircle (p.length : ℝ)) =
            sphereAntipodalMk (F (x : AddCircle ((2*p.length : ℕ) : ℝ)))) ∧
          (∀ i t, G (cyclicIntervalPoint i t) =
            sphereAntipodalMk (contactArcParam ⟨X,hX⟩ (contactWalkDart ⟨X,hX⟩ p i) t)) ∧
          Set.range G = sphereAntipodalMk '' contactWalkArcUnion ⟨X,hX⟩ (antipodalDoubleWalk p) ∧
          (∀ i : Fin p.length, G ((i.val : ℝ) : AddCircle (p.length : ℝ)) =
            sphereAntipodalMk (liftedSpherePoint ⟨X,hX⟩ (p.getVert i.val))) ∧
          (∀ v, sphereAntipodalMk (liftedSpherePoint ⟨X,hX⟩ v) ∈ Set.range G ↔
            ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) ∧
          ∃ F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets ⟨X,hX⟩},
            segment ℝ (liftedPoint X u) (liftedPoint X (p.getVert 1)) ⊆ F₀.val ∧
            ∃ f : Space 3 →L[ℝ] ℝ, ∃ v : Space 3,
              f ≠ 0 ∧ (∀ x ∈ contactCoreHull ⟨X,hX⟩, f x ≤ 1) ∧
              F₀.val = {x ∈ contactCoreHull ⟨X,hX⟩ | f x = 1} ∧ 1 < f v ∧
              ∃ a : {D : Set (Space 3) // D ∈ contactCoreFacets ⟨X,hX⟩} → Space 3 →L[ℝ] ℝ,
                (∀ D, a D ≠ 0 ∧ (∀ x ∈ contactCoreHull ⟨X,hX⟩, a D x ≤ 1) ∧
                  D.val = {x ∈ contactCoreHull ⟨X,hX⟩ | a D x = 1}) ∧
                contactCoreHull ⟨X,hX⟩ = {x | ∀ D, a D x ≤ 1} ∧
                (∀ D, a ⟨-D.val,contactCoreFacet_neg ⟨X,hX⟩ D.property⟩ = -a D) ∧ a F₀ = f ∧
                let s := ((contactCorePoints_finite ⟨X,hX⟩).subset
                  (Set.inter_subset_left (t := F₀.val))).toFinset
                let u := s.centroid ℝ id
                u ∈ F₀.val ∧ f u = 1 ∧ (∀ D, D ≠ F₀ → a D u < 1) ∧
                ∃ M : ℝ, (∀ D, D ≠ F₀ → a D u ≤ M) ∧
                  (∃ D, D ≠ F₀ ∧ a D u = M) ∧ M < 1 ∧ v = (1+(1-M)/2) • u ∧
                  (∀ D, D ≠ F₀ → a D v < 1) ∧
              ∃ (φ : ℂ →ᵃⁱ[ℝ] Space 3) (r : ℝ) (K : Set ℂ),
                0 < r ∧ K.Finite ∧ 3 ≤ K.ncard ∧ (∀ z ∈ K, ‖z‖ = r) ∧
                Set.range φ = (affineSpan ℝ F₀.val : Set (Space 3)) ∧
                φ '' K = contactCorePoints ⟨X,hX⟩ ∩ F₀.val ∧ φ '' convexHull ℝ K = F₀.val ∧
                ∃ J : contactFacetPatch ⟨X,hX⟩ F₀ ≃ₜ convexHull ℝ K,
                  (∀ x, φ (J x).val = v+((f v-1)/(f v-f x.val)) • (x.val-v)) ∧
                  (∀ x : contactFacetPatch ⟨X,hX⟩ F₀, x.val ∈ F₀.val → φ (J x).val = x.val) ∧
                ∃ Q : AddCircle ((2*p.length : ℕ) : ℝ) → contactFacetPatch ⟨X,hX⟩ F₀,
                  Topology.IsClosedEmbedding Q ∧
                  (∀ i t, (Q (cyclicIntervalPoint i t)).val =
                    contactChordParam ⟨X,hX⟩ (antipodalCycleDart ⟨X,hX⟩ p i) t) ∧
                  (∀ z, NormedSpace.normalize (Q z).val = (F z).val) ∧
                ∃ c : AddCircle ((2*p.length : ℕ) : ℝ) → ℂ,
                  Topology.IsClosedEmbedding c ∧ (∀ z, c z = (J (Q z)).val) ∧
                  Set.range c ⊆ convexHull ℝ K ∧
                  (∀ i t, φ (c (cyclicIntervalPoint i t)) =
                    v+((f v-1)/(f v-f (contactChordParam ⟨X,hX⟩ (antipodalCycleDart ⟨X,hX⟩ p i) t))) •
                      (contactChordParam ⟨X,hX⟩ (antipodalCycleDart ⟨X,hX⟩ p i) t-v)) ∧
                  (∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
                    segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate (2*p.length) i) 0))) ∧
                  ∃ H : F₀.val ≃ₜ convexHull ℝ K,
                    (∀ y, φ (H y).val = y.val) ∧
                  ∃ R : convexHull ℝ K → OnePoint ℂ,
                    Topology.IsClosedEmbedding R ∧
                    Set.range R = ((↑) '' interior (convexHull ℝ K))ᶜ ∧
                    R '' {z : convexHull ℝ K | z.val ∈ interior (convexHull ℝ K)} = ((↑) '' convexHull ℝ K)ᶜ ∧
                    (∀ z : convexHull ℝ K, z.val ∈ frontier (convexHull ℝ K) → R z = (z.val : OnePoint ℂ)) ∧
                  ∃ E : {x : Space 3 // x ∈ frontier (contactCoreHull ⟨X,hX⟩)} ≃ₜ OnePoint ℂ,
                    (∀ x : contactFacetPatch ⟨X,hX⟩ F₀,
                      E ⟨x.val,contactFacetPatch_subset_frontier ⟨X,hX⟩ F₀ x.property⟩ = ((J x).val : OnePoint ℂ)) ∧
                    (∀ y : F₀.val, E ⟨y.val,contactCoreFacet_subset_frontier ⟨X,hX⟩ F₀.property y.property⟩ = R (H y)) ∧
                  ∃ T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ,
                    (∀ x, (T.symm (E x)).val = NormedSpace.normalize x.val) ∧
                    (∀ x : contactFacetPatch ⟨X,hX⟩ F₀,
                      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val) ∧
                  (∀ z, T (F z) = (c z : OnePoint ℂ)) ∧
                  T '' Set.range F = (↑) '' Set.range c := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  obtain ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq,
    hinj,F,hF,hFmark,hFrange,hFhalf,hFvertex,hFlabels,G,hG,hreal,hGmark,hGrange,hGvertex,hGlabels,
    F₀,hcapedge,f,v,hf,hfbound,hface,hv,a,ha,hKcore,hanti,haf,hu,hheight,hstrict,
    M,hMb,hMa,hMlt,hvformula,hother,φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,
    J,hJproj,hJfix,Q,hQ,hQmark,hQnorm,c,hcemb,hcformula,hcmem,hcmark,hcsegments⟩ :=
    exists_planar_cyclic_contact_configuration hN hcap C hC hopen hne
  have hpos : 0 < coherence X := coherence_pos_of_dimension_lt_card hN X hX.1
  obtain ⟨H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hT,hTpatch⟩ :=
    exists_contact_cap_extension ⟨X,hX⟩ hpos hstar F₀ φ K hK hcard r hnorm himage J hJfix
  have hcurve (z : AddCircle ((2*p.length : ℕ) : ℝ)) :
      T (F z) = (c z : OnePoint ℂ) := by
    have h := contact_cap_extension_curve ⟨X,hX⟩ hpos hstar F₀ J Subtype.val T hTpatch F Q hQnorm z
    rw [← hcformula z] at h
    exact h
  have hTinverse (x : {x : Space 3 // x ∈ frontier (contactCoreHull ⟨X,hX⟩)}) :
      (T.symm (E x)).val = NormedSpace.normalize x.val := by
    have h := congrArg T.symm (hT x)
    rw [T.symm_apply_apply] at h
    exact (congrArg Subtype.val h).symm
  have hTpatchInverse (x : contactFacetPatch ⟨X,hX⟩ F₀) :
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val := by
    rw [← hEB x]
    exact hTinverse _
  refine ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq,
    hinj,F,hF,hFmark,hFrange,hFhalf,hFvertex,hFlabels,G,hG,hreal,hGmark,hGrange,hGvertex,hGlabels,
    F₀,hcapedge,f,v,hf,hfbound,hface,hv,a,ha,hKcore,hanti,haf,hu,hheight,hstrict,
    M,hMb,hMa,hMlt,hvformula,hother,φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,
    J,hJproj,hJfix,Q,hQ,hQmark,hQnorm,c,hcemb,hcformula,hcmem,hcmark,hcsegments,
    H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hTinverse,hTpatchInverse,hcurve,?_⟩
  rw [← Set.range_comp,← Set.range_comp]
  exact congrArg Set.range (funext hcurve)

end LinePackings
