module

public import LinePackings.Geometry.ExchangedCyclicSelection
public import LinePackings.Geometry.Convex.ConvexRegionContainment
public import LinePackings.Geometry.SuppliedContactPlanarEdges

/-! # The same actual cut disk and whole contact graph in one straight patch

The entire exchanged selector is retained. Its actual bounded side is proved
inside the original convex cap, and every original contact edge receives its
literal complete straight parameter in the SAME supplied J,T coordinates.
No containment, straightening or cutting certificate is a new source input.
-/

public section

namespace LinePackings

open scoped OnePoint Pointwise

theorem exists_contained_straight_cyclic_contact_configuration {N : ℕ} (hN : 3 < N)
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
                  T '' Set.range F = (↑) '' Set.range c ∧
                  ∃ hnp : 0 < (2*p.length : ℕ),
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin (2*p.length : ℕ) => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ,
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = (Set.range c)ᶜ ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧ closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = Set.range c ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c} =>
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧ U ≠ V ∧
      ¬ Bornology.IsBounded V ∧
      (∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W)) ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x ∈ V, connectedComponentIn (Set.range c)ᶜ x = V) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c} => connectedComponentIn (Set.range c)ᶜ x.val) =
        {U,V} ∧
    ∃ B : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      B '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      B '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      (∀ x, (B (standardDiskBoundaryPoint ((2*p.length : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnp)) x)).val = c x) ∧
    ∃ S₁ S₂ : Set (UnitSphere (Space 3)),
      S₁ = T ⁻¹' ((↑) '' U) ∧ S₂ = (T ⁻¹' ((↑) '' closure U))ᶜ ∧
      T '' S₁ = (↑) '' U ∧ T '' S₂ = ((↑) '' closure U)ᶜ ∧
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' (T '' S₂) = V ∧
      IsOpen S₁ ∧ IsOpen S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = (Set.range F)ᶜ ∧ frontier S₁ = Set.range F ∧ frontier S₂ = Set.range F ∧
      IsCompact (closure S₁) ∧ IsCompact (closure S₂) ∧
      closure S₁ ∩ closure S₂ = Set.range F ∧ closure S₁ ∪ closure S₂ = Set.univ ∧
      interior (closure S₁) = S₁ ∧ interior (closure S₂) = S₂ ∧
      T.symm ∞ ∈ S₂ ∧ T.symm ∞ ∉ closure S₁ ∧
      IsConnected S₁ ∧ IsConnected S₂ ∧ S₁ ≠ S₂ ∧
      (∀ x ∈ S₁, connectedComponentIn (Set.range F)ᶜ x = S₁) ∧
      (∀ x ∈ S₂, connectedComponentIn (Set.range F)ᶜ x = S₂) ∧
      Set.range (fun x : {z : UnitSphere (Space 3) // z ∉ Set.range F} => connectedComponentIn (Set.range F)ᶜ x.val) =
        {S₁,S₂} ∧
      unitSphereAntipode '' S₁ = S₂ ∧ unitSphereAntipode '' S₂ = S₁ ∧
      unitSphereAntipode '' closure S₁ = closure S₂ ∧ unitSphereAntipode '' closure S₂ = closure S₁ ∧
    ∃ H₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S₁,
      (∀ z, (H₁ z).val = T.symm ((B z).val : OnePoint ℂ)) ∧
      H₁ '' {z | ‖z.val‖ < 1} = {z : closure S₁ | z.val ∈ S₁} ∧
      H₁ '' {z | ‖z.val‖ = 1} = {z : closure S₁ | z.val ∈ Set.range F} ∧
      (∀ x, (H₁ (standardDiskBoundaryPoint ((2*p.length : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnp)) x)).val = F x) ∧
    ∃ Kᵣ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∀ x, Kᵣ (standardDiskBoundaryPoint ((2*p.length : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnp)) x) =
        standardDiskBoundaryPoint ((2*p.length : ℕ) : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnp)) (x-((p.length : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ)))) ∧
      (∀ z, ‖(Kᵣ z).val‖ = ‖z.val‖) ∧
      Kᵣ '' {z | ‖z.val‖ < 1} = {z | ‖z.val‖ < 1} ∧
      Kᵣ '' {z | ‖z.val‖ = 1} = {z | ‖z.val‖ = 1} ∧
    ∃ H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S₂,
      (∀ z, (H₂ z).val = unitSphereAntipode (H₁ (Kᵣ z)).val) ∧
      H₂ '' {z | ‖z.val‖ < 1} = {z : closure S₂ | z.val ∈ S₂} ∧
      H₂ '' {z | ‖z.val‖ = 1} = {z : closure S₂ | z.val ∈ Set.range F} ∧
      (∀ x, (H₂ (standardDiskBoundaryPoint ((2*p.length : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnp)) x)).val = F x) ∧
      (∀ x : UnitSphere (Space 3), x ∉ Set.range F →
        (x ∈ S₁ ∧ unitSphereAntipode x ∉ S₁) ∨ (x ∉ S₁ ∧ unitSphereAntipode x ∈ S₁)) ∧
      (∀ x : ContactFaceBase ⟨X,hX⟩,
        (contactFace ⟨X,hX⟩ x ⊆ S₁ ∧ closure (contactFace ⟨X,hX⟩ x) ⊆ closure S₁) ∨
        (contactFace ⟨X,hX⟩ x ⊆ S₂ ∧ closure (contactFace ⟨X,hX⟩ x) ⊆ closure S₂)) ∧
      (∀ (x : ContactFaceBase ⟨X,hX⟩) (z : UnitSphere (Space 3)),
        ¬ (z ∈ closure (contactFace ⟨X,hX⟩ x) ∧ unitSphereAntipode z ∈ closure (contactFace ⟨X,hX⟩ x))) ∧
      closure U ⊆ convexHull ℝ K ∧ U ⊆ interior (convexHull ℝ K) ∧
      closure S₁ ⊆ T ⁻¹' ((↑) '' convexHull ℝ K) ∧
      S₁ ⊆ T ⁻¹' ((↑) '' interior (convexHull ℝ K)) ∧
    ∃ hcₑ : 0 < coherence X, ∃ hsₑ : StrictContactStars X,
      let A := contactPlanarEdgeParam ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J
      (∀ i t, A (antipodalCycleDart ⟨X,hX⟩ p i) t = c (cyclicIntervalPoint i t)) ∧
      ∀ e : ContactDart ⟨X,hX⟩,
        Topology.IsClosedEmbedding (A e) ∧
        (∀ t, T (contactArcParam ⟨X,hX⟩ e t) = (A e t : OnePoint ℂ)) ∧
        Set.range (A e) = segment ℝ (A e 0) (A e 1) ∧
        (∀ t, A e.symm t = A e (unitInterval.symm t)) ∧
        (∀ d s t, A e s = A d t ↔ contactArcParam ⟨X,hX⟩ e s = contactArcParam ⟨X,hX⟩ d t) ∧
        (∀ t, contactArcParam ⟨X,hX⟩ e t ∈ S₁ ↔ A e t ∈ U) ∧
        (∀ t, contactArcParam ⟨X,hX⟩ e t ∈ closure S₁ ↔ A e t ∈ closure U) ∧
        (sphereContactArc ⟨X,hX⟩ e ⊆ closure S₁ ↔ segment ℝ (A e 0) (A e 1) ⊆ closure U) := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  obtain ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq,
    hinj,F,hF,hFmark,hFrange,hFhalf,hFvertex,hFlabels,G,hG,hreal,hGmark,hGrange,hGvertex,hGlabels,
    F₀,hcapedge,f,v,hf,hfbound,hface,hv,a,ha,hKcore,hanti,haf,hu,hheight,hstrict,
    M,hMb,hMa,hMlt,hvformula,hother,φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,
    J,hJproj,hJfix,Q,hQ,hQmark,hQnorm,c,hcemb,hcformula,hcmem,hcmark,hcsegments,
    H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hTinverse,hTpatchInverse,hcurve,hTimage,hnp,
    d_α,d_hα,d_hgeneric,d_U,d_V,d_hUform,d_hVform,d_ho,d_he,d_hU,
    d_hV,d_hd,d_hu,d_hfU,d_hfV,d_hcompact,d_hcompU,d_hcompV,d_hinter,d_hunion,
    d_hintU,d_hintV,d_hconstant,d_hCU,d_hCV,d_hPU,d_hPV,d_hne,d_hVunbounded,d_hgerms,
    d_hcomponentU,d_hcomponentV,d_hcharacterization,d_hcomponentRange,d_B,d_hBopen,d_hBsphere,d_hBclock,d_S₁,d_S₂,
    d_hS₁def,d_hS₂def,d_hT₁,d_hT₂,d_hfinite,d_hS₁open,d_hS₂open,d_hS₁ne,d_hS₂ne,d_hSdis,
    d_hScover,d_hfS₁,d_hfS₂,d_hScompact₁,d_hScompact₂,d_hSinter,d_hSunion,d_hSint₁,d_hSint₂,d_hpoleIn,
    d_hpoleOut,d_hSC₁,d_hSC₂,d_hSneq,d_hScomponent₁,d_hScomponent₂,d_hScomponentRange,d_hA₁,d_hA₂,d_hAcl₁,
    d_hAcl₂,d_H₁,d_hH₁value,d_hH₁open,d_hH₁sphere,d_hH₁clock,d_K,d_hK,d_hKnorm,d_hKopen,
    d_hKsphere,d_H₂,d_hH₂value,d_hH₂open,d_hH₂sphere,d_hH₂clock,d_hplace,hfaces,hfaceNoAnt⟩ := exists_exchanged_cyclic_contact_configuration hN hcap C hC hopen hne
  have hCcap : IsClosed (convexHull ℝ K) := (hK.isCompact_convexHull ℝ).isClosed
  have hclU : closure d_U ⊆ convexHull ℝ K := closure_bounded_region_subset_closed_convex
    (Set.range_nonempty c) d_hu d_hd (d_hcompact.isBounded.subset subset_closure) d_hcomponentU
    hCcap (convex_convexHull ℝ K) hcmem
  have hUin : d_U ⊆ interior (convexHull ℝ K) := interior_maximal (subset_closure.trans hclU) d_ho
  have hclS : closure d_S₁ = T ⁻¹' ((↑) '' closure d_U) := by
    rw [d_hS₁def,closure_pullback_finite_image_eq T d_U d_hcompact]
  have hclSCap : closure d_S₁ ⊆ T ⁻¹' ((↑) '' convexHull ℝ K) := by
    rw [hclS]
    exact Set.preimage_mono (Set.image_mono hclU)
  have hSCap : d_S₁ ⊆ T ⁻¹' ((↑) '' interior (convexHull ℝ K)) := by
    rw [d_hS₁def]
    exact Set.preimage_mono (Set.image_mono hUin)
  have hcₑ : 0 < coherence X := coherence_pos_of_dimension_lt_card hN X hX.1
  let hsₑ : StrictContactStars X := hstar
  let A := contactPlanarEdgeParam ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J
  have hpoint := supplied_sphereMap_contactPlanarEdgeParam ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse
  have hEdgeRange := range_contactPlanarEdgeParam ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) φ J f v hv hfbound hJproj
  have hboundary (i : Fin (2*p.length : ℕ)) (t : unitInterval) : A (antipodalCycleDart ⟨X,hX⟩ p i) t = c (cyclicIntervalPoint i t) := by
    apply OnePoint.coe_injective
    exact (hpoint _ _).symm.trans ((congrArg T (hFmark i t).symm).trans (hcurve _))
  have hopenMem (e : ContactDart ⟨X,hX⟩) (t : unitInterval) :
      contactArcParam ⟨X,hX⟩ e t ∈ d_S₁ ↔ A e t ∈ d_U := by
    rw [d_hS₁def]
    exact contactPlanarEdgeParam_mem_pullback_iff ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse d_U e t
  have hclosedMem (e : ContactDart ⟨X,hX⟩) (t : unitInterval) :
      contactArcParam ⟨X,hX⟩ e t ∈ closure d_S₁ ↔ A e t ∈ closure d_U := by
    rw [hclS]
    exact contactPlanarEdgeParam_mem_pullback_iff ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse (closure d_U) e t
  refine ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq,
    hinj,F,hF,hFmark,hFrange,hFhalf,hFvertex,hFlabels,G,hG,hreal,hGmark,hGrange,hGvertex,hGlabels,
    F₀,hcapedge,f,v,hf,hfbound,hface,hv,a,ha,hKcore,hanti,haf,hu,hheight,hstrict,
    M,hMb,hMa,hMlt,hvformula,hother,φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,
    J,hJproj,hJfix,Q,hQ,hQmark,hQnorm,c,hcemb,hcformula,hcmem,hcmark,hcsegments,
    H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hTinverse,hTpatchInverse,hcurve,hTimage,hnp,
    d_α,d_hα,d_hgeneric,d_U,d_V,d_hUform,d_hVform,d_ho,d_he,d_hU,
    d_hV,d_hd,d_hu,d_hfU,d_hfV,d_hcompact,d_hcompU,d_hcompV,d_hinter,d_hunion,
    d_hintU,d_hintV,d_hconstant,d_hCU,d_hCV,d_hPU,d_hPV,d_hne,d_hVunbounded,d_hgerms,
    d_hcomponentU,d_hcomponentV,d_hcharacterization,d_hcomponentRange,d_B,d_hBopen,d_hBsphere,d_hBclock,d_S₁,d_S₂,
    d_hS₁def,d_hS₂def,d_hT₁,d_hT₂,d_hfinite,d_hS₁open,d_hS₂open,d_hS₁ne,d_hS₂ne,d_hSdis,
    d_hScover,d_hfS₁,d_hfS₂,d_hScompact₁,d_hScompact₂,d_hSinter,d_hSunion,d_hSint₁,d_hSint₂,d_hpoleIn,
    d_hpoleOut,d_hSC₁,d_hSC₂,d_hSneq,d_hScomponent₁,d_hScomponent₂,d_hScomponentRange,d_hA₁,d_hA₂,d_hAcl₁,
    d_hAcl₂,d_H₁,d_hH₁value,d_hH₁open,d_hH₁sphere,d_hH₁clock,d_K,d_hK,d_hKnorm,d_hKopen,
    d_hKsphere,d_H₂,d_hH₂value,d_hH₂open,d_hH₂sphere,d_hH₂clock,d_hplace,hfaces,hfaceNoAnt,hclU,hUin,hclSCap,hSCap,hcₑ,hsₑ,hboundary,?_⟩
  intro e
  refine ⟨isClosedEmbedding_contactPlanarEdgeParam ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse e,
    hpoint e,hEdgeRange e,contactPlanarEdgeParam_symm ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse e,
    (fun d s t => contactPlanarEdgeParam_eq_iff ⟨X,hX⟩ hcₑ hsₑ F₀ (convexHull ℝ K) J T hTpatchInverse e d s t),
    hopenMem e,hclosedMem e,?_⟩
  constructor
  · intro hedge z hz
    obtain ⟨t,rfl⟩ := (hEdgeRange e).symm ▸ hz
    exact (hclosedMem e t).mp (hedge (contactArcParam_mem ⟨X,hX⟩ e t))
  · intro hedge z hz
    obtain ⟨t,rfl⟩ := (range_contactArcParam ⟨X,hX⟩ e).symm ▸ hz
    exact (hclosedMem e t).mpr (hedge ((hEdgeRange e) ▸ Set.mem_range_self t))

end LinePackings
