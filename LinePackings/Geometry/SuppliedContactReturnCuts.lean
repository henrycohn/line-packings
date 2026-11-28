module

public import LinePackings.Geometry.OrderedContactFaceCuts

/-! # A whole actual cut at a supplied consecutive return of the original face

The original face clock is an input object and is never reselected. The
supplied prefix/return data are actual membership data used by the finite
peeling proof. Properness, both full disk systems, both dart families,
ordered root retention and the actual gap are CONSTRUCTED internally.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_supplied_contact_face_return_cut {N n : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ) (i0 : Fin n)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (x : ContactFaceBase P) (hx : x.val ∈ S)
    (he : sphereContactArc P (d i0) ⊆ frontier (contactFace P x))
    {L l : ℕ} (hL : 0 < L) (hl : 0 < l) (hlL : l < L)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hFrange : Set.range Fface = frontier (contactFace P x))
    (hfirst : f ⟨0,hL⟩ = d i0) (r : Fin L) (hnonwrap : r.val+l ≤ L)
    (hbefore : ∀ q, q < r.val → sphereContactArc P (f (((finRotate L)^q) ⟨0,hL⟩)) ⊆ Set.range Φ)
    (hstart : Fface (cyclicIntervalPoint r 0) ∈ Set.range Φ)
    (hend : Fface (cyclicIntervalPoint (((finRotate L)^l) r) 0) ∈ Set.range Φ)
    (hnohit : ∀ q, 0 < q → q < l → Fface (cyclicIntervalPoint (((finRotate L)^q) r) 0) ∉ Set.range Φ)
    (hoffEdges : ∀ q, q < l → ¬ sphereContactArc P (f (((finRotate L)^q) r)) ⊆ Set.range Φ) :
    (contactFace P x ⊆ S ∧ closure (contactFace P x) ⊆ closure S) ∧
    ∃ j k : Fin n,
    j ≠ k ∧
    ∃ a : unitInterval → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding a ∧
    (∀ t, a t = cyclicPrefixArc Fface l r t) ∧
    a 0 = Φ (cyclicIntervalPoint j 0) ∧
    a 1 = Φ (cyclicIntervalPoint k 0) ∧
    Set.range a ⊆ frontier (contactFace P x) ∧
    Set.range a ⊆ closure S ∧
    (∀ i : Fin l, ∀ t, a (arcIntervalPoint hl i t) = contactArcParam P
              (f (finCycle r ⟨i.val,i.isLt.trans hlL⟩)) t) ∧
    (∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ ∧ a t ∈ S)) ∧
    ∃ cface : AddCircle (L : ℝ) → ℂ,
    (Topology.IsClosedEmbedding cface ∧
    Set.range cface ⊆ C ∧
    (∀ y, T (Fface y) = (cface y : OnePoint ℂ)) ∧
    (∀ i t, cface (cyclicIntervalPoint i t) = contactPlanarEdgeParam P hc0 hstar F₀ C J (f i) t)) ∧
    ∃ A : unitInterval → ℂ,
    (Topology.IsClosedEmbedding A ∧
    (∀ t, A t = cyclicPrefixArc cface l r t) ∧
    A 0 = cface (cyclicIntervalPoint r 0) ∧
    A 1 = cface (((l : ℝ) : AddCircle (L : ℝ))+cyclicIntervalPoint r 0) ∧
    Set.range A = (fun y : ℝ => cface ((y : AddCircle (L : ℝ))+cyclicIntervalPoint r 0)) ''
            Set.Icc 0 (l : ℝ) ∧
    (∀ i : Fin l, ∀ t, A (arcIntervalPoint hl i t) = contactPlanarEdgeParam P hc0 hstar F₀ C J
            (f (finCycle r ⟨i.val,i.isLt.trans hlL⟩)) t) ∧
    (∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
            segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1))) ∧
    (∀ t, T (a t) = (A t : OnePoint ℂ)) ∧
    IsOpen U ∧
    U.Nonempty ∧
    IsConnected U ∧
    IsCompact (closure U) ∧
    frontier U = Set.range c ∧
    interior (closure U) = U ∧
    (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
    (∀ x, x ∉ Set.range c →
            (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
    (∀ t, t ≠ 0 → t ≠ 1 → A t ∈ U) ∧
    Set.range A ⊆ closure U) ∧
    ∃ Bparent : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
    (Bparent '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
    Bparent '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
    (∀ x, (Bparent (standardDiskBoundaryPoint (n : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x)) ∧
    ∃ m1 m2 : ℕ,
    (m1 = cyclicIndexDistance j k ∧
    m1+m2 = n ∧
    0 < m1 ∧
    0 < m2 ∧
    3 ≤ m1+l ∧
    3 ≤ m2+l) ∧
    ∃ c1 : AddCircle ((m1+l : ℕ) : ℝ) → ℂ,
    ∃ c2 : AddCircle ((m2+l : ℕ) : ℝ) → ℂ,
    (Topology.IsClosedEmbedding c1 ∧
    Topology.IsClosedEmbedding c2 ∧
    (∀ x ∈ Set.Icc 0 (m1 : ℝ), c1 (x : AddCircle ((m1+l : ℕ) : ℝ)) =
            c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
    (∀ x ∈ Set.Icc 0 (m2 : ℝ), c2 (x : AddCircle ((m2+l : ℕ) : ℝ)) =
            c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
    (∀ t : unitInterval,
            c1 (((m1 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m1+l : ℕ) : ℝ)) = A (unitInterval.symm t)) ∧
    (∀ t : unitInterval,
            c2 (((m2 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m2+l : ℕ) : ℝ)) = A t) ∧
    (∀ i : Fin l, ∀ t, c1 (cyclicIntervalPoint (⟨m1+i.val,by omega⟩ : Fin (m1+l)) t) =
            A (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
    (∀ i : Fin l, ∀ t, c2 (cyclicIntervalPoint (⟨m2+i.val,by omega⟩ : Fin (m2+l)) t) =
            A (arcIntervalPoint hl i t)) ∧
    (∀ i, Set.range (fun t : unitInterval => c1 (cyclicIntervalPoint i t)) =
            segment ℝ (c1 (cyclicIntervalPoint i 0)) (c1 (cyclicIntervalPoint (finRotate (m1+l) i) 0))) ∧
    (∀ i, Set.range (fun t : unitInterval => c2 (cyclicIntervalPoint i t)) =
            segment ℝ (c2 (cyclicIntervalPoint i 0)) (c2 (cyclicIntervalPoint (finRotate (m2+l) i) 0))) ∧
    Set.range c1 = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
            Set.Icc 0 (m1 : ℝ) ∪ Set.range A ∧
    Set.range c2 = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
            Set.Icc (m1 : ℝ) (n : ℝ) ∪ Set.range A ∧
    Set.range c1 ∩ Set.range c2 = Set.range A ∧
    Set.range c1 ∪ Set.range c2 = Set.range c ∪ Set.range A ∧
    Set.range A ∩ Set.range c = {c (cyclicIntervalPoint j 0),c (cyclicIntervalPoint k 0)} ∧
    (∀ t : unitInterval,
            c1 (((m1 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m1+l : ℕ) : ℝ)) =
              c2 (((m2 : ℝ)+(l : ℝ)*(unitInterval.symm t : ℝ) : ℝ) : AddCircle ((m2+l : ℕ) : ℝ))) ∧
    (∃ x ∈ Set.range c1 ∩ Set.range c, x ∉ Set.range A)) ∧
    ∃ U1 U2 : Set ℂ,
    (IsOpen U1 ∧
    IsOpen U2 ∧
    U1.Nonempty ∧
    U2.Nonempty ∧
    IsConnected U1 ∧
    IsConnected U2 ∧
    IsCompact (closure U1) ∧
    IsCompact (closure U2) ∧
    frontier U1 = Set.range c1 ∧
    frontier U2 = Set.range c2 ∧
    interior (closure U1) = U1 ∧
    interior (closure U2) = U2 ∧
    (∀ x ∈ U1, connectedComponentIn (Set.range c1)ᶜ x = U1) ∧
    (∀ x ∈ U2, connectedComponentIn (Set.range c2)ᶜ x = U2) ∧
    (∀ x, x ∉ Set.range c1 →
            (Bornology.IsBounded (connectedComponentIn (Set.range c1)ᶜ x) ↔ x ∈ U1)) ∧
    (∀ x, x ∉ Set.range c2 →
            (Bornology.IsBounded (connectedComponentIn (Set.range c2)ᶜ x) ↔ x ∈ U2)) ∧
    U1 ⊆ U ∧
    U2 ⊆ U ∧
    closure U1 ⊆ closure U ∧
    closure U2 ⊆ closure U ∧
    Disjoint U1 U2 ∧
    closure U1 ∩ closure U2 = Set.range A ∧
    closure U1 ∪ closure U2 = closure U ∧
    U1 ∪ U2 = U \ Set.range A ∧
    (∀ x ∈ U1, connectedComponentIn (U \ Set.range A) x = U1) ∧
    (∀ x ∈ U2, connectedComponentIn (U \ Set.range A) x = U2)) ∧
    ∃ B1 : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U1,
    (B1 '' {z | ‖z.val‖ < 1} = {z : closure U1 | z.val ∈ U1} ∧
    B1 '' {z | ‖z.val‖ = 1} = {z : closure U1 | z.val ∈ Set.range c1} ∧
    (∀ x, (B1 (standardDiskBoundaryPoint ((m1+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m1+l))) x)).val = c1 x) ∧
    (∀ t : unitInterval, (B1 (standardDiskBoundaryPoint ((m1+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m1+l)))
            (((m1 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m1+l : ℕ) : ℝ)))).val = A (unitInterval.symm t))) ∧
    ∃ B2 : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U2,
    (B2 '' {z | ‖z.val‖ < 1} = {z : closure U2 | z.val ∈ U2} ∧
    B2 '' {z | ‖z.val‖ = 1} = {z : closure U2 | z.val ∈ Set.range c2} ∧
    (∀ x, (B2 (standardDiskBoundaryPoint ((m2+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m2+l))) x)).val = c2 x) ∧
    (∀ t : unitInterval, (B2 (standardDiskBoundaryPoint ((m2+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m2+l)))
            (((m2 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m2+l : ℕ) : ℝ)))).val = A t)) ∧
    ∃ Phi1 : AddCircle ((m1+l : ℕ) : ℝ) → UnitSphere (Space 3),
    ∃ Phi2 : AddCircle ((m2+l : ℕ) : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Phi1 ∧
    Topology.IsClosedEmbedding Phi2 ∧
    (∀ x, Phi1 x = T.symm (c1 x : OnePoint ℂ)) ∧
    (∀ x, Phi2 x = T.symm (c2 x : OnePoint ℂ)) ∧
    (∀ x, T (Phi1 x) = (c1 x : OnePoint ℂ)) ∧
    (∀ x, T (Phi2 x) = (c2 x : OnePoint ℂ)) ∧
    (∀ x ∈ Set.Icc 0 (m1 : ℝ), Phi1 (x : AddCircle ((m1+l : ℕ) : ℝ)) =
            Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
    (∀ x ∈ Set.Icc 0 (m2 : ℝ), Phi2 (x : AddCircle ((m2+l : ℕ) : ℝ)) =
            Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
    (∀ t : unitInterval,
            Phi1 (((m1 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m1+l : ℕ) : ℝ)) = a (unitInterval.symm t)) ∧
    (∀ t : unitInterval,
            Phi2 (((m2 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m2+l : ℕ) : ℝ)) = a t) ∧
    (∀ i : Fin l, ∀ t, Phi1 (cyclicIntervalPoint (⟨m1+i.val,by omega⟩ : Fin (m1+l)) t) =
            a (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
    (∀ i : Fin l, ∀ t, Phi2 (cyclicIntervalPoint (⟨m2+i.val,by omega⟩ : Fin (m2+l)) t) =
            a (arcIntervalPoint hl i t)) ∧
    Set.range Phi1 ∩ Set.range Phi2 = Set.range a ∧
    Set.range Phi1 ∪ Set.range Phi2 = Set.range Φ ∪ Set.range a) ∧
    ∃ D1 D2 : Set (UnitSphere (Space 3)),
    (D1 = T ⁻¹' ((↑) '' U1) ∧
    D2 = T ⁻¹' ((↑) '' U2) ∧
    IsOpen D1 ∧
    IsOpen D2 ∧
    IsConnected D1 ∧
    IsConnected D2 ∧
    IsCompact (closure D1) ∧
    IsCompact (closure D2) ∧
    frontier D1 = Set.range Phi1 ∧
    frontier D2 = Set.range Phi2 ∧
    interior (closure D1) = D1 ∧
    interior (closure D2) = D2 ∧
    D1 ⊆ S ∧
    D2 ⊆ S ∧
    closure D1 ⊆ closure S ∧
    closure D2 ⊆ closure S ∧
    Disjoint D1 D2 ∧
    closure D1 ∩ closure D2 = Set.range a ∧
    closure D1 ∪ closure D2 = closure S ∧
    D1 ∪ D2 = S \ Set.range a ∧
    (∀ x ∈ D1, connectedComponentIn (S \ Set.range a) x = D1) ∧
    (∀ x ∈ D2, connectedComponentIn (S \ Set.range a) x = D2)) ∧
    ∃ H1 : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure D1,
    ((∀ z, (H1 z).val = T.symm ((B1 z).val : OnePoint ℂ)) ∧
    H1 '' {z | ‖z.val‖ < 1} = {z : closure D1 | z.val ∈ D1} ∧
    H1 '' {z | ‖z.val‖ = 1} = {z : closure D1 | z.val ∈ Set.range Phi1} ∧
    (∀ x, (H1 (standardDiskBoundaryPoint ((m1+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m1+l))) x)).val = Phi1 x) ∧
    (∀ t : unitInterval, (H1 (standardDiskBoundaryPoint ((m1+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m1+l)))
            (((m1 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m1+l : ℕ) : ℝ)))).val = a (unitInterval.symm t)) ∧
    T.symm ∞ ∉ closure D1) ∧
    ∃ H2 : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure D2,
    ((∀ z, (H2 z).val = T.symm ((B2 z).val : OnePoint ℂ)) ∧
    H2 '' {z | ‖z.val‖ < 1} = {z : closure D2 | z.val ∈ D2} ∧
    H2 '' {z | ‖z.val‖ = 1} = {z : closure D2 | z.val ∈ Set.range Phi2} ∧
    (∀ x, (H2 (standardDiskBoundaryPoint ((m2+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m2+l))) x)).val = Phi2 x) ∧
    (∀ t : unitInterval, (H2 (standardDiskBoundaryPoint ((m2+l : ℕ) : ℝ)
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m2+l)))
            (((m2 : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m2+l : ℕ) : ℝ)))).val = a t) ∧
    T.symm ∞ ∉ closure D2) ∧
    ∃ g1 : Fin (m1+l) → ContactDart P,
    ∃ g2 : Fin (m2+l) → ContactDart P,
    (∀ i (_hi : i.val < m1), g1 i = d (((finRotate n)^i.val) j)) ∧
    (∀ i : Fin l, g1 ⟨m1+i.val,by omega⟩ = (f (finCycle r ⟨i.rev.val,i.rev.isLt.trans hlL⟩)).symm) ∧
    (∀ i (_hi : i.val < m2), g2 i = d (((finRotate n)^i.val) k)) ∧
    (∀ i : Fin l, g2 ⟨m2+i.val,by omega⟩ = f (finCycle r ⟨i.val,i.isLt.trans hlL⟩)) ∧
    (∀ i t, Phi1 (cyclicIntervalPoint i t) = contactArcParam P (g1 i) t) ∧
    (∀ i t, Phi2 (cyclicIntervalPoint i t) = contactArcParam P (g2 i) t) ∧
    (∀ i, (g1 i).snd = (g1 (finRotate (m1+l) i)).fst) ∧
    (∀ i, (g2 i).snd = (g2 (finRotate (m2+l) i)).fst) ∧
    Function.Injective (fun i => (g1 i).fst) ∧
    Function.Injective (fun i => (g2 i).fst) ∧
    Set.range Phi1 = ⋃ i, sphereContactArc P (g1 i) ∧
    Set.range Phi2 = ⋃ i, sphereContactArc P (g2 i) ∧
    (∀ z : LiftedVertex N, liftedSpherePoint P z ∈ Set.range Phi1 ↔ ∃ i, (g1 i).fst = z) ∧
    (∀ z : LiftedVertex N, liftedSpherePoint P z ∈ Set.range Phi2 ↔ ∃ i, (g2 i).fst = z) ∧
    sphereContactArc P (f r) ⊆ Set.range a ∧
    (¬ sphereContactArc P (f r) ⊆ frontier S) ∧
    ((
        (contactFace P x ⊆ D1 ∧ closure (contactFace P x) ⊆ closure D1 ∧
          Disjoint (closure D2) (contactFace P x) ∧ Disjoint D2 (closure (contactFace P x)) ∧
          closure D2 ∩ closure (contactFace P x) = Set.range a ∧
          (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
            sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D1) ∧
          {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
            {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D1}.ncard) ∨
        (contactFace P x ⊆ D2 ∧ closure (contactFace P x) ⊆ closure D2 ∧
          Disjoint (closure D1) (contactFace P x) ∧ Disjoint D1 (closure (contactFace P x)) ∧
          closure D1 ∩ closure (contactFace P x) = Set.range a ∧
          (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
            sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D2) ∧
          {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
            {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D2}.ncard)
          ) ∧
    (r.val < n ∧ cyclicIndexDistance i0 j = r.val ∧
      (∀ q, q < r.val → f (((finRotate L)^q) ⟨0,hL⟩) = d (((finRotate n)^q) i0)) ∧
      ((r.val+l = L ∧ k = i0) ∨
        (r.val+l < L ∧ r.val < cyclicIndexDistance i0 k)) ∧
      (i0.val = 0 → j.val = r.val ∧ (k.val = 0 ∨ j.val < k.val))) ∧
    ∃ iRoot : Fin (m2+l),
      (iRoot.val = cyclicIndexDistance k i0 ∧ iRoot.val < m2 ∧ g2 iRoot = d i0) ∧
      (∀ t, Phi2 (cyclicIntervalPoint iRoot t) = contactArcParam P (d i0) t) ∧
      sphereContactArc P (d i0) ⊆ frontier D2 ∧
      (contactFace P x ⊆ D2 ∧ closure (contactFace P x) ⊆ closure D2 ∧
          Disjoint (closure D1) (contactFace P x) ∧ Disjoint D1 (closure (contactFace P x)) ∧
          closure D1 ∩ closure (contactFace P x) = Set.range a ∧
          (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
            sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D2) ∧
          {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
            {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D2}.ncard) ∧
      ∀ i : Fin n, 0 < cyclicIndexDistance j i → cyclicIndexDistance j i < m1 →
        liftedSpherePoint P (d i).fst ∉ closure (contactFace P x)) := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  let : Fact ((0 : ℝ) < (n : ℝ)) := ⟨Nat.cast_pos.mpr (by omega : 0 < n)⟩
  have hΦvalue : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦvalue]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  have htrace : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P (by omega : 0 < n) d Φ hmark
  obtain ⟨hfaceS,hclFaceS⟩ := contactFace_subset_open_boundary_region P S hoS hS.isPreconnected htrace x hx
  have hFcl : Set.range Fface ⊆ closure S := by
    rw [hFrange]
    exact frontier_subset_closure.trans hclFaceS
  let a := cyclicPrefixArc Fface l r
  obtain ⟨j,k,hjk,ha,ha0,ha1,hsubF,hacl,hpiece,hproper⟩ :=
    contact_first_return_arc_properties P (by omega : 0 < n) hl hlL d hhead Φ hmark f Fface hFface hFmark
      S hfS hFcl r hstart hend hnohit hoffEdges
  have hformula (t : unitInterval) : a t = cyclicPrefixArc Fface l r t := rfl
  have hafront : Set.range a ⊆ frontier (contactFace P x) := by rw [← hFrange]; exact hsubF
  have hrpos : 0 < r.val := by
    by_contra hnot
    have hr0 : r = (⟨0,hL⟩ : Fin L) := Fin.ext (by change r.val = 0; omega)
    have hOld : sphereContactArc P (f ⟨0,hL⟩) ⊆ Set.range Φ := by
      rw [hfirst]
      exact (sphereContactArc_subset_marked_curve_iff P (by omega : 0 < n) d Φ hmark (d i0)).mpr ⟨i0,Or.inl rfl⟩
    have h := hoffEdges 0 hl
    rw [pow_zero,Equiv.Perm.one_apply,hr0] at h
    exact h hOld
  obtain ⟨cface,hcface,hcfaceMem,hTFface,hcfacePiece,A,hA,hAformula,hA0,hA1,hArange,hApiece,hAseg,hAdiagram⟩ :=
    exists_supplied_contact_planar_prefix_arc P hc0 hstar hl hlL r F₀ C hC ψ J g0 w0 hheight hbound hJ T hTpatch f Fface hFface hFmark
  have hTA (t : unitInterval) : T (a t) = (A t : OnePoint ℂ) := by
    rw [hformula t]
    exact hAdiagram t
  obtain ⟨hoU,hUne,hUconn,hUcompact,hUfront,hUint,hUcomp,hUchar,hAinside,hAcl,Bparent,hBopen,hBsphere,hBclock,
    m1,m2,hmdist,hsum,hm1,hm2,hm1l,hm2l,c1,c2,hc1,hc2,hc1old,hc2old,hc1arc,hc2arc,hc1piece,hc2piece,hc1seg,hc2seg,
    hc1range,hc2range,hcInter,hcUnion,hAinter,hreverse,hwitness,U1,U2,ho1,ho2,hne1,hne2,hconn1,hconn2,hcompact1,hcompact2,
    hf1,hf2,hint1,hint2,hcomp1,hcomp2,hchar1,hchar2,hU1U,hU2U,hcl1U,hcl2U,hdisU,hclInterU,hclUnionU,hopenUnionU,hcutComp1,hcutComp2,
    B1,hB1open,hB1sphere,hB1clock,hB1arc,B2,hB2open,hB2sphere,hB2clock,hB2arc,
    Phi1,Phi2,hPhi1,hPhi2,hPhi1value,hPhi2value,hTPhi1,hTPhi2,hPhi1old,hPhi2old,hPhi1arc,hPhi2arc,hPhi1piece,hPhi2piece,
    hPhiInter,hPhiUnion,D1,D2,hD1def,hD2def,hD1open,hD2open,hD1conn,hD2conn,hD1compact,hD2compact,hD1front,hD2front,hD1int,hD2int,
    hD1S,hD2S,hclD1S,hclD2S,hDdis,hDinter,hDunion,hDopenUnion,hDcomp1,hDcomp2,
    H1,hH1value,hH1open,hH1sphere,hH1clock,hH1arc,hpole1,H2,hH2value,hH2open,hH2sphere,hH2clock,hH2arc,hpole2⟩ :=
    exists_spherical_clocked_arc_cut hn hl c hc hseg Φ T hTΦ U hUoff hUbounded hUcomponent
      S hSdef j k A a ha hTA ha0 ha1 hAseg (fun t ht0 ht1 => (hproper t ht0 ht1).2)
  let b1 (i : Fin l) : ContactDart P := (f (finCycle r ⟨i.rev.val,i.rev.isLt.trans hlL⟩)).symm
  let b2 (i : Fin l) : ContactDart P := f (finCycle r ⟨i.val,i.isLt.trans hlL⟩)
  have hclose1 (i : Fin l) (t : unitInterval) :
      Phi1 (cyclicIntervalPoint (⟨m1+i.val,by omega⟩ : Fin (m1+l)) t) = contactArcParam P (b1 i) t := by
    have hs := contactArcParam_symm P (f (finCycle r ⟨i.rev.val,i.rev.isLt.trans hlL⟩)) (unitInterval.symm t)
    rw [unitInterval.symm_symm] at hs
    exact (hPhi1piece i t).trans ((hpiece i.rev (unitInterval.symm t)).trans hs.symm)
  have hclose2 (i : Fin l) (t : unitInterval) :
      Phi2 (cyclicIntervalPoint (⟨m2+i.val,by omega⟩ : Fin (m2+l)) t) = contactArcParam P (b2 i) t :=
    (hPhi2piece i t).trans (hpiece i t)
  have hm1n : m1 < n := by omega
  have hm2n : m2 < n := by omega
  obtain ⟨g1,hg1old,hg1close,hg1mark,hg1head,hg1inj,hg1range,hg1vertices⟩ :=
    exists_contact_prefix_boundary_darts P hl hm1n d Φ hmark j b1 Phi1 hPhi1 hPhi1old hclose1
  obtain ⟨g2,hg2old,hg2close,hg2mark,hg2head,hg2inj,hg2range,hg2vertices⟩ :=
    exists_contact_prefix_boundary_darts P hl hm2n d Φ hmark k b2 Phi2 hPhi2 hPhi2old hclose2
  have hg1old' (i : Fin (m1+l)) (hi : i.val < m1) : g1 i = d (((finRotate n)^i.val) j) :=
    (hg1old i hi).trans (congrArg d (finCycle_eq_finRotate_pow j ⟨i.val,hi.trans hm1n⟩))
  have hg2old' (i : Fin (m2+l)) (hi : i.val < m2) : g2 i = d (((finRotate n)^i.val) k) :=
    (hg2old i hi).trans (congrArg d (finCycle_eq_finRotate_pow k ⟨i.val,hi.trans hm2n⟩))
  have hfirstArc : sphereContactArc P (f r) ⊆ Set.range a :=
    first_contact_edge_subset_prefix_image P hl hlL f r a hpiece
  have hfirstOld : ¬ sphereContactArc P (f r) ⊆ frontier S := by
    rw [hfS]
    simpa only [pow_zero,Equiv.Perm.one_apply] using hoffEdges 0 hl
  have hprogress := contactFace_arc_cut_progress P x S hoS hfaceS a hafront (f r) hfirstArc hfirstOld
    D1 D2 hD1open hD2open hD1S hD2S hDdis hDinter hDopenUnion hDcomp1 hDcomp2
  obtain ⟨hrn,hJr,hprefix,hreturn⟩ := contact_first_return_order P (by omega : 0 < n) hL hl
    d Φ hΦ hmark f Fface hFface hFmark i0 hfirst r hnonwrap hbefore
    a hformula j k ha0 ha1
  have hjpos : 0 < cyclicIndexDistance i0 j := by rw [hJr]; exact hrpos
  have horder : cyclicIndexDistance i0 k = 0 ∨ cyclicIndexDistance i0 j < cyclicIndexDistance i0 k := by
    rcases hreturn with ⟨_,hclose⟩ | ⟨_,hlater⟩
    · exact Or.inl (by rw [hclose,cyclicIndexDistance_self])
    · exact Or.inr (by rw [hJr]; exact hlater)
  have habsolute : i0.val = 0 → j.val = r.val ∧ (k.val = 0 ∨ j.val < k.val) := by
    intro hz
    have hi0 : i0 = (⟨0,by omega⟩ : Fin n) := Fin.ext hz
    have hJnat := hJr
    rw [hi0,cyclicIndexDistance_zero_left] at hJnat
    refine ⟨hJnat,?_⟩
    rcases hreturn with ⟨_,hclose⟩ | ⟨_,hlater⟩
    · exact Or.inl ((congrArg Fin.val hclose).trans hz)
    · rw [hi0,cyclicIndexDistance_zero_left] at hlater
      exact Or.inr (by rw [hJnat]; exact hlater)
  obtain ⟨iRoot,hRootData,hRootParameter,hRootRange⟩ := exists_contact_child_root_dart P d i0 j k hjpos horder
    hmdist hsum g2 hg2old' Phi2 hg2mark
  have hRootD2 : sphereContactArc P (d i0) ⊆ frontier D2 := by rw [hD2front]; exact hRootRange
  have hNotLeft := contact_cut_root_excludes_first_child P d Φ hmark i0 j k a ha0 ha1
    (fun t ht0 ht1 => (hproper t ht0 ht1).1) (contactFace P x) D1 D2
    (he.trans frontier_subset_closure) hRootD2 hDinter
  have hRight : (contactFace P x ⊆ D2 ∧ closure (contactFace P x) ⊆ closure D2 ∧
        Disjoint (closure D1) (contactFace P x) ∧ Disjoint D1 (closure (contactFace P x)) ∧
        closure D1 ∩ closure (contactFace P x) = Set.range a ∧
        (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
          sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D2) ∧
        {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
          {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D2}.ncard) := by
    rcases hprogress with hLeft | hRight
    · exact False.elim (hNotLeft hLeft.2.1)
    · exact hRight
  have hGapExclusion := cut_gap_old_interval_avoids_face_closure P d Φ hΦ hmark j k hmdist
    g1 hg1old' Phi1 hg1mark (contactFace P x) D1 hD1front a ha0 ha1
    (fun t ht0 ht1 => (hproper t ht0 ht1).1) hRight.2.2.2.2.1
  exact ⟨⟨hfaceS,hclFaceS⟩,j,
    k,
    hjk,
    a,
    ⟨ha, hformula, ha0, ha1, hafront, hacl, hpiece, hproper⟩,
    cface,
    ⟨hcface, hcfaceMem, hTFface, hcfacePiece⟩,
    A,
    ⟨hA, hAformula, hA0, hA1, hArange, hApiece, hAseg, hTA, hoU, hUne, hUconn, hUcompact, hUfront, hUint, hUcomp, hUchar, hAinside, hAcl⟩,
    Bparent,
    ⟨hBopen, hBsphere, hBclock⟩,
    m1,
    m2,
    ⟨hmdist, hsum, hm1, hm2, hm1l, hm2l⟩,
    c1,
    c2,
    ⟨hc1, hc2, hc1old, hc2old, hc1arc, hc2arc, hc1piece, hc2piece, hc1seg, hc2seg, hc1range, hc2range, hcInter, hcUnion, hAinter, hreverse, hwitness⟩,
    U1,
    U2,
    ⟨ho1, ho2, hne1, hne2, hconn1, hconn2, hcompact1, hcompact2, hf1, hf2, hint1, hint2, hcomp1, hcomp2, hchar1, hchar2, hU1U, hU2U, hcl1U, hcl2U, hdisU, hclInterU, hclUnionU, hopenUnionU, hcutComp1, hcutComp2⟩,
    B1,
    ⟨hB1open, hB1sphere, hB1clock, hB1arc⟩,
    B2,
    ⟨hB2open, hB2sphere, hB2clock, hB2arc⟩,
    Phi1,
    Phi2,
    ⟨hPhi1, hPhi2, hPhi1value, hPhi2value, hTPhi1, hTPhi2, hPhi1old, hPhi2old, hPhi1arc, hPhi2arc, hPhi1piece, hPhi2piece, hPhiInter, hPhiUnion⟩,
    D1,
    D2,
    ⟨hD1def, hD2def, hD1open, hD2open, hD1conn, hD2conn, hD1compact, hD2compact, hD1front, hD2front, hD1int, hD2int, hD1S, hD2S, hclD1S, hclD2S, hDdis, hDinter, hDunion, hDopenUnion, hDcomp1, hDcomp2⟩,
    H1,
    ⟨hH1value, hH1open, hH1sphere, hH1clock, hH1arc, hpole1⟩,
    H2,
    ⟨hH2value, hH2open, hH2sphere, hH2clock, hH2arc, hpole2⟩,
    g1,
    g2,
    hg1old',
    hg1close,
    hg2old',
    hg2close,
    hg1mark,
    hg2mark,
    hg1head,
    hg2head,
    hg1inj,
    hg2inj,
    hg1range,
    hg2range,
    hg1vertices,
    hg2vertices,
    hfirstArc,
    hfirstOld,
    ⟨hprogress,⟨hrn,hJr,hprefix,hreturn,habsolute⟩,iRoot,hRootData,hRootParameter,hRootD2,hRight,hGapExclusion⟩⟩

end LinePackings
