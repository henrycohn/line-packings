module

public import LinePackings.Geometry.Contact.ContactPeelingCorners
public import LinePackings.Census.CompleteContactDegrees
public import LinePackings.Geometry.Contact.LiftedContactDegreeEquality
public import LinePackings.Geometry.Contact.ContactFaceCutSaturation
public import LinePackings.Geometry.Spherical.ProjectiveFaceSaturation
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Contact.ContactArcAntipodes

/-! # Completed vertices have saturated corners and stored contact degrees

The first-appearance labels identify a nonempty star. The geometry of
vertices off the waiting-region boundaries forces every incident antipodal
face pair to be processed and every incident edge to be recorded. The
result applies to vertices used in the search.
-/

public section

namespace LinePackings

open scoped OnePoint Classical

theorem exists_contact_peeling_sealed_vertices_with_supplied_charts {N cycle : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ (2*cycle : ℕ))
    (d : Fin (2*cycle : ℕ) → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate (2*cycle : ℕ) i)).fst)
    (Φ : AddCircle ((2*cycle : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle ((2*cycle : ℕ) : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate (2*cycle : ℕ) i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (B₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hBopen : B₀ '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U})
    (hBsphere : B₀ '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c})
    (hBclock : ∀ y, (B₀ (standardDiskBoundaryPoint ((2*cycle : ℕ) : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < (2*cycle : ℕ)))) y)).val = c y)
    (H₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S)
    (hHvalue : ∀ z, (H₀ z).val = T.symm ((B₀ z).val : OnePoint ℂ))
    (hHopen : H₀ '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S})
    (hHsphere : H₀ '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ})
    (hHclock : ∀ y, (H₀ (standardDiskBoundaryPoint ((2*cycle : ℕ) : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < (2*cycle : ℕ)))) y)).val = Φ y)
    (hpole : T.symm ∞ ∉ closure S)
    (hhalf : ∀ y, Φ (y+((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ))) = unitSphereAntipode (Φ y))
    (hMinimum : ∀ v : LiftedVertex N, ∀ p : (liftedContactGraph P.val).Walk v (liftedAntipode v), cycle ≤ p.length)
 :
    ∃ M : ℕ, (0 < M ∧ M ≤ (Set.range (contactFace P)).ncard) ∧
    ∃ A : ℕ, ∃ root : Fin A,
    ∃ dn : Fin A → ℕ, ∃ hdn : ∀ i, 3 ≤ dn i,
    ∃ dd : ∀ i, Fin (dn i) → ContactDart P,
    ∃ dPhi : ∀ i, AddCircle (dn i : ℝ) → UnitSphere (Space 3),
    ∃ dc : ∀ i, AddCircle (dn i : ℝ) → ℂ,
    ∃ dU : Fin A → Set ℂ, ∃ dS : Fin A → Set (UnitSphere (Space 3)),
    ∃ dB : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dU i),
    ∃ dH : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dS i),
      (dn root = (2*cycle : ℕ) ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S ∧ HEq (dB root) B₀ ∧ HEq (dH root) H₀) ∧
      (∀ i,
        (∀ j, (dd i j).snd = (dd i (finRotate (dn i) j)).fst) ∧
        Function.Injective (fun j => (dd i j).fst) ∧
        Topology.IsClosedEmbedding (dPhi i) ∧
        (∀ j t, dPhi i (cyclicIntervalPoint j t) = contactArcParam P (dd i j) t) ∧
        Topology.IsClosedEmbedding (dc i) ∧
        (∀ j, Set.range (fun t : unitInterval => dc i (cyclicIntervalPoint j t)) =
          segment ℝ (dc i (cyclicIntervalPoint j 0)) (dc i (cyclicIntervalPoint (finRotate (dn i) j) 0))) ∧
        (∀ y, T (dPhi i y) = (dc i y : OnePoint ℂ)) ∧
        IsOpen (dU i) ∧ IsConnected (dU i) ∧ IsCompact (closure (dU i)) ∧
        frontier (dU i) = Set.range (dc i) ∧ interior (closure (dU i)) = dU i ∧
        (∀ y, y ∉ Set.range (dc i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (dc i))ᶜ y) ↔ y ∈ dU i)) ∧
        dU i ⊆ (Set.range (dc i))ᶜ ∧ Bornology.IsBounded (dU i) ∧
        (∀ y ∈ dU i, connectedComponentIn (Set.range (dc i))ᶜ y = dU i) ∧
        dS i = T ⁻¹' ((↑) '' dU i) ∧ IsOpen (dS i) ∧ IsConnected (dS i) ∧ frontier (dS i) = Set.range (dPhi i) ∧
        dB i '' {z | ‖z.val‖ < 1} = {z : closure (dU i) | z.val ∈ dU i} ∧
        dB i '' {z | ‖z.val‖ = 1} = {z : closure (dU i) | z.val ∈ Set.range (dc i)} ∧
        (∀ y, (dB i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dc i y) ∧
        (∀ z, (dH i z).val = T.symm ((dB i z).val : OnePoint ℂ)) ∧
        dH i '' {z | ‖z.val‖ < 1} = {z : closure (dS i) | z.val ∈ dS i} ∧
        dH i '' {z | ‖z.val‖ = 1} = {z : closure (dS i) | z.val ∈ Set.range (dPhi i)} ∧
        (∀ y, (dH i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dPhi i y) ∧
        T.symm ∞ ∉ closure (dS i)) ∧
      (∀ i, dS i ⊆ S ∧ closure (dS i) ⊆ closure S) ∧
    ∃ waiting : Fin (M+1) → List (Fin A),
    ∃ done : Fin (M+1) → List (ContactFaceBase P),
    ∃ paths : Fin M → List (LiftedVertex N),
      (waiting 0 = [root] ∧ done 0 = [] ∧ waiting (Fin.last M) = []) ∧
      (∀ t,
        (done t).length = t.val ∧ (done t |>.map (contactFace P)).Nodup ∧
        (waiting t |>.map dS).Pairwise Disjoint ∧
        (∀ x ∈ done t, contactFace P x ⊆ S) ∧
        (∀ x ∈ done t, ∀ i ∈ waiting t, Disjoint (contactFace P x) (dS i)) ∧
        (∀ z, z ∈ closure S ↔
          (∃ x ∈ done t, z ∈ closure (contactFace P x)) ∨ ∃ i ∈ waiting t, z ∈ closure (dS i)) ∧
        (∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
          (∃ x ∈ done t, z ∈ contactFace P x) ∨ ∃ i ∈ waiting t, z ∈ dS i ∧ z ∉ sphereContactTrace P) ∧
        (∀ z, (∃ i ∈ waiting t, z ∈ dS i) ↔ z ∈ S ∧ ∀ x ∈ done t, z ∉ closure (contactFace P x)) ∧
        (∀ i ∈ waiting t, ∀ z ∈ dS i,
          connectedComponentIn (S \ ⋃ x ∈ done t, closure (contactFace P x)) z = dS i) ∧
        ∀ w : LiftedVertex N,
          (w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, w ∈ contactFaceVertices P x) →
          ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
            w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ i, ∃ t, i ∈ waiting t) ∧
      (∀ x : ContactFaceBase P, x.val ∈ S ↔ ∃ y ∈ done (Fin.last M), contactFace P y = contactFace P x) ∧
      (∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
    ∃ x : ContactFaceBase P,
    (x.val ∈ (dS current) ∧
    contactFace P x ⊆ (dS current) ∧
    closure (contactFace P x) ⊆ closure (dS current) ∧
    sphereContactArc P ((dd current) (⟨0,by omega⟩ : Fin (dn current))) ⊆ frontier (contactFace P x)) ∧
    ∃ u : contactFaceVertices P x,
    u.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
    (p.IsCycle ∧
    p.snd.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).snd ∧
    3 ≤ p.length ∧
    p.length ≤ N ∧
    p.length = (contactFaceVertices P x).ncard) ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
    ((∀ i, v i = (p.getVert i.val).val) ∧
    Function.Injective v ∧
    Set.range v = contactFaceVertices P x ∧
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
    (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
            (liftedContactGraph P.val).Adj a b ↔ ∃ i,
              (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a))) ∧
    ∃ f : Fin p.length → ContactDart P,
    ((∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
    (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧
    f ⟨0,hL⟩ = ((dd current) (⟨0,by omega⟩ : Fin (dn current)))) ∧
    paths t = List.ofFn (fun i => (f i).fst) ∧
    ∃ Fface : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Fface ∧
    (∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
    Set.range Fface = frontier (contactFace P x) ∧
    (∀ i, Fface (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i))) ∧
    (∃ hFaceLength : 3 ≤ p.length, ∃ q, ∃ hq : 2 ≤ q, (q ≤ p.length ∧ q ≤ (dn current)) ∧
    ∃ s : Fin q → Fin p.length, ∃ v : Fin q → Fin (dn current),
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = (dPhi current) (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin p.length, Fface (cyclicIntervalPoint r 0) ∈ Set.range (dPhi current) ↔ ∃ i, s i = r) ∧
      (∀ j : Fin (dn current), (dPhi current) (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) p.length) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) (dn current)) ∧
      (∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
        (dPhi current) ((((Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle ((dn current) : ℝ))) ∧
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i.succ))
    ∃ k : ℕ,
    ∃ ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ)),
    ∃ m : Fin k → ℕ, ∃ hm : ∀ i, 3 ≤ m i,
    ∃ dg : ∀ i, Fin (m i) → ContactDart P,
    ∃ Φg : ∀ i, AddCircle (m i : ℝ) → UnitSphere (Space 3),
    ∃ cg : ∀ i, AddCircle (m i : ℝ) → ℂ,
    ∃ Ug : Fin k → Set ℂ,
    ∃ G : Fin k → Set (UnitSphere (Space 3)),
    ∃ Bg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Ug i),
    ∃ Hg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (G i),
    ∃ r : Fin k → Fin p.length, ∃ l : Fin k → ℕ,
    ∃ a : Fin k → unitInterval → UnitSphere (Space 3),
      (∀ i,
        (∀ j, (dg i j).snd = (dg i (finRotate (m i) j)).fst) ∧
        Function.Injective (fun j => (dg i j).fst) ∧
        Topology.IsClosedEmbedding (Φg i) ∧
        (∀ j t, Φg i (cyclicIntervalPoint j t) = contactArcParam P (dg i j) t) ∧
        Topology.IsClosedEmbedding (cg i) ∧
        (∀ j, Set.range (fun t : unitInterval => cg i (cyclicIntervalPoint j t)) =
          segment ℝ (cg i (cyclicIntervalPoint j 0)) (cg i (cyclicIntervalPoint (finRotate (m i) j) 0))) ∧
        (∀ y, T (Φg i y) = (cg i y : OnePoint ℂ)) ∧
        IsOpen (Ug i) ∧ IsConnected (Ug i) ∧ IsCompact (closure (Ug i)) ∧
        frontier (Ug i) = Set.range (cg i) ∧ interior (closure (Ug i)) = Ug i ∧
        (∀ y, y ∉ Set.range (cg i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (cg i))ᶜ y) ↔ y ∈ Ug i)) ∧
        Ug i ⊆ (Set.range (cg i))ᶜ ∧ Bornology.IsBounded (Ug i) ∧
        (∀ y ∈ Ug i, connectedComponentIn (Set.range (cg i))ᶜ y = Ug i) ∧
        G i = T ⁻¹' ((↑) '' Ug i) ∧ IsOpen (G i) ∧ IsConnected (G i) ∧ frontier (G i) = Set.range (Φg i) ∧
        Bg i '' {z | ‖z.val‖ < 1} = {z : closure (Ug i) | z.val ∈ Ug i} ∧
        Bg i '' {z | ‖z.val‖ = 1} = {z : closure (Ug i) | z.val ∈ Set.range (cg i)} ∧
        (∀ y, (Bg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = cg i y) ∧
        (∀ z, (Hg i z).val = T.symm ((Bg i z).val : OnePoint ℂ)) ∧
        Hg i '' {z | ‖z.val‖ < 1} = {z : closure (G i) | z.val ∈ G i} ∧
        Hg i '' {z | ‖z.val‖ = 1} = {z : closure (G i) | z.val ∈ Set.range (Φg i)} ∧
        (∀ y, (Hg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = Φg i y) ∧
        T.symm ∞ ∉ closure (G i)) ∧
      (∀ i,
        0 < l i ∧ l i < p.length ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => ((dd current) j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ (dS current) ∧ closure (G i) ⊆ closure (dS current)) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ (dS current) \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn ((dS current) \ closure (contactFace P x)) z = G i) ∧
      (∀ z, z ∈ closure (dS current) ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i)) ∧
      ∃ children : Fin k → Fin A,
        (∀ i, dn (children i) = m i ∧ HEq (dd (children i)) (dg i) ∧
          HEq (dPhi (children i)) (Φg i) ∧ HEq (dc (children i)) (cg i) ∧
          dU (children i) = Ug i ∧ dS (children i) = G i ∧
          HEq (dB (children i)) (Bg i) ∧ HEq (dH (children i)) (Hg i)) ∧
        waiting t.succ = List.ofFn children++rest ∧ done t.succ = done t.castSucc++[x] ∧
        ∀ η : LiftedVertex N → ℕ,
          (waiting t.succ).map (fun i => List.ofFn (fun j => η (dd i j).fst)) =
            Census.gapDisks ((List.ofFn (fun j => (dd current j).fst)).map η)
              ((List.ofFn (fun j => (f j).fst) ++ [(dd current ⟨0,by omega⟩).fst]).map η) positions ++
              rest.map (fun i => List.ofFn (fun j => η (dd i j).fst))
    )) ∧
      (∀ t, ∀ w : LiftedVertex N,
        (∃ v : LiftedVertex N, v.1 = w.1 ∧
          (v ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, v ∈ contactFaceVertices P x)) →
        ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
          w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ t : Fin M, 3 ≤ (paths t).length ∧ ((paths t).map Prod.fst).Nodup ∧
        ∀ w ∈ paths t, liftedSpherePoint P w ∈ closure S) ∧
      (∀ t : Fin (M+1), ∀ w,
        w ∈ ((List.ofFn paths).take t.val).flatten ↔ ∃ x ∈ done t, w ∈ contactFaceVertices P x) ∧
      (∀ t : Fin (M+1), ∀ i ∈ waiting t, ∀ w ∈ Set.range (fun j => (dd i j).fst),
        w ∈ Set.range (fun j => (d j).fst) ∨ w ∈ ((List.ofFn paths).take t.val).flatten) ∧
      (∀ t : Fin M, ∀ current : Fin A, ∀ rest : List (Fin A), waiting t.castSucc = current::rest →
        ∀ w ∈ paths t,
          (∃ v : LiftedVertex N, v.1 = w.1 ∧
            (v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ ((List.ofFn paths).take t.val).flatten)) ↔
          w ∈ Set.range (fun j => (dd current j).fst)) ∧
    let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
    let trace := (List.ofFn paths).flatten
    ∃ ν : Equiv.Perm (Fin N), ∃ ε : Fin N → Bool, ∃ name : LiftedVertex N → ℕ,
      (∀ a, (ν a).val =
        ((List.ofFn (fun i => (first i).1)++trace.map Prod.fst++List.finRange N).eraseDups).idxOf a) ∧
      (∀ v, name v = if (ν v.1).val < cycle then
        if v.2.xor (ε v.1) then cycle+(ν v.1).val else (ν v.1).val else cycle+(ν v.1).val) ∧
      (∀ i, (ν (first i).1).val = i.val ∧ ε (first i).1 = (first i).2 ∧
        name (first i) = i.val ∧ name (liftedAntipode (first i)) = cycle+i.val) ∧
      (∀ v, Census.quotient cycle (name v) = (ν v.1).val ∧ name v < N+cycle) ∧
      (∀ v ∈ trace, Census.sheet cycle (name v) = v.2.xor (ε v.1)) ∧
      (∀ v ∈ trace, v.1 ∉ Set.range (fun i => (first i).1) →
        name v = cycle+(ν v.1).val ∧ 2*cycle ≤ name v ∧ Census.sheet cycle (name v) = false) ∧
      (∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ a,
        a ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst ↔
          (ν a).val < (List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      (∀ (before after : List (LiftedVertex N)) v, trace = before++v::after →
        v.1 ∉ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v = cycle+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      (∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ v,
        v.1 ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v < cycle+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
    let seed := List.ofFn (fun i => (first i).1)
    let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
    let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
    let during (t : Fin M) (r : ℕ) :=
      cycle+(seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst).eraseDups.length;
      (∀ j : Fin (2*cycle), name (d j).fst = j.val) ∧
      fresh 0 = 2*cycle ∧
      (∀ t, fresh t ≤ N+cycle) ∧
      (∀ t : Fin M, fresh t.succ = during t (paths t).length) ∧
      (∀ t, ∀ i ∈ waiting t, ∀ j, name (dd i j).fst < fresh t) ∧
      (∀ t, ((paths t).map (fun v => Census.quotient cycle (name v))).Nodup) ∧
      (∀ t : Fin M, ∀ current : Fin A, ∀ rest : List (Fin A), waiting t.castSucc = current::rest →
        ∀ r : ℕ, ∀ hr : r < (paths t).length,
          let v := (paths t)[r]
          (v ∈ Set.range (fun j => (dd current j).fst) →
            name v < fresh t.castSucc ∧ during t (r+1) = during t r) ∧
          (v ∉ Set.range (fun j => (dd current j).fst) →
            name v = during t r ∧ during t (r+1) = during t r+1 ∧ during t r < N+cycle)) ∧
      ∃ signed : Equiv.Perm (LiftedVertex N),
        (∀ v, signed v = (ν v.1,v.2.xor (ε v.1))) ∧
        (∀ v, signed (liftedAntipode v) = liftedAntipode (signed v)) ∧
        (∀ v, (v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace) →
          ((signed v).1).val = Census.quotient cycle (name v) ∧
            (signed v).2 = Census.sheet cycle (name v)) ∧
        Set.InjOn name {v | v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace} ∧
      Set.InjOn name {v | liftedSpherePoint P v ∈ closure S} ∧
    ∃ Y : Configuration 3 N,
      (∀ i, Y i = signValue (ε (ν.symm i)) • P.val (ν.symm i)) ∧
      Congruent P.val Y ∧ IsLinePacking Y ∧ coherence Y = coherence P.val ∧
      (∀ v : LiftedVertex N,
        liftedPoint Y (ν v.1,v.2.xor (ε v.1)) = liftedPoint P.val v) ∧
      (∀ u v : LiftedVertex N,
        (liftedContactGraph Y).Adj (ν u.1,u.2.xor (ε u.1)) (ν v.1,v.2.xor (ε v.1)) ↔
          (liftedContactGraph P.val).Adj u v) ∧
    let faceWords := List.ofFn (fun t : Fin M => (paths t).map name)
    let rawAt (t : Fin (M+1)) := (Census.initial cycle).diskEdges++
      ((faceWords.take t.val).flatMap Census.boundaryEdges)
    ∃ states : Fin (M+1) → Census.RawState,
      states 0 = Census.initial cycle ∧
      (∀ t, (states t).regions = (waiting t).map (fun i => List.ofFn (fun j => name (dd i j).fst)) ∧
        (states t).nextVertex = fresh t ∧ (states t).faces = faceWords.take t.val ∧
        (states t).diskEdges = (rawAt t).eraseDups ∧
        (states t).edges = ((rawAt t).map (Census.edgeCode cycle)).eraseDups) ∧
      (∀ t, (states t).diskEdges.Nodup ∧ (states t).edges.Nodup ∧
        Census.RealizesContactEdges Y (states t).edges ∧
        (∀ e ∈ (states t).edges, e.first ≤ e.second) ∧
        ((states t).edges.map (fun e => Census.orderedPair e.first e.second)).Nodup) ∧
      (∀ t : Fin M,
        (states t.succ).diskEdges =
          ((states t.castSucc).diskEdges++Census.boundaryEdges ((paths t).map name)).eraseDups ∧
        (states t.succ).edges =
          ((states t.castSucc).edges++
            (Census.boundaryEdges ((paths t).map name)).map (Census.edgeCode cycle)).eraseDups) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        (Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges ↔
          sphereContactArc P e ⊆ Set.range Φ ∨
            ∃ x ∈ done t, sphereContactArc P e ⊆ frontier (contactFace P x))) ∧
      (∀ t : Fin (M+1), ∀ i ∈ waiting t, ∀ e : ContactDart P,
        sphereContactArc P e ⊆ closure (dS i) →
          (states t).diskEdges.contains (Census.orderedPair (name e.fst) (name e.snd)) =
            (Census.boundaryEdges (List.ofFn (fun j => name (dd i j).fst))).contains
              (Census.orderedPair (name e.fst) (name e.snd))) ∧
      (∀ e f : ContactDart P,
        sphereContactArc P e ⊆ closure S → sphereContactArc P f ⊆ closure S →
        Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) =
          Census.orderedPair (Census.quotient cycle (name f.fst)) (Census.quotient cycle (name f.snd)) →
        Census.orderedPair (name e.fst) (name e.snd) = Census.orderedPair (name f.fst) (name f.snd) ∨
          (Census.orderedPair (name e.fst) (name e.snd) ∈ (Census.initial cycle).diskEdges ∧
            Census.orderedPair (name f.fst) (name f.snd) ∈ (Census.initial cycle).diskEdges)) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        (Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) ∈
            ((states t).edges.map (fun f => Census.orderedPair f.first f.second)) ↔
          Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges)) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        Census.orderedPair (name e.fst) (name e.snd) ∉ (states t).diskEdges →
        ((states t).edges.any (fun f => Census.orderedPair f.first f.second ==
          Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)))) = false) ∧
      (∀ e : ContactDart P,
        (Census.quotient cycle (name e.fst) == Census.quotient cycle (name e.snd)) = false) ∧
      (∀ v : LiftedVertex N, ∀ p : (liftedContactGraph Y).Walk v (liftedAntipode v), cycle ≤ p.length) ∧
      StrictContactStars Y ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, Census.corners cycle (states t) q =
        (done t).countP (fun x => decide (∃ v ∈ contactFaceVertices P x, (ν v.1).val = q))) ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, Census.corners cycle (states t) q ≤ 5) ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, q < fresh t-cycle →
        q ∉ (states t).regions.flatMap (fun word => word.map (Census.quotient cycle)) →
        3 ≤ Census.degree (states t) q ∧ Census.corners cycle (states t) q = Census.degree (states t) q) ∧
      ∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
      ∃ L : ℕ, ∃ hL : 3 ≤ L, ∃ f : Fin L → ContactDart P,
        (∀ i, (f i).snd = (f (finRotate L i)).fst) ∧
        paths t = List.ofFn (fun i => (f i).fst) ∧
        f ⟨0,by omega⟩ = dd current ⟨0,by omega⟩ ∧
        (∀ i, sphereContactArc P (f i) ⊆ closure (dS current)) ∧
      let word := List.ofFn (fun i => Census.orderedPair (name (f i).fst) (name (f i).snd))
      let prefixes (r : ℕ) := Census.edgePrefix cycle (states t.castSucc) word r;
        prefixes 0 = states t.castSucc ∧ prefixes 1 = states t.castSucc ∧
        (∀ r, (prefixes r).regions = (states t.castSucc).regions ∧
          (prefixes r).nextVertex = (states t.castSucc).nextVertex ∧
          (prefixes r).faces = (states t.castSucc).faces ∧
          (prefixes r).diskEdges = ((states t.castSucc).diskEdges++word.take r).eraseDups ∧
          (prefixes r).edges = ((states t.castSucc).edges++(word.take r).map (Census.edgeCode cycle)).eraseDups) ∧
        (∀ r, Census.RealizesContactEdges Y (prefixes r).edges ∧
          (prefixes r).diskEdges.Nodup ∧ (prefixes r).edges.Nodup ∧
          ((prefixes r).edges.map (fun e => Census.orderedPair e.first e.second)).Nodup) ∧
        (∀ i : Fin L, Census.addEdge ⟨N,5,8⟩ cycle
          (Census.boundaryEdges (List.ofFn (fun j => name (dd current j).fst)))
          (prefixes i.val) (name (f i).fst) (name (f i).snd) = some (prefixes (i.val+1))) ∧
        (prefixes L).diskEdges = (states t.succ).diskEdges ∧
        (prefixes L).edges = (states t.succ).edges := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  classical
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse,
    hMinimumY,hStarY,hCount,hCorners,hDuring⟩ :=
    exists_contact_peeling_corners_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf hMinimum
  let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
  let trace := (List.ofFn paths).flatten
  let seed := List.ofFn (fun i => (first i).1)
  let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
  let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
  let I : (liftedContactGraph P.val) ≃g (liftedContactGraph Y) := {
    signed with
    map_rel_iff' := by
      intro u v
      rw [hSigned u,hSigned v]
      exact hYAdj u v }
  have hI (v : LiftedVertex N) : I v = (ν v.1,v.2.xor (ε v.1)) := hSigned v
  have hInverseLabel (v : LiftedVertex N) : ν (I.symm v).1 = v.1 := by
    have h := congrArg Prod.fst (I.apply_symm_apply v)
    rw [hI] at h
    exact h
  have hcY : 0 < coherence Y := hYCoherence.symm ▸ hc0
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  have hAnti := antipode_image_supplied_polygon_region hn c hc hseg Φ T hTΦ
    U hUne hUoff hUbounded hUcomponent S hSdef
    ((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ)) hhalf
  have hTraceS : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P (by omega : 0 < (2*cycle : ℕ)) d Φ hmark
  have hWaitingGeometry (i : Fin A) : IsOpen (dS i) ∧ IsPreconnected (dS i) ∧
      frontier (dS i) ⊆ sphereContactTrace P := by
    obtain ⟨_hHead,_hInj,_hEmb,hMark,_hcEmb,_hSeg,_hTC,_hUopen,_hUconn,_hCompact,
      _hFU,_hInterior,_hChar,_hUoff,_hUbdd,_hUcomp,_hSdef,hOpen,hConn,hFront,
      _hBopen,_hBsphere,_hBclock,_hHvalue,_hHopen,_hHsphere,_hHclock,_hpole⟩ := hDisk i
    refine ⟨hOpen,hConn.isPreconnected,?_⟩
    rw [hFront]
    exact range_contact_marked_curve_subset_trace P (by have := hdn i; omega) (dd i) (dPhi i) hMark
  obtain ⟨L,hL,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,_hSides,_hLAnti⟩ :=
    exists_contactFace_side_map P hc0 hstar
  have hSealed (t : Fin (M+1)) (q : ℕ) (hq : q < fresh t-cycle)
      (hNotFront : q ∉ (states t).regions.flatMap (fun word => word.map (Census.quotient cycle))) :
      3 ≤ Census.degree (states t) q ∧ Census.corners cycle (states t) q = Census.degree (states t) q := by
    have hqN : q < N := by
      have hFreshBound' : fresh t ≤ N+cycle := hFreshBound t
      omega
    let Q : Fin N := ⟨q,hqN⟩
    let a := ν.symm Q
    let u := I.symm (Q,false)
    have huLabel : ν u.1 = Q := hInverseLabel (Q,false)
    have huFst : u.1 = a := ν.injective (huLabel.trans (ν.apply_symm_apply Q).symm)
    have hIndex : (ν a).val < (seed++(previous t).map Prod.fst).eraseDups.length := by
      have hqa : (ν a).val = q := congrArg Fin.val (ν.apply_symm_apply Q)
      dsimp only [fresh] at hq
      omega
    have hSeen : a ∈ seed++(previous t).map Prod.fst :=
      (hPrefix (previous t) ((List.ofFn paths).drop t.val).flatten
        (flat_traversal_time_split paths t) a).mpr hIndex
    have hOld : ∃ v : LiftedVertex N, v.1 = a ∧
        (v ∈ Set.range (fun j => (d j).fst) ∨ ∃ x ∈ done t, v ∈ contactFaceVertices P x) := by
      rcases List.mem_append.mp hSeen with hSeedSeen | hPreviousSeen
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hSeedSeen
        exact ⟨first i,hi,Or.inl ⟨⟨i.val,by omega⟩,rfl⟩⟩
      · obtain ⟨v,hv,hva⟩ := List.mem_map.mp hPreviousSeen
        exact ⟨v,hva,Or.inr ((hOldPrefix t v).mp hv)⟩
    have hAvoid (v : LiftedVertex N) (hvu : v.1 = u.1) (i : Fin A) (hi : i ∈ waiting t) :
        liftedSpherePoint P v ∉ closure (dS i) := by
      intro hvClosed
      have hOldV : ∃ w : LiftedVertex N, w.1 = v.1 ∧
          (w ∈ Set.range (fun j => (d j).fst) ∨ ∃ x ∈ done t, w ∈ contactFaceVertices P x) := by
        obtain ⟨w,hwa,hw⟩ := hOld
        exact ⟨w,hwa.trans (hvu.trans huFst).symm,hw⟩
      obtain ⟨j,hj⟩ := (hProj t v hOldV i hi).mp hvClosed
      apply hNotFront
      rw [(hFields t).1]
      apply List.mem_flatMap.mpr
      refine ⟨List.ofFn (fun j => name (dd i j).fst),List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨name v,List.mem_ofFn.mpr ⟨j,congrArg name hj⟩,?_⟩
      rw [(hAll v).1,hvu,huLabel]
    obtain ⟨_hLength,hDistinct,_hWaitPair,hDoneSub,_hSeparate,_hClosed,hOpen,
      _hWaiting,_hComponents,_hRaw⟩ := hState t
    have hComplete (x : ContactFaceBase P)
        (hx : ∃ v ∈ contactFaceVertices P x, v.1 = u.1) :
        ∃ y ∈ done t, contactFace P y = contactFace P x ∨
          contactFace P y = contactFace P (contactFaceBaseAntipode P x) :=
      projective_face_pair_processed_of_sealed P S hoS hS.isPreconnected hTraceS hAnti.1
        (done t) (waiting t) dS (fun i _hi => (hWaitingGeometry i).1)
        (fun i _hi => (hWaitingGeometry i).2.1) (fun i _hi => (hWaitingGeometry i).2.2)
        hOpen u hAvoid x hx
    have hUnpaired : ∀ x ∈ done t, ∀ y ∈ done t,
        contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y) := by
      intro x hx y hy heq
      have hz := hDoneSub y hy (contactFace_self_mem P y)
      apply hAnti.2.2 y.val hz
      apply subset_closure
      apply hDoneSub x hx
      rw [heq,← antipode_image_contactFace]
      exact Set.mem_image_of_mem unitSphereAntipode (contactFace_self_mem P y)
    have hCountOriginal : Census.corners cycle (states t) q =
        ((liftedContactGraph P.val).neighborSet u).ncard := by
      rw [hCount]
      have hLabel (v : LiftedVertex N) : (ν v.1).val = q ↔ v.1 = u.1 := by
        constructor
        · intro hv
          apply ν.injective
          exact (Fin.ext hv).trans huLabel.symm
        · intro hv
          rw [hv,huLabel]
      have hEq : (done t).countP (fun x => decide (∃ v ∈ contactFaceVertices P x, (ν v.1).val = q)) =
          (done t).countP (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1)) := by
        apply List.countP_congr
        intro x _hx
        simp only [decide_eq_true_eq,hLabel]
      rw [hEq]
      exact projective_face_incidence_count_eq_neighbors P hc0 hstar (done t) hDistinct hUnpaired u
        (fun x hx => hComplete x ⟨u,hx,rfl⟩)
    have hNeighborTransport : ((liftedContactGraph P.val).neighborSet u).ncard =
        ((liftedContactGraph Y).neighborSet (Q,false)).ncard := by
      have h := Nat.card_congr (I.mapNeighborSet u)
      have hIu : I u = (Q,false) := I.apply_symm_apply (Q,false)
      simpa only [Nat.card_coe_set_eq,hIu] using h
    have hCornerDegree : Census.corners cycle (states t) q = (contactNeighbors Y Q).card :=
      hCountOriginal.trans (hNeighborTransport.trans
        (ncard_lifted_neighbors_eq_card_contactNeighbors hYPacking.1 hcY (Q,false)))
    have hStoredComplete (w : Fin N) (hw : w ∈ contactNeighbors Y Q) :
        Census.orderedPair Q.val w.val ∈ (states t).edges.map (fun e => Census.orderedPair e.first e.second) := by
      obtain ⟨v,hv,hAdj⟩ := exists_positive_lift_neighbor (show (projectiveContactGraph Y).Adj Q w from hw)
      let e : ContactDart P := ⟨(u,I.symm v),I.symm.map_rel_iff.mpr hAdj⟩
      obtain ⟨x,hx0⟩ := ((hL e (L e)).mp rfl).1
      have hx : L e = contactFace P x := hx0.symm
      have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) := ((hL e _).mp hx).2.1
      have huVertex : u ∈ contactFaceVertices P x :=
        (mem_contactFaceVertices P x u).mpr (hArc (fst_mem_sphereContactArc P e))
      obtain ⟨y,hy,hPair⟩ := hComplete x ⟨u,huVertex,rfl⟩
      have hEdge : ∃ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P y) ∧
          f.fst.1 = u.1 ∧ f.snd.1 = (I.symm v).1 := by
        rcases hPair with h | h
        · exact ⟨e,h.symm ▸ hArc,rfl,rfl⟩
        · refine ⟨contactDartAntipode P e,?_,rfl,rfl⟩
          rw [h,← antipode_image_frontier_contactFace,← antipode_image_sphereContactArc]
          exact Set.image_mono hArc
      obtain ⟨f,hfArc,hfFirst,hfSecond⟩ := hEdge
      have hfS : sphereContactArc P f ⊆ closure S :=
        hfArc.trans (frontier_subset_closure.trans (closure_mono (hDoneSub y hy)))
      have hRaw := (hRawOld t f hfS).mpr (Or.inr ⟨y,hy,hfArc⟩)
      have hKey := (hProjectiveMem t f hfS).mpr hRaw
      have hKeyEq : Census.orderedPair (Census.quotient cycle (name f.fst))
          (Census.quotient cycle (name f.snd)) = Census.orderedPair Q.val w.val := by
        rw [(hAll f.fst).1,(hAll f.snd).1,hfFirst,hfSecond,huLabel,hInverseLabel,hv]
      rw [hKeyEq] at hKey
      exact hKey
    have hStoredDegree := Census.degree_eq_card_contactNeighbors_of_complete (states t)
      (hStateProps t).2.2.1 (hStateProps t).2.2.2.2 Q hStoredComplete
    have hNonempty : (contactNeighbors Y Q).Nonempty := by
      obtain ⟨v,hva,hvOld⟩ := hOld
      have hNeighbor : ∃ w, (liftedContactGraph P.val).Adj v w := by
        rcases hvOld with ⟨j,hj⟩ | ⟨x,_hx,hvx⟩
        · exact ⟨(d j).snd,hj ▸ (d j).adj⟩
        · obtain ⟨e,he,_⟩ := existsUnique_positive_face_dart_at_vertex P hc0 hstar L hL x v hvx
          exact ⟨e.snd,he.1 ▸ e.adj⟩
      obtain ⟨w,hw⟩ := hNeighbor
      have hAdjY := I.map_rel_iff.mpr hw
      have hContact := liftedContactGraph_adj_contactNeighbor (X := Y) (u := I v) (v := I w) hYPacking.1 hAdjY
      have hvLabel : (I v).1 = Q := by rw [hI,hva]; exact ν.apply_symm_apply Q
      exact ⟨(I w).1,hvLabel ▸ hContact⟩
    have hThree : 3 ≤ (contactNeighbors Y Q).card :=
      three_le_card_contactNeighbors Q hNonempty (hStarY Q hNonempty)
    refine ⟨?_,hCornerDegree.trans hStoredDegree.symm⟩
    rw [hStoredDegree]
    exact hThree
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse,
    hMinimumY,hStarY,hCount,hCorners,hSealed,hDuring⟩


theorem exists_contact_peeling_sealed_vertices {N cycle : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ (2*cycle : ℕ))
    (d : Fin (2*cycle : ℕ) → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate (2*cycle : ℕ) i)).fst)
    (Φ : AddCircle ((2*cycle : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle ((2*cycle : ℕ) : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate (2*cycle : ℕ) i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (hhalf : ∀ y, Φ (y+((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ))) = unitSphereAntipode (Φ y))
    (hMinimum : ∀ v : LiftedVertex N, ∀ p : (liftedContactGraph P.val).Walk v (liftedAntipode v), cycle ≤ p.length)
 :
    ∃ M : ℕ, (0 < M ∧ M ≤ (Set.range (contactFace P)).ncard) ∧
    ∃ A : ℕ, ∃ root : Fin A,
    ∃ dn : Fin A → ℕ, ∃ hdn : ∀ i, 3 ≤ dn i,
    ∃ dd : ∀ i, Fin (dn i) → ContactDart P,
    ∃ dPhi : ∀ i, AddCircle (dn i : ℝ) → UnitSphere (Space 3),
    ∃ dc : ∀ i, AddCircle (dn i : ℝ) → ℂ,
    ∃ dU : Fin A → Set ℂ, ∃ dS : Fin A → Set (UnitSphere (Space 3)),
    ∃ dB : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dU i),
    ∃ dH : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dS i),
      (dn root = (2*cycle : ℕ) ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S) ∧
      (∀ i,
        (∀ j, (dd i j).snd = (dd i (finRotate (dn i) j)).fst) ∧
        Function.Injective (fun j => (dd i j).fst) ∧
        Topology.IsClosedEmbedding (dPhi i) ∧
        (∀ j t, dPhi i (cyclicIntervalPoint j t) = contactArcParam P (dd i j) t) ∧
        Topology.IsClosedEmbedding (dc i) ∧
        (∀ j, Set.range (fun t : unitInterval => dc i (cyclicIntervalPoint j t)) =
          segment ℝ (dc i (cyclicIntervalPoint j 0)) (dc i (cyclicIntervalPoint (finRotate (dn i) j) 0))) ∧
        (∀ y, T (dPhi i y) = (dc i y : OnePoint ℂ)) ∧
        IsOpen (dU i) ∧ IsConnected (dU i) ∧ IsCompact (closure (dU i)) ∧
        frontier (dU i) = Set.range (dc i) ∧ interior (closure (dU i)) = dU i ∧
        (∀ y, y ∉ Set.range (dc i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (dc i))ᶜ y) ↔ y ∈ dU i)) ∧
        dU i ⊆ (Set.range (dc i))ᶜ ∧ Bornology.IsBounded (dU i) ∧
        (∀ y ∈ dU i, connectedComponentIn (Set.range (dc i))ᶜ y = dU i) ∧
        dS i = T ⁻¹' ((↑) '' dU i) ∧ IsOpen (dS i) ∧ IsConnected (dS i) ∧ frontier (dS i) = Set.range (dPhi i) ∧
        dB i '' {z | ‖z.val‖ < 1} = {z : closure (dU i) | z.val ∈ dU i} ∧
        dB i '' {z | ‖z.val‖ = 1} = {z : closure (dU i) | z.val ∈ Set.range (dc i)} ∧
        (∀ y, (dB i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dc i y) ∧
        (∀ z, (dH i z).val = T.symm ((dB i z).val : OnePoint ℂ)) ∧
        dH i '' {z | ‖z.val‖ < 1} = {z : closure (dS i) | z.val ∈ dS i} ∧
        dH i '' {z | ‖z.val‖ = 1} = {z : closure (dS i) | z.val ∈ Set.range (dPhi i)} ∧
        (∀ y, (dH i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dPhi i y) ∧
        T.symm ∞ ∉ closure (dS i)) ∧
      (∀ i, dS i ⊆ S ∧ closure (dS i) ⊆ closure S) ∧
    ∃ waiting : Fin (M+1) → List (Fin A),
    ∃ done : Fin (M+1) → List (ContactFaceBase P),
    ∃ paths : Fin M → List (LiftedVertex N),
      (waiting 0 = [root] ∧ done 0 = [] ∧ waiting (Fin.last M) = []) ∧
      (∀ t,
        (done t).length = t.val ∧ (done t |>.map (contactFace P)).Nodup ∧
        (waiting t |>.map dS).Pairwise Disjoint ∧
        (∀ x ∈ done t, contactFace P x ⊆ S) ∧
        (∀ x ∈ done t, ∀ i ∈ waiting t, Disjoint (contactFace P x) (dS i)) ∧
        (∀ z, z ∈ closure S ↔
          (∃ x ∈ done t, z ∈ closure (contactFace P x)) ∨ ∃ i ∈ waiting t, z ∈ closure (dS i)) ∧
        (∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
          (∃ x ∈ done t, z ∈ contactFace P x) ∨ ∃ i ∈ waiting t, z ∈ dS i ∧ z ∉ sphereContactTrace P) ∧
        (∀ z, (∃ i ∈ waiting t, z ∈ dS i) ↔ z ∈ S ∧ ∀ x ∈ done t, z ∉ closure (contactFace P x)) ∧
        (∀ i ∈ waiting t, ∀ z ∈ dS i,
          connectedComponentIn (S \ ⋃ x ∈ done t, closure (contactFace P x)) z = dS i) ∧
        ∀ w : LiftedVertex N,
          (w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, w ∈ contactFaceVertices P x) →
          ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
            w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ i, ∃ t, i ∈ waiting t) ∧
      (∀ x : ContactFaceBase P, x.val ∈ S ↔ ∃ y ∈ done (Fin.last M), contactFace P y = contactFace P x) ∧
      (∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
    ∃ x : ContactFaceBase P,
    (x.val ∈ (dS current) ∧
    contactFace P x ⊆ (dS current) ∧
    closure (contactFace P x) ⊆ closure (dS current) ∧
    sphereContactArc P ((dd current) (⟨0,by omega⟩ : Fin (dn current))) ⊆ frontier (contactFace P x)) ∧
    ∃ u : contactFaceVertices P x,
    u.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
    (p.IsCycle ∧
    p.snd.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).snd ∧
    3 ≤ p.length ∧
    p.length ≤ N ∧
    p.length = (contactFaceVertices P x).ncard) ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
    ((∀ i, v i = (p.getVert i.val).val) ∧
    Function.Injective v ∧
    Set.range v = contactFaceVertices P x ∧
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
    (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
            (liftedContactGraph P.val).Adj a b ↔ ∃ i,
              (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a))) ∧
    ∃ f : Fin p.length → ContactDart P,
    ((∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
    (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧
    f ⟨0,hL⟩ = ((dd current) (⟨0,by omega⟩ : Fin (dn current)))) ∧
    paths t = List.ofFn (fun i => (f i).fst) ∧
    ∃ Fface : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Fface ∧
    (∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
    Set.range Fface = frontier (contactFace P x) ∧
    (∀ i, Fface (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i))) ∧
    (∃ hFaceLength : 3 ≤ p.length, ∃ q, ∃ hq : 2 ≤ q, (q ≤ p.length ∧ q ≤ (dn current)) ∧
    ∃ s : Fin q → Fin p.length, ∃ v : Fin q → Fin (dn current),
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = (dPhi current) (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin p.length, Fface (cyclicIntervalPoint r 0) ∈ Set.range (dPhi current) ↔ ∃ i, s i = r) ∧
      (∀ j : Fin (dn current), (dPhi current) (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) p.length) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) (dn current)) ∧
      (∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
        (dPhi current) ((((Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle ((dn current) : ℝ))) ∧
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i.succ))
    ∃ k : ℕ,
    ∃ ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ)),
    ∃ m : Fin k → ℕ, ∃ hm : ∀ i, 3 ≤ m i,
    ∃ dg : ∀ i, Fin (m i) → ContactDart P,
    ∃ Φg : ∀ i, AddCircle (m i : ℝ) → UnitSphere (Space 3),
    ∃ cg : ∀ i, AddCircle (m i : ℝ) → ℂ,
    ∃ Ug : Fin k → Set ℂ,
    ∃ G : Fin k → Set (UnitSphere (Space 3)),
    ∃ Bg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Ug i),
    ∃ Hg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (G i),
    ∃ r : Fin k → Fin p.length, ∃ l : Fin k → ℕ,
    ∃ a : Fin k → unitInterval → UnitSphere (Space 3),
      (∀ i,
        (∀ j, (dg i j).snd = (dg i (finRotate (m i) j)).fst) ∧
        Function.Injective (fun j => (dg i j).fst) ∧
        Topology.IsClosedEmbedding (Φg i) ∧
        (∀ j t, Φg i (cyclicIntervalPoint j t) = contactArcParam P (dg i j) t) ∧
        Topology.IsClosedEmbedding (cg i) ∧
        (∀ j, Set.range (fun t : unitInterval => cg i (cyclicIntervalPoint j t)) =
          segment ℝ (cg i (cyclicIntervalPoint j 0)) (cg i (cyclicIntervalPoint (finRotate (m i) j) 0))) ∧
        (∀ y, T (Φg i y) = (cg i y : OnePoint ℂ)) ∧
        IsOpen (Ug i) ∧ IsConnected (Ug i) ∧ IsCompact (closure (Ug i)) ∧
        frontier (Ug i) = Set.range (cg i) ∧ interior (closure (Ug i)) = Ug i ∧
        (∀ y, y ∉ Set.range (cg i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (cg i))ᶜ y) ↔ y ∈ Ug i)) ∧
        Ug i ⊆ (Set.range (cg i))ᶜ ∧ Bornology.IsBounded (Ug i) ∧
        (∀ y ∈ Ug i, connectedComponentIn (Set.range (cg i))ᶜ y = Ug i) ∧
        G i = T ⁻¹' ((↑) '' Ug i) ∧ IsOpen (G i) ∧ IsConnected (G i) ∧ frontier (G i) = Set.range (Φg i) ∧
        Bg i '' {z | ‖z.val‖ < 1} = {z : closure (Ug i) | z.val ∈ Ug i} ∧
        Bg i '' {z | ‖z.val‖ = 1} = {z : closure (Ug i) | z.val ∈ Set.range (cg i)} ∧
        (∀ y, (Bg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = cg i y) ∧
        (∀ z, (Hg i z).val = T.symm ((Bg i z).val : OnePoint ℂ)) ∧
        Hg i '' {z | ‖z.val‖ < 1} = {z : closure (G i) | z.val ∈ G i} ∧
        Hg i '' {z | ‖z.val‖ = 1} = {z : closure (G i) | z.val ∈ Set.range (Φg i)} ∧
        (∀ y, (Hg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = Φg i y) ∧
        T.symm ∞ ∉ closure (G i)) ∧
      (∀ i,
        0 < l i ∧ l i < p.length ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => ((dd current) j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ (dS current) ∧ closure (G i) ⊆ closure (dS current)) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ (dS current) \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn ((dS current) \ closure (contactFace P x)) z = G i) ∧
      (∀ z, z ∈ closure (dS current) ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i)) ∧
      ∃ children : Fin k → Fin A,
        (∀ i, dn (children i) = m i ∧ HEq (dd (children i)) (dg i) ∧
          HEq (dPhi (children i)) (Φg i) ∧ HEq (dc (children i)) (cg i) ∧
          dU (children i) = Ug i ∧ dS (children i) = G i ∧
          HEq (dB (children i)) (Bg i) ∧ HEq (dH (children i)) (Hg i)) ∧
        waiting t.succ = List.ofFn children++rest ∧ done t.succ = done t.castSucc++[x] ∧
        ∀ η : LiftedVertex N → ℕ,
          (waiting t.succ).map (fun i => List.ofFn (fun j => η (dd i j).fst)) =
            Census.gapDisks ((List.ofFn (fun j => (dd current j).fst)).map η)
              ((List.ofFn (fun j => (f j).fst) ++ [(dd current ⟨0,by omega⟩).fst]).map η) positions ++
              rest.map (fun i => List.ofFn (fun j => η (dd i j).fst))
    )) ∧
      (∀ t, ∀ w : LiftedVertex N,
        (∃ v : LiftedVertex N, v.1 = w.1 ∧
          (v ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, v ∈ contactFaceVertices P x)) →
        ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
          w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ t : Fin M, 3 ≤ (paths t).length ∧ ((paths t).map Prod.fst).Nodup ∧
        ∀ w ∈ paths t, liftedSpherePoint P w ∈ closure S) ∧
      (∀ t : Fin (M+1), ∀ w,
        w ∈ ((List.ofFn paths).take t.val).flatten ↔ ∃ x ∈ done t, w ∈ contactFaceVertices P x) ∧
      (∀ t : Fin (M+1), ∀ i ∈ waiting t, ∀ w ∈ Set.range (fun j => (dd i j).fst),
        w ∈ Set.range (fun j => (d j).fst) ∨ w ∈ ((List.ofFn paths).take t.val).flatten) ∧
      (∀ t : Fin M, ∀ current : Fin A, ∀ rest : List (Fin A), waiting t.castSucc = current::rest →
        ∀ w ∈ paths t,
          (∃ v : LiftedVertex N, v.1 = w.1 ∧
            (v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ ((List.ofFn paths).take t.val).flatten)) ↔
          w ∈ Set.range (fun j => (dd current j).fst)) ∧
    let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
    let trace := (List.ofFn paths).flatten
    ∃ ν : Equiv.Perm (Fin N), ∃ ε : Fin N → Bool, ∃ name : LiftedVertex N → ℕ,
      (∀ a, (ν a).val =
        ((List.ofFn (fun i => (first i).1)++trace.map Prod.fst++List.finRange N).eraseDups).idxOf a) ∧
      (∀ v, name v = if (ν v.1).val < cycle then
        if v.2.xor (ε v.1) then cycle+(ν v.1).val else (ν v.1).val else cycle+(ν v.1).val) ∧
      (∀ i, (ν (first i).1).val = i.val ∧ ε (first i).1 = (first i).2 ∧
        name (first i) = i.val ∧ name (liftedAntipode (first i)) = cycle+i.val) ∧
      (∀ v, Census.quotient cycle (name v) = (ν v.1).val ∧ name v < N+cycle) ∧
      (∀ v ∈ trace, Census.sheet cycle (name v) = v.2.xor (ε v.1)) ∧
      (∀ v ∈ trace, v.1 ∉ Set.range (fun i => (first i).1) →
        name v = cycle+(ν v.1).val ∧ 2*cycle ≤ name v ∧ Census.sheet cycle (name v) = false) ∧
      (∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ a,
        a ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst ↔
          (ν a).val < (List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      (∀ (before after : List (LiftedVertex N)) v, trace = before++v::after →
        v.1 ∉ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v = cycle+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      (∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ v,
        v.1 ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v < cycle+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
    let seed := List.ofFn (fun i => (first i).1)
    let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
    let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
    let during (t : Fin M) (r : ℕ) :=
      cycle+(seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst).eraseDups.length;
      (∀ j : Fin (2*cycle), name (d j).fst = j.val) ∧
      fresh 0 = 2*cycle ∧
      (∀ t, fresh t ≤ N+cycle) ∧
      (∀ t : Fin M, fresh t.succ = during t (paths t).length) ∧
      (∀ t, ∀ i ∈ waiting t, ∀ j, name (dd i j).fst < fresh t) ∧
      (∀ t, ((paths t).map (fun v => Census.quotient cycle (name v))).Nodup) ∧
      (∀ t : Fin M, ∀ current : Fin A, ∀ rest : List (Fin A), waiting t.castSucc = current::rest →
        ∀ r : ℕ, ∀ hr : r < (paths t).length,
          let v := (paths t)[r]
          (v ∈ Set.range (fun j => (dd current j).fst) →
            name v < fresh t.castSucc ∧ during t (r+1) = during t r) ∧
          (v ∉ Set.range (fun j => (dd current j).fst) →
            name v = during t r ∧ during t (r+1) = during t r+1 ∧ during t r < N+cycle)) ∧
      ∃ signed : Equiv.Perm (LiftedVertex N),
        (∀ v, signed v = (ν v.1,v.2.xor (ε v.1))) ∧
        (∀ v, signed (liftedAntipode v) = liftedAntipode (signed v)) ∧
        (∀ v, (v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace) →
          ((signed v).1).val = Census.quotient cycle (name v) ∧
            (signed v).2 = Census.sheet cycle (name v)) ∧
        Set.InjOn name {v | v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace} ∧
      Set.InjOn name {v | liftedSpherePoint P v ∈ closure S} ∧
    ∃ Y : Configuration 3 N,
      (∀ i, Y i = signValue (ε (ν.symm i)) • P.val (ν.symm i)) ∧
      Congruent P.val Y ∧ IsLinePacking Y ∧ coherence Y = coherence P.val ∧
      (∀ v : LiftedVertex N,
        liftedPoint Y (ν v.1,v.2.xor (ε v.1)) = liftedPoint P.val v) ∧
      (∀ u v : LiftedVertex N,
        (liftedContactGraph Y).Adj (ν u.1,u.2.xor (ε u.1)) (ν v.1,v.2.xor (ε v.1)) ↔
          (liftedContactGraph P.val).Adj u v) ∧
    let faceWords := List.ofFn (fun t : Fin M => (paths t).map name)
    let rawAt (t : Fin (M+1)) := (Census.initial cycle).diskEdges++
      ((faceWords.take t.val).flatMap Census.boundaryEdges)
    ∃ states : Fin (M+1) → Census.RawState,
      states 0 = Census.initial cycle ∧
      (∀ t, (states t).regions = (waiting t).map (fun i => List.ofFn (fun j => name (dd i j).fst)) ∧
        (states t).nextVertex = fresh t ∧ (states t).faces = faceWords.take t.val ∧
        (states t).diskEdges = (rawAt t).eraseDups ∧
        (states t).edges = ((rawAt t).map (Census.edgeCode cycle)).eraseDups) ∧
      (∀ t, (states t).diskEdges.Nodup ∧ (states t).edges.Nodup ∧
        Census.RealizesContactEdges Y (states t).edges ∧
        (∀ e ∈ (states t).edges, e.first ≤ e.second) ∧
        ((states t).edges.map (fun e => Census.orderedPair e.first e.second)).Nodup) ∧
      (∀ t : Fin M,
        (states t.succ).diskEdges =
          ((states t.castSucc).diskEdges++Census.boundaryEdges ((paths t).map name)).eraseDups ∧
        (states t.succ).edges =
          ((states t.castSucc).edges++
            (Census.boundaryEdges ((paths t).map name)).map (Census.edgeCode cycle)).eraseDups) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        (Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges ↔
          sphereContactArc P e ⊆ Set.range Φ ∨
            ∃ x ∈ done t, sphereContactArc P e ⊆ frontier (contactFace P x))) ∧
      (∀ t : Fin (M+1), ∀ i ∈ waiting t, ∀ e : ContactDart P,
        sphereContactArc P e ⊆ closure (dS i) →
          (states t).diskEdges.contains (Census.orderedPair (name e.fst) (name e.snd)) =
            (Census.boundaryEdges (List.ofFn (fun j => name (dd i j).fst))).contains
              (Census.orderedPair (name e.fst) (name e.snd))) ∧
      (∀ e f : ContactDart P,
        sphereContactArc P e ⊆ closure S → sphereContactArc P f ⊆ closure S →
        Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) =
          Census.orderedPair (Census.quotient cycle (name f.fst)) (Census.quotient cycle (name f.snd)) →
        Census.orderedPair (name e.fst) (name e.snd) = Census.orderedPair (name f.fst) (name f.snd) ∨
          (Census.orderedPair (name e.fst) (name e.snd) ∈ (Census.initial cycle).diskEdges ∧
            Census.orderedPair (name f.fst) (name f.snd) ∈ (Census.initial cycle).diskEdges)) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        (Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) ∈
            ((states t).edges.map (fun f => Census.orderedPair f.first f.second)) ↔
          Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges)) ∧
      (∀ t : Fin (M+1), ∀ e : ContactDart P, sphereContactArc P e ⊆ closure S →
        Census.orderedPair (name e.fst) (name e.snd) ∉ (states t).diskEdges →
        ((states t).edges.any (fun f => Census.orderedPair f.first f.second ==
          Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)))) = false) ∧
      (∀ e : ContactDart P,
        (Census.quotient cycle (name e.fst) == Census.quotient cycle (name e.snd)) = false) ∧
      (∀ v : LiftedVertex N, ∀ p : (liftedContactGraph Y).Walk v (liftedAntipode v), cycle ≤ p.length) ∧
      StrictContactStars Y ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, Census.corners cycle (states t) q =
        (done t).countP (fun x => decide (∃ v ∈ contactFaceVertices P x, (ν v.1).val = q))) ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, Census.corners cycle (states t) q ≤ 5) ∧
      (∀ t : Fin (M+1), ∀ q : ℕ, q < fresh t-cycle →
        q ∉ (states t).regions.flatMap (fun word => word.map (Census.quotient cycle)) →
        3 ≤ Census.degree (states t) q ∧ Census.corners cycle (states t) q = Census.degree (states t) q) ∧
      ∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
      ∃ L : ℕ, ∃ hL : 3 ≤ L, ∃ f : Fin L → ContactDart P,
        (∀ i, (f i).snd = (f (finRotate L i)).fst) ∧
        paths t = List.ofFn (fun i => (f i).fst) ∧
        f ⟨0,by omega⟩ = dd current ⟨0,by omega⟩ ∧
        (∀ i, sphereContactArc P (f i) ⊆ closure (dS current)) ∧
      let word := List.ofFn (fun i => Census.orderedPair (name (f i).fst) (name (f i).snd))
      let prefixes (r : ℕ) := Census.edgePrefix cycle (states t.castSucc) word r;
        prefixes 0 = states t.castSucc ∧ prefixes 1 = states t.castSucc ∧
        (∀ r, (prefixes r).regions = (states t.castSucc).regions ∧
          (prefixes r).nextVertex = (states t.castSucc).nextVertex ∧
          (prefixes r).faces = (states t.castSucc).faces ∧
          (prefixes r).diskEdges = ((states t.castSucc).diskEdges++word.take r).eraseDups ∧
          (prefixes r).edges = ((states t.castSucc).edges++(word.take r).map (Census.edgeCode cycle)).eraseDups) ∧
        (∀ r, Census.RealizesContactEdges Y (prefixes r).edges ∧
          (prefixes r).diskEdges.Nodup ∧ (prefixes r).edges.Nodup ∧
          ((prefixes r).edges.map (fun e => Census.orderedPair e.first e.second)).Nodup) ∧
        (∀ i : Fin L, Census.addEdge ⟨N,5,8⟩ cycle
          (Census.boundaryEdges (List.ofFn (fun j => name (dd current j).fst)))
          (prefixes i.val) (name (f i).fst) (name (f i).snd) = some (prefixes (i.val+1))) ∧
        (prefixes L).diskEdges = (states t.succ).diskEdges ∧
        (prefixes L).edges = (states t.succ).edges := by
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  obtain ⟨_hUdata,B₀,⟨hBopen,hBsphere,hBclock⟩,H₀,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hRest⟩ :=
    exists_contact_peeling_sealed_vertices_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf hMinimum
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩



end LinePackings
