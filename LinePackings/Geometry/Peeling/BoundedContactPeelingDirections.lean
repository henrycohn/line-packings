module

public import LinePackings.Geometry.Peeling.BoundedContactPeelingLinks
public import LinePackings.Geometry.Contact.ContactFaceWordDirections
public import LinePackings.Census.DirectedTraceInvariants
public import LinePackings.Census.CornerSuccessors
public import LinePackings.Geometry.Topology.CyclicSharedEdgeOrientation
public import LinePackings.Geometry.Contact.ContactWaitingBoundaryEdges
import LinePackings.Geometry.Contact.ContactFaceSideMap

/-! # Bounded contact peeling for an arbitrary number of lines: directions -/

public section

namespace LinePackings

open scoped OnePoint Classical

theorem exists_bounded_contact_peeling_terminal_directions_with_supplied_charts {N cap cycle : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hcap : 3 ≤ cap) (hfacesize : ∀ x : ContactFaceBase P, (contactFaceVertices P x).ncard ≤ cap)
    (hn : 3 ≤ (2*cycle : ℕ))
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
      (∀ t : Fin M, FiniteSearch.Step Census.terminal (Census.children ⟨N,5,cap⟩ cycle)
        (states t.castSucc) (states t.succ)) ∧
      Census.terminal (states (Fin.last M)) = true ∧
      Relation.ReflTransGen (FiniteSearch.Step Census.terminal (Census.children ⟨N,5,cap⟩ cycle))
        (Census.initial cycle) (states (Fin.last M)) ∧
      (∀ accept : Census.RawState → Bool, ∀ depth : ℕ,
        FiniteSearch.checkTree Census.terminal (Census.children ⟨N,5,cap⟩ cycle) accept depth (Census.initial cycle) = true →
          accept (states (Fin.last M)) = true) ∧
      (∀ x : ContactFaceBase P, ∃ y ∈ done (Fin.last M), contactFace P y = contactFace P x ∨
        contactFace P y = contactFace P (contactFaceBaseAntipode P x)) ∧
      (∀ x ∈ done (Fin.last M), ∀ y ∈ done (Fin.last M),
        contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y)) ∧
      (∀ u v : LiftedVertex N, Census.signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ (states (Fin.last M)).edges ↔
        (liftedContactGraph Y).Adj u v) ∧
      (∀ u v : LiftedVertex N, Census.encodeLiftedVertex v ∈
        Census.liftNeighbors (states (Fin.last M)).edges (Census.encodeLiftedVertex u) ↔ (liftedContactGraph Y).Adj u v) ∧
      (states (Fin.last M)).edges.Perm (Census.actualContactEdges Y) ∧
      (∀ i : Fin N, Census.degree (states (Fin.last M)) i.val = (contactNeighbors Y i).card ∧
        Census.corners cycle (states (Fin.last M)) i.val = (contactNeighbors Y i).card) ∧
      (∀ i : Fin N, (contactNeighbors Y i).Nonempty ↔ i.val < fresh (Fin.last M)-cycle) ∧
      fresh (Fin.last M) = cycle+(projectiveContactGraph Y).support.ncard ∧
      (∀ t : Fin (M+1), ((states t).regions.flatMap Census.boundaryEdges).Nodup) ∧
      (∀ t : Fin (M+1), ∀ a b : ℕ,
        (a,b) ∈ (states t).regions.flatMap Census.directedBoundaryEdges →
          (a,b) ∈ Census.directedBoundaryEdges (List.range (2*cycle)) ∨
            (b,a) ∈ (states t).faces.flatMap Census.directedBoundaryEdges) ∧
      (∀ t : Fin (M+1),
        List.Disjoint ((states t).regions.flatMap Census.directedBoundaryEdges)
          ((states t).faces.flatMap Census.directedBoundaryEdges) ∧
        ((states t).faces.flatMap Census.directedBoundaryEdges).Nodup ∧
        (∀ a b, (a,b) ∈ (states t).regions.flatMap Census.directedBoundaryEdges →
          Census.orderedPair a b ∈ (Census.initial cycle).diskEdges →
            (a,b) ∈ Census.directedBoundaryEdges (List.range (2*cycle))) ∧
        (∀ a b, (a,b) ∈ (states t).faces.flatMap Census.directedBoundaryEdges →
          Census.orderedPair a b ∈ (Census.initial cycle).diskEdges →
            (a,b) ∈ Census.directedBoundaryEdges (List.range (2*cycle)))) ∧
      ((Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.directedBoundaryEdges).Nodup ∧
      (∀ u v : ℕ × Bool,
        (u,v) ∈ (Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.directedBoundaryEdges →
          ∃! a : ℕ × Bool, (u,a,v) ∈
            (Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.cyclicCorners) ∧
      (let cornerWords := (states (Fin.last M)).faces.map (fun word =>
         word.map (fun j => (Census.quotient cycle j,Census.sheet cycle j)))
       let corners := cornerWords.flatMap Census.cyclicCorners
       let code := fun v : LiftedVertex N => Census.encodeLiftedVertex (signed v)
       ∃ ρ : Equiv.Perm (ContactDart P),
         (∀ e, (ρ e).fst = e.fst) ∧
         (∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
           0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
           ∀ g : ContactDart P, g.fst = e.fst →
             contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f)) ∧
         (∀ u : LiftedVertex N, u ∈ (liftedContactGraph P.val).support →
           ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n ≃ OutgoingContactDart P u,
             ∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
         (∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e)) ∧
         (∃ Lside : ContactDart P → Set (UnitSphere (Space 3)),
           (∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), Lside e = C ↔
             C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
             ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
           ∀ t : Fin M, ∃ current : Fin A, ∃ rest : List (Fin A),
             waiting t.castSucc = current::rest ∧
           ∃ x : ContactFaceBase P, done t.succ = done t.castSucc++[x] ∧
           ∃ n : ℕ, ∃ hn : 3 ≤ n, n ≤ N ∧ ∃ f : Fin n → ContactDart P,
             (∀ i, (f i).snd = (f (finRotate n i)).fst) ∧
             Function.Injective (fun i => (f i).fst) ∧
             Set.range (fun i => (f i).fst) = contactFaceVertices P x ∧
             paths t = List.ofFn (fun i => (f i).fst) ∧
             f ⟨0,by omega⟩ = dd current ⟨0,by have := hdn current; omega⟩ ∧
             (∀ i, sphereContactArc P (f i) ⊆ frontier (contactFace P x)) ∧
             (((∀ i, Lside (f i) = contactFace P x) ∧ ∀ i, ρ.symm (f i).symm = f (finRotate n i)) ∨
              ((∀ i, Lside (f i).symm = contactFace P x) ∧ ∀ i, ρ (f i).symm = f (finRotate n i)))) ∧
         ∀ (u : LiftedVertex N) (e f : OutgoingContactDart P u),
           (ρ e.val = f.val ∨ ρ f.val = e.val) ↔
             (((code u,code e.val.snd,code f.val.snd) ∈ corners ∨
               (code u,code f.val.snd,code e.val.snd) ∈ corners) ∨
              ((code (liftedAntipode u),code (liftedAntipode e.val.snd),code (liftedAntipode f.val.snd)) ∈ corners ∨
               (code (liftedAntipode u),code (liftedAntipode f.val.snd),code (liftedAntipode e.val.snd)) ∈ corners))) ∧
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
        (∀ i : Fin L, Census.addEdge ⟨N,5,cap⟩ cycle
          (Census.boundaryEdges (List.ofFn (fun j => name (dd current j).fst)))
          (prefixes i.val) (name (f i).fst) (name (f i).snd) = some (prefixes (i.val+1))) ∧
        (prefixes L).diskEdges = (states t.succ).diskEdges ∧
        (prefixes L).edges = (states t.succ).edges ∧
        ∃ positions : List (ℕ × ℕ), Census.finishFace ⟨N,5,cap⟩ cycle (prefixes L)
          (List.ofFn (fun j => name (dd current j).fst))
          (rest.map (fun i => List.ofFn (fun j => name (dd i j).fst)))
          (name (dd current ⟨0,by omega⟩).fst) ((paths t).map name) positions (fresh t.succ) =
          some (states t.succ) := by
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
    hMinimumY,hStarY,hCount,hCorners,hSealed,hSearchStep,hTerminal,hReach,hAccept,
    hFacePairs,hUnpaired,hCodeIff,hLiftIff,hPerm,hCounts,hActive,hFreshCore,hOldLinks,hDuring⟩ :=
    exists_bounded_contact_peeling_terminal_links_with_supplied_charts P hc0 hstar hcap hfacesize hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf hMinimum
  obtain ⟨ρ,hFst,hρ,hFiber,hAnti,hLinkIff⟩ := hOldLinks
  obtain ⟨Lside,hLside,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,_hSides,_hLAnti⟩ :=
    exists_contactFace_side_map P hc0 hstar
  let Direction (t : Fin M) : Prop :=
    ∃ current : Fin A, ∃ rest : List (Fin A), waiting t.castSucc = current::rest ∧
    ∃ x : ContactFaceBase P, done t.succ = done t.castSucc++[x] ∧
    ∃ n : ℕ, ∃ hn : 3 ≤ n, n ≤ N ∧ ∃ f : Fin n → ContactDart P,
      (∀ i, (f i).snd = (f (finRotate n i)).fst) ∧
      Function.Injective (fun i => (f i).fst) ∧
      Set.range (fun i => (f i).fst) = contactFaceVertices P x ∧ paths t = List.ofFn (fun i => (f i).fst) ∧
      f ⟨0,by omega⟩ = dd current ⟨0,by have := hdn current; omega⟩ ∧
      (∀ i, sphereContactArc P (f i) ⊆ frontier (contactFace P x)) ∧
      (((∀ i, Lside (f i) = contactFace P x) ∧ ∀ i, ρ.symm (f i).symm = f (finRotate n i)) ∨
       ((∀ i, Lside (f i).symm = contactFace P x) ∧ ∀ i, ρ (f i).symm = f (finRotate n i)))
  have hRegionData (i : Fin A) : IsOpen (dS i) ∧ IsConnected (dS i) ∧
      frontier (dS i) ⊆ sphereContactTrace P ∧ interior (closure (dS i)) = dS i ∧
      ∀ j, sphereContactArc P (dd i j) ⊆ frontier (dS i) := by
    rcases hDisk i with ⟨_hHead,_hInj,_hEmbedding,hMark,_hC,_hSeg,_hT,
      _hOpenU,_hConnU,hCompactU,_hFrontU,hRegularU,_hUchar,_hUoff,_hUbounded,_hUcomp,
      hDef,ho,hconn,hFront,_hBopen,_hBsphere,_hBclock,_hHvalue,_hHopen,_hHsphere,_hHclock,_hPole⟩
    refine ⟨ho,hconn,?_,interior_closure_chart_region T (dU i) hCompactU hRegularU (dS i) hDef,?_⟩
    · rw [hFront]
      exact range_contact_marked_curve_subset_trace P (by have := hdn i; omega) (dd i) (dPhi i) hMark
    · intro j
      rw [hFront]
      exact (sphereContactArc_subset_marked_curve_iff P (by have := hdn i; omega) (dd i) (dPhi i) hMark (dd i j)).mpr
        ⟨j,Or.inl rfl⟩
  have hAllArcS (i : Fin A) (j : Fin (dn i)) : sphereContactArc P (dd i j) ⊆ closure S :=
    ((hRegionData i).2.2.2.2 j).trans (frontier_subset_closure.trans (hSub i).2)
  have hRootSet : dS root = S := hInit.2.2.2.2.2.1
  have hRegularS : interior (closure S) = S := by
    simpa only [hRootSet] using (hRegionData root).2.2.2.1
  have hTraceS : frontier S ⊆ sphereContactTrace P := by
    simpa only [hRootSet] using (hRegionData root).2.2.1
  have hQueueKeysNodup (t : Fin (M+1)) : ((states t).regions.flatMap Census.boundaryEdges).Nodup := by
    have hRecorded (i : Fin A) (hi : i ∈ waiting t) (j : Fin (dn i)) :
        sphereContactArc P (dd i j) ⊆ frontier S ∨
          ∃ x ∈ done t, sphereContactArc P (dd i j) ⊆ frontier (contactFace P x) := by
      have hArc := (hRegionData i).2.2.2.2 j
      have hArcS : sphereContactArc P (dd i j) ⊆ closure S :=
        hArc.trans (frontier_subset_closure.trans (hSub i).2)
      have hBoundary : Census.orderedPair (name (dd i j).fst) (name (dd i j).snd) ∈
          Census.boundaryEdges (List.ofFn (fun k => name (dd i k).fst)) := by
        apply (Census.mem_boundaryEdges_ofFn (fun k => name (dd i k).fst) _).mpr
        refine ⟨j,?_⟩
        exact congrArg (fun v => Census.orderedPair (name (dd i j).fst) (name v)) ((hDisk i).1 j).symm
      have hContains := (hReuse t i hi (dd i j) (hArc.trans frontier_subset_closure)).trans
        (List.contains_iff_mem.mpr hBoundary)
      have hMem := List.contains_iff_mem.mp hContains
      rcases (hRawOld t (dd i j) hArcS).mp hMem with hInitial | hProcessed
      · exact Or.inl (hfS.symm ▸ hInitial)
      · exact Or.inr hProcessed
    have hKeys := waiting_boundary_edge_keys_nodup P hc0 hstar S hRegularS hTraceS name hInjClosed
      (waiting t) (done t) dS (fun i _hi => (hRegionData i).1)
      (fun i _hi => (hRegionData i).2.2.1) (fun i _hi => (hSub i).1)
      (hState t).2.2.1 (hState t).2.2.2.2.1 dn (fun i _hi => hdn i) dd
      (fun i _hi => (hDisk i).1) (fun i _hi => (hDisk i).2.1)
      (fun i _hi => (hRegionData i).2.2.2.2) hRecorded
    rw [(hFields t).1,List.flatMap_map]
    exact hKeys
  have hDiskInventory (t : Fin (M+1)) : (states t).diskEdges =
      ((Census.initial cycle).diskEdges++(states t).faces.flatMap Census.boundaryEdges).eraseDups := by
    rw [(hFields t).2.2.1]
    exact (hFields t).2.2.2.1
  have hQueuedKeyStored (t : Fin (M+1)) (key : ℕ × ℕ)
      (hKey : key ∈ (states t).regions.flatMap Census.boundaryEdges) : key ∈ (states t).diskEdges := by
    rw [(hFields t).1,List.flatMap_map] at hKey
    obtain ⟨i,hi,hKey⟩ := List.mem_flatMap.mp hKey
    obtain ⟨j,hj⟩ := (mem_named_dart_boundaryEdges_iff P (dd i) (hDisk i).1 name key).mp hKey
    have hArc := (hRegionData i).2.2.2.2 j
    have hBoundary := (mem_named_dart_boundaryEdges_iff P (dd i) (hDisk i).1 name _).mpr ⟨j,rfl⟩
    have hContains := (hReuse t i hi (dd i j) (hArc.trans frontier_subset_closure)).trans
      (List.contains_iff_mem.mpr hBoundary)
    exact hj ▸ List.contains_iff_mem.mp hContains
  have hStepMeta (t : Fin M) :
      (∀ a b : ℕ, (a,b) ∈ (states t.succ).regions.flatMap Census.directedBoundaryEdges →
        (a,b) ∈ (states t.castSucc).regions.flatMap Census.directedBoundaryEdges ∨
          (b,a) ∈ Census.directedBoundaryEdges ((paths t).map name)) ∧
      (∀ key, key ∈ (states t.castSucc).diskEdges → key ∈ Census.boundaryEdges ((paths t).map name) →
        key ∉ (states t.succ).regions.flatMap Census.boundaryEdges) ∧
      (∀ a b, (a,b) ∈ Census.directedBoundaryEdges ((paths t).map name) →
        Census.orderedPair a b ∈ (states t.castSucc).diskEdges →
          (a,b) ∈ (states t.castSucc).regions.flatMap Census.directedBoundaryEdges) ∧
      ((Census.directedBoundaryEdges ((paths t).map name)).Nodup ∧
        ∀ a b, (a,b) ∈ Census.directedBoundaryEdges ((paths t).map name) →
          (b,a) ∉ Census.directedBoundaryEdges ((paths t).map name)) ∧ Direction t := by
    obtain ⟨current,hCurrent,rest,hQueue,x,hX,_u,_hu,p,hP,_hL,vface,hV,f,hF,hWord,
      Fface,hFace,hRest⟩ := hSteps t
    rcases hRest with ⟨_hFaceLength,q,hq,_hqBounds,s,v,hOrder,hClock,hOldFace,_hOldBoundary,
      hStrictFace,hStrictBoundary,_hClosingClock,hAllClock⟩
    dsimp only at hAllClock
    obtain ⟨_k,_ends,_m,_hm,_dg,_Φg,_cg,_Ug,_G,_Bg,_Hg,_r,_l,_a,_hEnds,hGaps,_hEntries,_hWords,
      _hMapped,hSubs,_hDisjoint,_hOpenCover,_hComponents,_hClosedCover,children,hChildren,
      hWaiting,hDone,hQueueWords⟩ := hAllClock
    let word := (paths t).map name
    let boundary := List.ofFn (fun j => name (dd current j).fst)
    let remaining := rest.map (fun i => List.ofFn (fun j => name (dd i j).fst))
    let visits := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i.succ))
    have hNamedWord : word = List.ofFn (fun i => name (f i).fst) := by
      change (paths t).map name = _
      rw [hWord,List.map_ofFn]
      rfl
    have hWL : word.length = p.length := by rw [hNamedWord,List.length_ofFn]
    have hBL : boundary.length = dn current := List.length_ofFn
    have hBpos : 0 < boundary.length := by rw [hBL]; omega
    have hFpos : 0 < word.length := by have := hP.2.2.1; omega
    have hFirst : word[0]'hFpos = boundary[0]'hBpos := by
      rw [List.getElem_of_eq hNamedWord,List.getElem_ofFn,List.getElem_ofFn]
      exact congrArg (fun e : ContactDart P => name e.fst) hF.2.2
    have hTake : word.take 1 = [name (dd current ⟨0,by omega⟩).fst] := by
      apply List.ext_getElem
      · rw [List.length_take,List.length_singleton,Nat.min_eq_left (by omega : 1 ≤ word.length)]
      · intro i _hi hi'
        have hi0 : i = 0 := by
          have hi' : i < 1 := by simpa only [List.length_singleton] using hi'
          omega
        subst i
        simpa only [List.getElem_take,List.getElem_cons_zero,boundary,List.getElem_ofFn] using hFirst
    have hQueueBefore : (states t.castSucc).regions = boundary::remaining := by
      rw [(hFields t.castSucc).1,hQueue,List.map_cons]
    have hQueueAfter : (states t.succ).regions =
        Census.gapBoundaryWords boundary (word++word.take 1) visits++remaining := by
      rw [(hFields t.succ).1,Census.gapBoundaryWords_nat]
      have h := hQueueWords name
      simp only [List.map_ofFn,List.map_append,List.map_singleton,Function.comp_def] at h
      rw [← hNamedWord,← hTake] at h
      exact h
    have hVisitOrder : visits.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) :=
      Census.shifted_visits_ordered (fun i => (s i).val) (fun i => (v i).val)
        p.length (dn current) hStrictFace hStrictBoundary
    have hVisitName (i : Fin q) :
        word[(s i).val]'(by rw [hWL]; exact (s i).isLt) =
          boundary[(v i).val]'(by rw [hBL]; exact (v i).isLt) := by
      rw [List.getElem_of_eq hNamedWord,List.getElem_ofFn,List.getElem_ofFn]
      exact congrArg name (contact_dart_fst_eq_of_marked_clock P f (dd current) Fface (dPhi current)
        hFace.2.1 (hDisk current).2.2.2.1 (s i) (v i) (hClock i))
    have hBounds (entry : ℕ × ℕ) (he : entry ∈ visits) : entry.1 ≤ word.length ∧ entry.2 ≤ boundary.length := by
      rcases Census.mem_shifted_visits_cases (fun i => (s i).val) (fun i => (v i).val)
        p.length (dn current) entry he with ⟨i,_hi,heq⟩ | heq
      · rw [← heq,hWL,hBL]
        exact ⟨(s i).isLt.le,(v i).isLt.le⟩
      · rw [← heq,hWL,hBL]
        exact ⟨le_refl _,le_refl _⟩
    have hMatch (entry : ℕ × ℕ) (he : entry ∈ visits) :
        (boundary++boundary.take 1)[entry.2]'(by
          have := (hBounds entry he).2
          rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) =
        (word++word.take 1)[entry.1]'(by
          have := (hBounds entry he).1
          rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; omega) := by
      rcases Census.mem_shifted_visits_cases (fun i => (s i).val) (fun i => (v i).val)
        p.length (dn current) entry he with ⟨i,_hi,heq⟩ | heq
      · subst entry
        have hb := Census.getElem_append_take_one_eq_mod boundary hBpos (v i).val (by rw [hBL]; exact (v i).isLt.le)
        have hf := Census.getElem_append_take_one_eq_mod word hFpos (s i).val (by rw [hWL]; exact (s i).isLt.le)
        have hb' : (boundary++boundary.take 1)[(v i).val]'(by
            rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; have := (v i).isLt; rw [hBL]; omega) =
            boundary[(v i).val]'(by rw [hBL]; exact (v i).isLt) := by
          simpa only [Nat.mod_eq_of_lt (show (v i).val < boundary.length by rw [hBL]; exact (v i).isLt)] using hb
        have hf' : (word++word.take 1)[(s i).val]'(by
            rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; have := (s i).isLt; rw [hWL]; omega) =
            word[(s i).val]'(by rw [hWL]; exact (s i).isLt) := by
          simpa only [Nat.mod_eq_of_lt (show (s i).val < word.length by rw [hWL]; exact (s i).isLt)] using hf
        exact hb'.trans ((hVisitName i).symm.trans hf'.symm)
      · subst entry
        have hb := Census.getElem_append_take_one_eq_mod boundary hBpos boundary.length le_rfl
        have hf := Census.getElem_append_take_one_eq_mod word hFpos word.length le_rfl
        have hb' : (boundary++boundary.take 1)[boundary.length]'(by
            rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) = boundary[0]'hBpos := by
          simpa only [Nat.mod_self] using hb
        have hf' : (word++word.take 1)[word.length]'(by
            rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; omega) = word[0]'hFpos := by
          simpa only [Nat.mod_self] using hf
        simpa only [hBL,hWL] using hb'.trans (hFirst.symm.trans hf'.symm)
    have hInj : Function.Injective (fun i => (f i).fst) := by
      intro i j hij
      apply hV.2.1
      exact (hF.1 i).1.symm.trans (hij.trans (hF.1 j).1)
    have hRange : Set.range (fun i => (f i).fst) = contactFaceVertices P x :=
      (congrArg Set.range (funext (fun i => (hF.1 i).1))).trans hV.2.2.1
    have hFaceMem (i : Fin p.length) : vface i ∈ contactFaceVertices P x :=
      hV.2.2.1 ▸ Set.mem_range_self i
    have hArc (i : Fin p.length) : sphereContactArc P (f i) ⊆ frontier (contactFace P x) := by
      apply (sphereContactArc_subset_frontier_iff_endpoints P hc0 hstar x (f i)).mpr
      exact ⟨(hF.1 i).1.symm ▸ hFaceMem i,(hF.1 i).2.symm ▸ hFaceMem (finRotate p.length i)⟩
    have hFaceArcParent (i : Fin p.length) : sphereContactArc P (f i) ⊆ closure (dS current) :=
      (hArc i).trans (frontier_subset_closure.trans hX.2.2.1)
    have hFaceArcS (i : Fin p.length) : sphereContactArc P (f i) ⊆ closure S :=
      (hFaceArcParent i).trans (hSub current).2
    have hFaceFirst (i : Fin p.length) : liftedSpherePoint P (f i).fst ∈ closure S :=
      hFaceArcS i (fst_mem_sphereContactArc P (f i))
    have hFaceSecond (i : Fin p.length) : liftedSpherePoint P (f i).snd ∈ closure S :=
      hFaceArcS i (snd_mem_sphereContactArc P (f i))
    have hDiskFirst (i : Fin A) (j : Fin (dn i)) : liftedSpherePoint P (dd i j).fst ∈ closure S :=
      hAllArcS i j (fst_mem_sphereContactArc P (dd i j))
    have hDiskSecond (i : Fin A) (j : Fin (dn i)) : liftedSpherePoint P (dd i j).snd ∈ closure S :=
      hAllArcS i j (snd_mem_sphereContactArc P (dd i j))
    have hCurrentMem : current ∈ waiting t.castSucc := hQueue.symm ▸ List.mem_cons_self ..
    have hOldBoundary (i : Fin p.length)
        (hKey : Census.orderedPair (name (f i).fst) (name (f i).snd) ∈ (states t.castSucc).diskEdges) :
        Census.orderedPair (name (f i).fst) (name (f i).snd) ∈ Census.boundaryEdges boundary := by
      have h := (hReuse t.castSucc current hCurrentMem (f i) (hFaceArcParent i)).symm.trans
        (List.contains_iff_mem.mpr hKey)
      exact List.contains_iff_mem.mp h
    have hConsume (key : ℕ × ℕ) (hStored : key ∈ (states t.castSucc).diskEdges)
        (hFaceKey : key ∈ Census.boundaryEdges word) :
        key ∉ (states t.succ).regions.flatMap Census.boundaryEdges := by
      rw [hNamedWord] at hFaceKey
      obtain ⟨i,hiKey⟩ := (mem_named_dart_boundaryEdges_iff P f hF.2.1 name key).mp hFaceKey
      have hParentKey : key ∈ Census.boundaryEdges boundary :=
        hiKey ▸ hOldBoundary i (hiKey.symm ▸ hStored)
      obtain ⟨j,hjKey⟩ := (mem_named_dart_boundaryEdges_iff P (dd current) (hDisk current).1 name key).mp hParentKey
      have hEqParent := sphereContactArc_eq_of_ordered_names_eq P name _ hInjClosed (f i) (dd current j)
        (hFaceFirst i) (hFaceSecond i) (hDiskFirst current j) (hDiskSecond current j) (hiKey.trans hjKey.symm)
      have hParentArc : sphereContactArc P (f i) ⊆ frontier (dS current) :=
        hEqParent.symm ▸ (hRegionData current).2.2.2.2 j
      intro hNext
      rw [(hFields t.succ).1,List.flatMap_map] at hNext
      obtain ⟨next,hNextMem,hNextKey⟩ := List.mem_flatMap.mp hNext
      rw [hWaiting,List.mem_append] at hNextMem
      rcases hNextMem with hChild | hRest
      · obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hChild
        obtain ⟨k,hkKey⟩ := (mem_named_dart_boundaryEdges_iff P (dd (children c)) (hDisk (children c)).1 name key).mp hNextKey
        have hEqChild := sphereContactArc_eq_of_ordered_names_eq P name _ hInjClosed (f i) (dd (children c) k)
          (hFaceFirst i) (hFaceSecond i) (hDiskFirst (children c) k) (hDiskSecond (children c) k) (hiKey.trans hkKey.symm)
        have hChildSet : dS (children c) = _G c := (hChildren c).2.2.2.2.2.1
        have hChildArc : sphereContactArc P (f i) ⊆ frontier (_G c) :=
          hEqChild.symm ▸ (hChildSet ▸ (hRegionData (children c)).2.2.2.2 k)
        obtain ⟨_hLen,_hLt,_hR,_hL,_hA,_hCurve,_hArc,_hMeet,hDisjoint,_hDisjoint',_hWord⟩ := hGaps c
        have hDisjointFace : Disjoint (contactFace P x) (_G c) :=
          (hDisjoint.mono_right subset_closure).symm
        exact contact_edge_consumed_at_shared_parent_boundary P hc0 hstar (dS current) (_G c)
          (hRegionData current).2.2.2.1 (hChildSet ▸ (hRegionData (children c)).1) (hRegionData current).2.2.1
          (hChildSet ▸ (hRegionData (children c)).2.2.1) x hX.2.1 (hSubs c).1 hDisjointFace
          (f i) hParentArc (hArc i) hChildArc
      · have hNodup := hQueueKeysNodup t.castSucc
        rw [hQueueBefore,List.flatMap_cons] at hNodup
        have hRestKey : key ∈ remaining.flatMap Census.boundaryEdges :=
          List.mem_flatMap.mpr ⟨List.ofFn (fun j => name (dd next j).fst),List.mem_map.mpr ⟨next,hRest,rfl⟩,hNextKey⟩
        exact (List.nodup_append.mp hNodup).2.2 key hParentKey key hRestKey rfl
    have hClockVertices (i : Fin q) : (f (s i)).fst = (dd current (v i)).fst :=
      contact_dart_fst_eq_of_marked_clock P f (dd current) Fface (dPhi current)
        hFace.2.1 (hDisk current).2.2.2.1 (s i) (v i) (hClock i)
    have hOldVertices (i : Fin p.length)
        (hi : (f i).fst ∈ Set.range (fun j => (dd current j).fst)) : ∃ j, s j = i :=
      (boundary_vertex_iff_old_visit P (by omega : 0 < dn current) f (dd current) (hDisk current).1
        Fface (dPhi current) hFace.2.1 (hDisk current).2.2.2.1 s hOldFace i).mp hi
    have hOldDirection (a b : ℕ) (hEdge : (a,b) ∈ Census.directedBoundaryEdges word)
        (hStored : Census.orderedPair a b ∈ (states t.castSucc).diskEdges) :
        (a,b) ∈ (states t.castSucc).regions.flatMap Census.directedBoundaryEdges := by
      rw [hNamedWord,Census.directedBoundaryEdges_ofFn,List.mem_ofFn] at hEdge
      obtain ⟨i,hiPair⟩ := hEdge
      have hiPair' : (name (f i).fst,name (f i).snd) = (a,b) := by
        have hNamedHead : (name (f i).fst,name (f i).snd) =
            (name (f i).fst,name (f (finRotate p.length i)).fst) :=
          Prod.ext rfl (congrArg name (hF.2.1 i))
        exact hNamedHead.trans hiPair
      have hiKey := congrArg (fun p : ℕ × ℕ => Census.orderedPair p.1 p.2) hiPair'
      have hParentKey := hOldBoundary i (hiKey.symm ▸ hStored)
      obtain ⟨j,hjKey⟩ := (mem_named_dart_boundaryEdges_iff P (dd current) (hDisk current).1 name _).mp hParentKey
      have hCases := contactDart_eq_or_symm_of_ordered_names_eq P name _ hInjClosed (f i) (dd current j)
        (hFaceFirst i) (hFaceSecond i) (hDiskFirst current j) (hDiskSecond current j) hjKey.symm
      have hEdgeVertices :
          ((f i).fst = (dd current j).fst ∧ (f (finRotate p.length i)).fst = (dd current (finRotate (dn current) j)).fst) ∨
          ((f i).fst = (dd current (finRotate (dn current) j)).fst ∧ (f (finRotate p.length i)).fst = (dd current j).fst) := by
        rcases hCases with h | h
        · exact Or.inl ⟨congrArg (fun e : ContactDart P => e.fst) h,
            (hF.2.1 i).symm.trans ((congrArg (fun e : ContactDart P => e.snd) h).trans ((hDisk current).1 j))⟩
        · exact Or.inr ⟨(congrArg (fun e : ContactDart P => e.fst) h).trans ((hDisk current).1 j),
            (hF.2.1 i).symm.trans (congrArg (fun e : ContactDart P => e.snd) h)⟩
      have hOrientation := cyclic_shared_edge_orientation (hdn current) hP.2.2.1 hq
        (fun j => (dd current j).fst) (fun i => (f i).fst) (hDisk current).2.1 s v
        hOrder.1 hOrder.2.1 hOrder.2.2.1 hOrder.2.2.2.1 hOrder.2.2.2.2.1 hOrder.2.2.2.2.2
        hClockVertices hOldVertices i j hEdgeVertices
      have hBoundaryEdge : (name (f i).fst,name (f i).snd) ∈ Census.directedBoundaryEdges boundary := by
        rw [Census.directedBoundaryEdges_ofFn,List.mem_ofFn]
        refine ⟨j,?_⟩
        exact Prod.ext (congrArg name hOrientation.1.symm)
          (congrArg name (hOrientation.2.symm.trans (hF.2.1 i).symm))
      rw [hQueueBefore,List.flatMap_cons,List.mem_append]
      exact Or.inl (hiPair' ▸ hBoundaryEdge)
    have hNameInj : Function.Injective (fun i => name (f i).fst) := by
      intro i j h
      exact hInj (hInjClosed (hFaceFirst i) (hFaceFirst j) h)
    have hSimple : (Census.directedBoundaryEdges word).Nodup ∧
        ∀ a b, (a,b) ∈ Census.directedBoundaryEdges word → (b,a) ∉ Census.directedBoundaryEdges word := by
      rw [hNamedWord]
      exact ⟨Census.directedBoundaryEdges_ofFn_nodup _ hNameInj,
        Census.not_mem_reverse_directedBoundaryEdges_ofFn hP.2.2.1 _ hNameInj⟩
    refine ⟨?_,hConsume,hOldDirection,hSimple,?_⟩
    · intro a b hEdge
      rw [hQueueAfter,List.flatMap_append,List.mem_append] at hEdge
      rcases hEdge with hGap | hRest
      · rcases Census.directedBoundaryEdges_gapBoundaryWords_subset boundary word hBpos hFpos
          visits hVisitOrder hBounds hMatch a b hGap with hOld | hFace
        · exact Or.inl (by rw [hQueueBefore,List.flatMap_cons,List.mem_append]; exact Or.inl hOld)
        · exact Or.inr hFace
      · exact Or.inl (by rw [hQueueBefore,List.flatMap_cons,List.mem_append]; exact Or.inr hRest)
    · exact ⟨current,rest,hQueue,x,hDone,p.length,hP.2.2.1,hP.2.2.2.1,f,hF.2.1,hInj,hRange,hWord,hF.2.2,hArc,
        contactFace_word_direction_dichotomy P hc0 hstar ρ hρ Lside hLside x hP.2.2.1 f hF.2.1 hInj hArc⟩
  have hOrigin := Census.directedBoundaryEdge_origin_of_steps (fun t => (states t).regions)
    (fun t => (paths t).map name) (fun t => (hStepMeta t).1)
  have hQueueOrigin : ∀ t : Fin (M+1), ∀ a b : ℕ,
      (a,b) ∈ (states t).regions.flatMap Census.directedBoundaryEdges →
        (a,b) ∈ Census.directedBoundaryEdges (List.range (2*cycle)) ∨
          (b,a) ∈ (states t).faces.flatMap Census.directedBoundaryEdges := by
    intro t a b hEdge
    have h := hOrigin t a b hEdge
    rw [hInitial] at h
    change (a,b) ∈ Census.directedBoundaryEdges (List.range (2*cycle))++[] ∨
      (b,a) ∈ ((List.ofFn (fun t => (paths t).map name)).take t.val).flatMap Census.directedBoundaryEdges at h
    rw [List.append_nil] at h
    rw [← (hFields t).2.2.1] at h
    exact h
  have hFaceZero : (states 0).faces = [] := by rw [hInitial]; rfl
  have hQueueZero : (states 0).regions = [List.range (2*cycle)] := by rw [hInitial]; rfl
  have hFaceStep (t : Fin M) : (states t.succ).faces = (states t.castSucc).faces++[(paths t).map name] := by
    rw [(hFields t.succ).2.2.1,(hFields t.castSucc).2.2.1]
    change (List.ofFn (fun t => (paths t).map name)).take (t.val+1) =
      (List.ofFn (fun t => (paths t).map name)).take t.val++[(paths t).map name]
    rw [List.take_succ_eq_append_getElem (by simpa only [List.length_ofFn] using t.isLt),List.getElem_ofFn]
  have hStored (t : Fin (M+1)) (a b : ℕ)
      (h : (a,b) ∈ (states t).regions.flatMap Census.directedBoundaryEdges ∨
        (a,b) ∈ (states t).faces.flatMap Census.directedBoundaryEdges) :
      Census.orderedPair a b ∈ (states t).diskEdges := by
    rcases h with h | h
    · exact hQueuedKeyStored t _
        (Census.orderedPair_mem_flatMap_boundaryEdges_of_mem_flatMap_directedBoundaryEdges _ a b h)
    · have hKey := Census.orderedPair_mem_flatMap_boundaryEdges_of_mem_flatMap_directedBoundaryEdges _ a b h
      rw [hDiskInventory,List.mem_eraseDups]
      exact List.mem_append_right _ hKey
  have hInitialStored (t : Fin (M+1)) (key : ℕ × ℕ)
      (h : key ∈ Census.boundaryEdges (List.range (2*cycle))) : key ∈ (states t).diskEdges := by
    rw [hDiskInventory,List.mem_eraseDups]
    exact List.mem_append_left _ h
  have hTraceInvariants := Census.directed_trace_invariants (fun t => (states t).regions)
    (fun t => (states t).faces) (fun t => (paths t).map name) (fun t => (states t).diskEdges)
    (List.range (2*cycle)) hQueueZero hFaceZero hFaceStep (fun t => (hStepMeta t).1)
    (fun t => (hStepMeta t).2.1) (fun t => (hStepMeta t).2.2.1) hStored hInitialStored
    (fun t => (hStepMeta t).2.2.2.1)
  have hDirections : ∀ t, Direction t := fun t => (hStepMeta t).2.2.2.2
  have hRawMeaning (a b : ℕ)
      (hMem : (a,b) ∈ (states (Fin.last M)).faces.flatMap Census.directedBoundaryEdges) :
      ∃ e : ContactDart P, name e.fst = a ∧ name e.snd = b ∧ sphereContactArc P e ⊆ closure S := by
    rw [(hFields (Fin.last M)).2.2.1] at hMem
    change (a,b) ∈ ((List.ofFn (fun t => (paths t).map name)).take M).flatMap Census.directedBoundaryEdges at hMem
    rw [List.take_of_length_le (by rw [List.length_ofFn])] at hMem
    obtain ⟨word,hWord,hEdge⟩ := List.mem_flatMap.mp hMem
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hWord
    obtain ⟨_current,_rest,_hQueue,x,hDone,n,_hn,_hCap,f,hHead,_hInj,_hRange,hWord,_hFirst,hArc,_hDirection⟩ := hDirections t
    have hNamed : (paths t).map name = List.ofFn (fun i => name (f i).fst) := by
      rw [hWord,List.map_ofFn]
      rfl
    rw [hNamed] at hEdge
    obtain ⟨i,hi0,hi1⟩ := (mem_named_directed_dart_edges_iff P f hHead name a b).mp hEdge
    have hx : x ∈ done t.succ := hDone.symm ▸ List.mem_append_right _ (List.mem_singleton_self _)
    have hFaceSub : contactFace P x ⊆ S := (hState t.succ).2.2.2.1 x hx
    exact ⟨f i,hi0,hi1,(hArc i).trans (frontier_subset_closure.trans (closure_mono hFaceSub))⟩
  have hNoLoop (a b : ℕ) (hMem : (a,b) ∈ (states (Fin.last M)).faces.flatMap Census.directedBoundaryEdges) :
      Census.quotient cycle a ≠ Census.quotient cycle b := by
    obtain ⟨e,he0,he1,_heArc⟩ := hRawMeaning a b hMem
    have h := hLoopFalse e
    rw [he0,he1] at h
    exact Nat.ne_of_beq_eq_false h
  have hRawAlias (a b c d : ℕ)
      (hMem : (a,b) ∈ (states (Fin.last M)).faces.flatMap Census.directedBoundaryEdges)
      (hMem' : (c,d) ∈ (states (Fin.last M)).faces.flatMap Census.directedBoundaryEdges)
      (hKey : Census.orderedPair (Census.quotient cycle a) (Census.quotient cycle b) =
        Census.orderedPair (Census.quotient cycle c) (Census.quotient cycle d)) :
      Census.orderedPair a b = Census.orderedPair c d ∨
        (Census.orderedPair a b ∈ (Census.initial cycle).diskEdges ∧
          Census.orderedPair c d ∈ (Census.initial cycle).diskEdges) := by
    obtain ⟨e,he0,he1,heArc⟩ := hRawMeaning a b hMem
    obtain ⟨f,hf0,hf1,hfArc⟩ := hRawMeaning c d hMem'
    have hProjective : Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) =
        Census.orderedPair (Census.quotient cycle (name f.fst)) (Census.quotient cycle (name f.snd)) := by
      simpa only [he0,he1,hf0,hf1] using hKey
    simpa only [he0,he1,hf0,hf1] using hAlias e f heArc hfArc hProjective
  have hGluedNodup :
      ((Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.directedBoundaryEdges).Nodup :=
    Census.gluedFaceWords_directed_edges_nodup cycle hn (states (Fin.last M)).faces
      (hTraceInvariants (Fin.last M)).2.1 hNoLoop hRawAlias (hTraceInvariants (Fin.last M)).2.2.2
  have hGluedUnique (u v : ℕ × Bool)
      (hEdge : (u,v) ∈ (Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.directedBoundaryEdges) :
      ∃! a : ℕ × Bool, (u,a,v) ∈
        (Census.gluedFaceWords cycle (states (Fin.last M)).faces).flatMap Census.cyclicCorners :=
    Census.existsUnique_cyclicCorners_predecessor _ hGluedNodup u v hEdge
  have hLinks :
let cornerWords := (states (Fin.last M)).faces.map (fun word =>
         word.map (fun j => (Census.quotient cycle j,Census.sheet cycle j)))
       let corners := cornerWords.flatMap Census.cyclicCorners
       let code := fun v : LiftedVertex N => Census.encodeLiftedVertex (signed v)
       ∃ ρ : Equiv.Perm (ContactDart P),
         (∀ e, (ρ e).fst = e.fst) ∧
         (∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
           0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
           ∀ g : ContactDart P, g.fst = e.fst →
             contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f)) ∧
         (∀ u : LiftedVertex N, u ∈ (liftedContactGraph P.val).support →
           ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n ≃ OutgoingContactDart P u,
             ∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
         (∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e)) ∧
         (∃ Lside : ContactDart P → Set (UnitSphere (Space 3)),
           (∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), Lside e = C ↔
             C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
             ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
           ∀ t : Fin M, ∃ current : Fin A, ∃ rest : List (Fin A),
             waiting t.castSucc = current::rest ∧
           ∃ x : ContactFaceBase P, done t.succ = done t.castSucc++[x] ∧
           ∃ n : ℕ, ∃ hn : 3 ≤ n, n ≤ N ∧ ∃ f : Fin n → ContactDart P,
             (∀ i, (f i).snd = (f (finRotate n i)).fst) ∧
             Function.Injective (fun i => (f i).fst) ∧
             Set.range (fun i => (f i).fst) = contactFaceVertices P x ∧
             paths t = List.ofFn (fun i => (f i).fst) ∧
             f ⟨0,by omega⟩ = dd current ⟨0,by have := hdn current; omega⟩ ∧
             (∀ i, sphereContactArc P (f i) ⊆ frontier (contactFace P x)) ∧
             (((∀ i, Lside (f i) = contactFace P x) ∧ ∀ i, ρ.symm (f i).symm = f (finRotate n i)) ∨
              ((∀ i, Lside (f i).symm = contactFace P x) ∧ ∀ i, ρ (f i).symm = f (finRotate n i)))) ∧
         ∀ (u : LiftedVertex N) (e f : OutgoingContactDart P u),
           (ρ e.val = f.val ∨ ρ f.val = e.val) ↔
             (((code u,code e.val.snd,code f.val.snd) ∈ corners ∨
               (code u,code f.val.snd,code e.val.snd) ∈ corners) ∨
              ((code (liftedAntipode u),code (liftedAntipode e.val.snd),code (liftedAntipode f.val.snd)) ∈ corners ∨
               (code (liftedAntipode u),code (liftedAntipode f.val.snd),code (liftedAntipode e.val.snd)) ∈ corners)) := by
    exact ⟨ρ,hFst,hρ,hFiber,hAnti,⟨Lside,hLside,hDirections⟩,hLinkIff⟩
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse,
    hMinimumY,hStarY,hCount,hCorners,hSealed,hSearchStep,hTerminal,hReach,hAccept,
    hFacePairs,hUnpaired,hCodeIff,hLiftIff,hPerm,hCounts,hActive,hFreshCore,hQueueKeysNodup,hQueueOrigin,hTraceInvariants,hGluedNodup,hGluedUnique,hLinks,hDuring⟩

end LinePackings
