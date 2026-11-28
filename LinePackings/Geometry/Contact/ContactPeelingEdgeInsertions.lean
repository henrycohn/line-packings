module

public import LinePackings.Geometry.Contact.ContactPeelingEdgeStates
public import LinePackings.Census.ContactEdgeInsertion
public import LinePackings.Geometry.SignedLabelWalks

/-! # Every actual face edge passes the original edge-insertion routine

The same original geometry, names, normalized packing and raw states are
retained. The original shortest-cut premise transports to the normalized
graph. Exact addEdge execution is proved along the whole actual face,
including the closing edge, at degree five and the literal path cutoff.
Corner and finishFace/search acceptance remain separate proof tasks.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_contact_peeling_edge_insertions_with_supplied_charts {N cycle : ℕ} (P : LinePacking 3 N)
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
  have hcycle : 2 ≤ cycle := by omega
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse⟩ :=
    exists_contact_peeling_edge_states_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf
  let trace := (List.ofFn paths).flatten
  have hSheetUsed (v : LiftedVertex N)
      (hv : v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace) :
      Census.sheet cycle (name v) = v.2.xor (ε v.1) := by
    have h := (hRepresent v hv).2
    rw [hSigned] at h
    exact h.symm
  let I : (liftedContactGraph P.val) ≃g (liftedContactGraph Y) := {
    signed with
    map_rel_iff' := by
      intro u v
      rw [hSigned u,hSigned v]
      exact hYAdj u v }
  have hMinimumY : ∀ v : LiftedVertex N,
      ∀ p : (liftedContactGraph Y).Walk v (liftedAntipode v), cycle ≤ p.length :=
    minimum_antipodal_walk_length_transport I hSignedAnti cycle hMinimum
  have hStarY : StrictContactStars Y := by
    have hDesc : Y = fun i => signValue (ε (ν.symm i)) • P.val (ν.symm i) := funext hYdesc
    rw [hDesc]
    exact strictContactStars_signs_reindex ν.symm (fun i => signValue (ε (ν.symm i)))
      (fun _ => signValue_unit _) hstar
  have hcY : 0 < coherence Y := hYCoherence.symm ▸ hc0
  have hDuring (t : Fin M) :
      ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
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
    obtain ⟨current,hCurrent,rest,hQueue,x,hX,_u,_hu,p,hP,hL0,_v,_hV,f,hF,hWord,Fface,hFace,_hRest⟩ := hSteps t
    let L := p.length
    let raw (i : Fin L) := Census.orderedPair (name (f i).fst) (name (f i).snd)
    let word := List.ofFn raw
    let base := states t.castSucc
    let boundary := Census.boundaryEdges (List.ofFn (fun j => name (dd current j).fst))
    let prefixes (r : ℕ) := Census.edgePrefix cycle base word r
    have hHead : ∀ i, (f i).snd = (f (finRotate L i)).fst := hF.2.1
    have hArc (i : Fin L) : sphereContactArc P (f i) ⊆ closure (dS current) := by
      have hIn := (sphereContactArc_subset_marked_curve_iff P hL0 f Fface hFace.2.1 (f i)).mpr ⟨i,Or.inl rfl⟩
      exact (hFace.2.2.1 ▸ hIn).trans (frontier_subset_closure.trans hX.2.2.1)
    have hNames : (paths t).map name = List.ofFn (fun i => name (f i).fst) := by
      rw [hWord,List.map_ofFn]
      rfl
    have hWordEdges : Census.boundaryEdges ((paths t).map name) = word := by
      rw [hWord,Census.boundaryEdges_ofFn_map]
      apply congrArg List.ofFn
      funext i
      rw [← hHead i]
    have hTrace (i : Fin L) : (f i).fst ∈ trace := by
      have hi : (f i).fst ∈ paths t := by
        rw [hWord]
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      exact List.mem_flatten.mpr ⟨paths t,List.mem_ofFn.mpr ⟨t,rfl⟩,hi⟩
    have hWordReal : Census.RealizesContactEdges Y (word.map (Census.edgeCode cycle)) := by
      have h := Census.realizes_boundaryEdge_codes hYPacking.1 hcY ν ε name (fun v => (hAll v).1)
        (fun u v h => (hYAdj u v).mpr h) f hHead
        (fun i => hSheetUsed (f i).fst (Or.inr (hTrace i)))
      rw [← hNames,hWordEdges] at h
      exact h
    let q (i : Fin L) := Census.quotient cycle (name (f i).fst)
    have hQ : Function.Injective q := by
      have h := hQuotientNodup t
      rw [hWord,List.map_ofFn] at h
      exact List.nodup_ofFn.mp h
    have hKey : Function.Injective (fun i => Census.orderedPair
        (Census.edgeCode cycle (raw i)).first (Census.edgeCode cycle (raw i)).second) := by
      have hFun : (fun i => Census.orderedPair (Census.edgeCode cycle (raw i)).first
          (Census.edgeCode cycle (raw i)).second) =
          (fun i => Census.orderedPair (q i) (q (finRotate L i))) := by
        funext i
        dsimp only [raw]
        rw [Census.edgeCode_endpoints,hHead i]
      rw [hFun]
      exact Census.cyclic_edge_keys_injective hP.2.2.1 q hQ
    have hCurrentMem : current ∈ waiting t.castSucc := hQueue.symm ▸ List.mem_cons_self
    have hClosure : ∀ a ∈ base.diskEdges, Census.edgeCode cycle a ∈ base.edges := by
      intro a ha
      rw [(hFields t.castSucc).2.2.2.1] at ha
      have hRaw := List.mem_eraseDups.mp ha
      rw [(hFields t.castSucc).2.2.2.2]
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,hRaw,rfl⟩)
    have hReuseWord (i : Fin L) (hi : raw i ∈ base.diskEdges) : raw i ∈ boundary := by
      have hEq := hReuse t.castSucc current hCurrentMem (f i) (hArc i)
      exact List.contains_iff_mem.mp (hEq ▸ List.contains_iff_mem.mpr hi)
    have hProjectiveWord (i : Fin L) (hi : Census.orderedPair (Census.edgeCode cycle (raw i)).first
        (Census.edgeCode cycle (raw i)).second ∈ base.edges.map (fun e => Census.orderedPair e.first e.second)) :
        raw i ∈ base.diskEdges := by
      have hPair : Census.orderedPair (Census.quotient cycle (name (f i).fst))
          (Census.quotient cycle (name (f i).snd)) ∈ base.edges.map (fun e => Census.orderedPair e.first e.second) := by
        simpa only [raw,Census.edgeCode_endpoints] using hi
      exact (hProjectiveMem t.castSucc (f i) ((hArc i).trans (hSub current).2)).mp hPair
    have hAdd (i : Fin L) : Census.addEdge ⟨N,5,8⟩ cycle boundary (prefixes i.val)
        (name (f i).fst) (name (f i).snd) = some (prefixes (i.val+1)) :=
      Census.addEdge_edgePrefix hYPacking.1 hcY hYPacking.coherence_lt_one cycle hcycle hMinimumY
        base boundary raw (hStateProps t.castSucc).2.2.1 hWordReal (hStateProps t.castSucc).2.2.2.1
        hClosure hKey hReuseWord hProjectiveWord i _ _ rfl
    have hZero : prefixes 0 = base := Census.edgePrefix_zero cycle base word
      (hStateProps t.castSucc).1 (hStateProps t.castSucc).2.1
    let z : Fin L := ⟨0,by have := hP.2.2.1; omega⟩
    have hCurrentHead : ∀ j, (dd current j).snd = (dd current (finRotate (dn current) j)).fst :=
      (hDisk current).1
    have hBoundaryZero : raw z ∈ boundary := by
      apply (Census.mem_boundaryEdges_ofFn (fun j => name (dd current j).fst) (raw z)).mpr
      refine ⟨⟨0,by omega⟩,?_⟩
      dsimp only [raw,z]
      rw [hF.2.2,hCurrentHead]
    have hOldZero : raw z ∈ base.diskEdges := by
      have hEq := hReuse t.castSucc current hCurrentMem (f z) (hArc z)
      exact List.contains_iff_mem.mp (hEq.symm ▸ List.contains_iff_mem.mpr hBoundaryZero)
    have hOne : prefixes 1 = base := by
      have hi : 0 < word.length := by dsimp only [word]; rw [List.length_ofFn]; exact z.isLt
      have hIndex : word[0] = raw z := by dsimp only [word]; rw [List.getElem_ofFn]
      have hSame := Census.edgePrefix_succ_of_old cycle base word 0 hi
        (by rw [hIndex]; change raw z ∈ (prefixes 0).diskEdges; rw [hZero]; exact hOldZero)
        (by rw [hIndex]; change Census.edgeCode cycle (raw z) ∈ (prefixes 0).edges; rw [hZero]; exact hClosure _ hOldZero)
      exact hSame.trans hZero
    have hFull : word.take L = word := by
      have hLength : word.length = L := List.length_ofFn
      rw [← hLength,List.take_length]
    refine ⟨current,hCurrent,rest,hQueue,p.length,hP.2.2.1,f,hHead,hWord,hF.2.2,hArc,hZero,hOne,
      (fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩),?_,hAdd,?_,?_⟩
    · intro r
      exact ⟨Census.edgePrefix_realizes cycle base word (hStateProps t.castSucc).2.2.1 hWordReal r,
        (Census.edgePrefix_nodup cycle base word r).1,(Census.edgePrefix_nodup cycle base word r).2,
        Census.edgePrefix_nodup_endpointPairs cycle base word hcY (hStateProps t.castSucc).2.2.1 hWordReal
          (hStateProps t.castSucc).2.2.2.1 r⟩
    · have h := (hStateSteps t).1
      rw [hWordEdges] at h
      change (base.diskEdges++word.take L).eraseDups = _
      rw [hFull]
      exact h.symm
    · have h := (hStateSteps t).2
      rw [hWordEdges] at h
      change (base.edges++(word.take L).map (Census.edgeCode cycle)).eraseDups = _
      rw [hFull]
      exact h.symm
  refine ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse,
    hMinimumY,hStarY,hDuring⟩

theorem exists_contact_peeling_edge_insertions {N cycle : ℕ} (P : LinePacking 3 N)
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
    exists_contact_peeling_edge_insertions_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf hMinimum
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩

end LinePackings
