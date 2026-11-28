module

public import LinePackings.Geometry.Peeling.BoundedContactPeelingSearch
public import LinePackings.Census.CompleteSignedContacts
public import LinePackings.Geometry.Contact.ContactFaceTerminalPairs
public import LinePackings.Geometry.Contact.ContactCoreLabelCount

/-! # Bounded contact peeling for an arbitrary number of lines: terminal -/

public section

namespace LinePackings

open scoped OnePoint Classical

theorem exists_bounded_contact_peeling_terminal_recovery_with_supplied_charts {N cap cycle : ℕ} (P : LinePacking 3 N)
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
    hMinimumY,hStarY,hCount,hCorners,hSealed,hSearchStep,hTerminal,hReach,hAccept,hDuring⟩ :=
    exists_bounded_contact_peeling_search_trace_with_supplied_charts P hc0 hstar hcap hfacesize hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf hMinimum
  let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
  let trace := (List.ofFn paths).flatten
  let seed := List.ofFn (fun i => (first i).1)
  let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
  let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
  let endTime := Fin.last M
  let finalState := states endTime
  let finalFaces := done endTime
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
  have hExhaust (x : ContactFaceBase P) (hx : x.val ∈ S) :
      ∃ y ∈ finalFaces, contactFace P y = contactFace P x := (hFaces x).mp hx
  have hFacePairs (x : ContactFaceBase P) :
      ∃ y ∈ finalFaces, contactFace P y = contactFace P x ∨
        contactFace P y = contactFace P (contactFaceBaseAntipode P x) :=
    projective_face_pair_processed_at_terminal P S hoS hS.isPreconnected hTraceS hAnti.1 finalFaces hExhaust x
  have hDoneSub : ∀ x ∈ finalFaces, contactFace P x ⊆ S := (hState endTime).2.2.2.1
  have hUnpaired : ∀ x ∈ finalFaces, ∀ y ∈ finalFaces,
      contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y) :=
    contactFaces_in_cut_not_antipodal P S hAnti.1 finalFaces hDoneSub
  have hProcessed (e : ContactDart P) : ∃ f : ContactDart P,
      (f = e ∨ f = contactDartAntipode P e) ∧
        ∃ y ∈ finalFaces, sphereContactArc P f ⊆ frontier (contactFace P y) :=
    exists_processed_contact_edge_at_terminal P hc0 hstar S hoS hS.isPreconnected hTraceS hAnti.1
      finalFaces hExhaust e
  have hReal : Census.RealizesContactEdges Y finalState.edges := (hStateProps endTime).2.2.1
  have hSorted : ∀ e ∈ finalState.edges, e.first ≤ e.second := (hStateProps endTime).2.2.2.1
  have hPairComplete (u v : LiftedVertex N) (hAdj : (liftedContactGraph Y).Adj u v) :
      Census.orderedPair u.1.val v.1.val ∈ finalState.edges.map (fun e => Census.orderedPair e.first e.second) := by
    let e : ContactDart P := ⟨(I.symm u,I.symm v),I.symm.map_rel_iff.mpr hAdj⟩
    obtain ⟨f,hf,y,hy,hArc⟩ := hProcessed e
    have hfS : sphereContactArc P f ⊆ closure S :=
      hArc.trans (frontier_subset_closure.trans (closure_mono (hDoneSub y hy)))
    have hRaw := (hRawOld endTime f hfS).mpr (Or.inr ⟨y,hy,hArc⟩)
    have hKey := (hProjectiveMem endTime f hfS).mpr hRaw
    have hFirstLabel : Census.quotient cycle (name f.fst) = u.1.val := by
      rw [(hAll f.fst).1]
      rcases hf with h | h
      · rw [h]
        exact congrArg Fin.val (hInverseLabel u)
      · rw [h]
        exact congrArg Fin.val (hInverseLabel u)
    have hSecondLabel : Census.quotient cycle (name f.snd) = v.1.val := by
      rw [(hAll f.snd).1]
      rcases hf with h | h
      · rw [h]
        exact congrArg Fin.val (hInverseLabel v)
      · rw [h]
        exact congrArg Fin.val (hInverseLabel v)
    rw [hFirstLabel,hSecondLabel] at hKey
    exact hKey
  have hFullCode (u v : LiftedVertex N) (hAdj : (liftedContactGraph Y).Adj u v) :
      Census.signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ finalState.edges :=
    hReal.mem_signedEdge_of_endpointPair hYPacking.1 hcY hSorted u v hAdj (hPairComplete u v hAdj)
  have hCodeIff (u v : LiftedVertex N) :
      Census.signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ finalState.edges ↔ (liftedContactGraph Y).Adj u v :=
    ⟨hReal.lifted_adj_of_mem_signedEdge u v,hFullCode u v⟩
  have hLiftIff (u v : LiftedVertex N) : Census.encodeLiftedVertex v ∈
      Census.liftNeighbors finalState.edges (Census.encodeLiftedVertex u) ↔ (liftedContactGraph Y).Adj u v :=
    Census.liftNeighbors_mem_iff_of_complete finalState.edges hReal hFullCode u v
  have hPerm : finalState.edges.Perm (Census.actualContactEdges Y) :=
    Census.perm_actualContactEdges_of_complete finalState.edges hReal hcY hSorted (hStateProps endTime).2.1 hFullCode
  have hDegree (i : Fin N) : Census.degree finalState i.val = (contactNeighbors Y i).card := by
    apply Census.degree_eq_card_contactNeighbors_of_complete finalState hReal (hStateProps endTime).2.2.2.2 i
    intro j hj
    obtain ⟨v,hv,hAdj⟩ := exists_positive_lift_neighbor (show (projectiveContactGraph Y).Adj i j from hj)
    have hMem := hFullCode (i,false) v hAdj
    apply List.mem_map.mpr
    refine ⟨Census.signedEdge i.val v.1.val (Bool.false.xor v.2),hMem,?_⟩
    rw [Census.signedEdge_endpoints,hv]
  have hCorner (i : Fin N) : Census.corners cycle finalState i.val = (contactNeighbors Y i).card := by
    let u := I.symm (i,false)
    have huLabel : ν u.1 = i := hInverseLabel (i,false)
    rw [hCount endTime i.val]
    have hLabel (v : LiftedVertex N) : (ν v.1).val = i.val ↔ v.1 = u.1 := by
      constructor
      · intro hv
        apply ν.injective
        exact (Fin.ext hv).trans huLabel.symm
      · intro hv
        rw [hv,huLabel]
    have hEq : (done endTime).countP (fun x => decide (∃ v ∈ contactFaceVertices P x, (ν v.1).val = i.val)) =
        finalFaces.countP (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1)) := by
      apply List.countP_congr
      intro x _hx
      simp only [decide_eq_true_eq,hLabel]
    rw [hEq,projective_face_incidence_count_eq_neighbors P hc0 hstar finalFaces
      (hState endTime).2.1 hUnpaired u (fun x _hx => hFacePairs x)]
    have hTransport : ((liftedContactGraph P.val).neighborSet u).ncard =
        ((liftedContactGraph Y).neighborSet (i,false)).ncard := by
      have h := Nat.card_congr (I.mapNeighborSet u)
      have hIu : I u = (i,false) := I.apply_symm_apply (i,false)
      simpa only [Nat.card_coe_set_eq,hIu] using h
    exact hTransport.trans (ncard_lifted_neighbors_eq_card_contactNeighbors hYPacking.1 hcY (i,false))
  let used := (seed++trace.map Prod.fst).eraseDups.length
  have hPreviousEnd : previous endTime = trace := by
    change ((List.ofFn paths).take M).flatten = (List.ofFn paths).flatten
    apply congrArg List.flatten
    exact List.take_of_length_le (by rw [List.length_ofFn])
  have hFreshEnd : fresh endTime = cycle+used := by
    change cycle+(seed++(previous endTime).map Prod.fst).eraseDups.length = cycle+used
    rw [hPreviousEnd]
  have hIndex (a : Fin N) : a ∈ seed++trace.map Prod.fst ↔ (ν a).val < used :=
    hPrefix trace [] (by rw [List.append_nil]) a
  have hNoRegions : finalState.regions = [] := by
    rw [(hFields endTime).1,hStart.2.2,List.map_nil]
  have hActive (i : Fin N) : (contactNeighbors Y i).Nonempty ↔ i.val < fresh endTime-cycle := by
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨v,_hv,hAdj⟩ := exists_positive_lift_neighbor (show (projectiveContactGraph Y).Adj i j from hj)
      let e : ContactDart P := ⟨(I.symm (i,false),I.symm v),I.symm.map_rel_iff.mpr hAdj⟩
      obtain ⟨f,hf,y,hy,hArc⟩ := hProcessed e
      have hfVertex : f.fst ∈ contactFaceVertices P y :=
        (mem_contactFaceVertices P y f.fst).mpr (hArc (fst_mem_sphereContactArc P f))
      have hfTrace : f.fst ∈ trace := by
        have h : f.fst ∈ previous endTime := (hOldPrefix endTime f.fst).mpr ⟨y,hy,hfVertex⟩
        rw [hPreviousEnd] at h
        exact h
      have hSeen : f.fst.1 ∈ seed++trace.map Prod.fst :=
        List.mem_append_right _ (List.mem_map.mpr ⟨f.fst,hfTrace,rfl⟩)
      have hfLabel : ν f.fst.1 = i := by
        rcases hf with h | h
        · rw [h]
          exact hInverseLabel (i,false)
        · rw [h]
          exact hInverseLabel (i,false)
      have hBound := (hIndex f.fst.1).mp hSeen
      rw [hfLabel] at hBound
      rw [hFreshEnd]
      omega
    · intro hi
      have hNotFront : i.val ∉ finalState.regions.flatMap (fun word => word.map (Census.quotient cycle)) := by
        rw [hNoRegions,List.flatMap_nil]
        exact List.not_mem_nil
      have hThree := (hSealed endTime i.val hi hNotFront).1
      rw [hDegree i] at hThree
      exact Finset.card_pos.mp (by omega)
  have hUsedBound : used ≤ N := by
    have h := hFreshBound endTime
    change fresh endTime ≤ N+cycle at h
    rw [hFreshEnd] at h
    omega
  have hSupportMem (i : Fin N) : i ∈ (projectiveContactGraph Y).support ↔ i.val < used := by
    rw [SimpleGraph.mem_support]
    change (contactNeighbors Y i).Nonempty ↔ i.val < used
    rw [hActive i,hFreshEnd]
    omega
  have hCoreCard : (projectiveContactGraph Y).support.ncard = used :=
    ncard_eq_of_fin_prefix hUsedBound (projectiveContactGraph Y).support hSupportMem
  have hFreshCore : fresh endTime = cycle+(projectiveContactGraph Y).support.ncard := by
    rw [hFreshEnd,hCoreCard]
  have hCounts (i : Fin N) : Census.degree finalState i.val = (contactNeighbors Y i).card ∧
      Census.corners cycle finalState i.val = (contactNeighbors Y i).card := ⟨hDegree i,hCorner i⟩
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,hStateProps,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,hLoopFalse,
    hMinimumY,hStarY,hCount,hCorners,hSealed,hSearchStep,hTerminal,hReach,hAccept,
    hFacePairs,hUnpaired,hCodeIff,hLiftIff,hPerm,hCounts,hActive,hFreshCore,hDuring⟩


end LinePackings
