module

public import LinePackings.Geometry.Contact.ContactPeelingTraversals
public import LinePackings.Geometry.FirstAppearanceVertexNames
public import LinePackings.Geometry.Spherical.AntipodalBoundaryLabels
public import LinePackings.Geometry.Spherical.AntipodalSuppliedRegions
public import LinePackings.Geometry.SignedLabelEquivalences

/-! # Canonical first-appearance names on the original actual peeling history

The complete original geometry is retained. Initial names are the literal
cut boundary indices, and every genuinely new face vertex receives exactly
the current unused name. No names, history validity or successful insertion
certificate is an input.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_named_contact_peeling_with_supplied_charts {N cycle : ℕ} (P : LinePacking 3 N)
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
        Set.InjOn name {v | v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace} := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  classical
  have hcycle : 0 < cycle := by omega
  have hnp : 0 < 2*cycle := by omega
  let : Fact ((0 : ℝ) < ((2*cycle : ℕ) : ℝ)) := ⟨Nat.cast_pos.mpr hnp⟩
  have hΦeq : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦeq]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
  have hFirst : Function.Injective (fun i => (first i).1) :=
    marked_first_half_labels_injective P hcycle d Φ hΦ hmark hhalf
  have hHalfVertices := marked_boundary_half_vertices P d Φ hmark hhalf
  have hBoundaryLabels := boundary_labels_eq_first_half (fun i => (d i).fst) hHalfVertices
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  have hAnti := (antipode_image_supplied_polygon_region hn c hc hseg Φ T hTΦ
    U hUne hUoff hUbounded hUcomponent S hSdef
    ((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ)) hhalf).1
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass⟩ :=
    exists_contact_peeling_traversal_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole
      ((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ)) hhalf
  let trace := (List.ofFn paths).flatten
  have hTracePoint (v : LiftedVertex N) (hv : v ∈ trace) : liftedSpherePoint P v ∈ closure S := by
    obtain ⟨xs,hxs,hv⟩ := List.mem_flatten.mp hv
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hxs
    exact (hPathProperties t).2.2 v hv
  have hLift : ∀ u ∈ trace, ∀ v ∈ trace,
      u.1 ∉ Set.range (fun i => (first i).1) → u.1 = v.1 → u = v := by
    intro u hu v hv hnot hlabel
    have hNotFront : liftedSpherePoint P u ∉ frontier S := by
      intro hFront
      rw [hfS] at hFront
      obtain ⟨j,hj⟩ := (liftedSpherePoint_mem_marked_curve_iff P hnp d hhead Φ hmark u).mp hFront
      have hFull : u.1 ∈ Set.range (fun j => (d j).fst.1) := ⟨j,congrArg Prod.fst hj⟩
      rw [hBoundaryLabels] at hFull
      exact hnot hFull
    have hInside : liftedSpherePoint P u ∈ S := by
      have hUnion : liftedSpherePoint P u ∈ S ∪ frontier S :=
        closure_eq_self_union_frontier S ▸ hTracePoint u hu
      exact hUnion.resolve_right hNotFront
    exact interior_projective_lift_unique P S hAnti u v hInside (hTracePoint v hv) hlabel
  obtain ⟨ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned⟩ :=
    exists_first_appearance_vertex_names first hFirst trace hLift
  let seed := List.ofFn (fun i => (first i).1)
  let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
  let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
  let during (t : Fin M) (r : ℕ) :=
    cycle+(seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst).eraseDups.length
  have hSeen (before : List (LiftedVertex N)) (w : LiftedVertex N) :
      w.1 ∈ seed++before.map Prod.fst ↔ ∃ v : LiftedVertex N, v.1 = w.1 ∧
        (v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ before) := by
    constructor
    · intro hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hw
        exact ⟨first i,hi,Or.inl ⟨⟨i.val,by omega⟩,rfl⟩⟩
      · obtain ⟨v,hv,hvw⟩ := List.mem_map.mp hw
        exact ⟨v,hvw,Or.inr hv⟩
    · rintro ⟨v,hvw,hv⟩
      rcases hv with ⟨j,hj⟩ | hv
      · have hFull : v.1 ∈ Set.range (fun j => (d j).fst.1) := ⟨j,congrArg Prod.fst hj⟩
        rw [hBoundaryLabels] at hFull
        obtain ⟨i,hi⟩ := hFull
        exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,hi.trans hvw⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,hvw⟩)
  have hGlobalSplit (t : Fin (M+1)) : trace = previous t++((List.ofFn paths).drop t.val).flatten :=
    flat_traversal_time_split paths t
  have hAssignedBoundary (t : Fin (M+1)) (i : Fin A) (hi : i ∈ waiting t) (j : Fin (dn i)) :
      name (dd i j).fst < fresh t := by
    have hOld := hBoundarySeen t i hi (dd i j).fst ⟨j,rfl⟩
    have hLabel : (dd i j).fst.1 ∈ seed++(previous t).map Prod.fst :=
      (hSeen _ _).mpr ⟨(dd i j).fst,rfl,hOld⟩
    exact hAssigned (previous t) ((List.ofFn paths).drop t.val).flatten (hGlobalSplit t) _ hLabel
  refine ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,?_,?_,?_,?_,hAssignedBoundary,?_,?_,?_⟩
  · intro j
    by_cases hj : j.val < cycle
    · simpa only [first] using (hSeed (⟨j.val,hj⟩ : Fin cycle)).2.2.1
    · let i : Fin cycle := ⟨j.val-cycle,by omega⟩
      have hIndex : (⟨cycle+i.val,by omega⟩ : Fin (2*cycle)) = j := Fin.ext (by dsimp only [i]; omega)
      have hHalf := hHalfVertices i
      rw [hIndex] at hHalf
      rw [hHalf]
      exact (hSeed i).2.2.2.trans (by dsimp only [i]; omega)
  · dsimp only [fresh,previous,Fin.val_zero]
    simp only [List.take_zero,List.flatten_nil,List.map_nil,List.append_nil]
    rw [eraseDups_eq_self_of_nodup seed (List.nodup_ofFn.mpr hFirst),List.length_ofFn]
    omega
  · intro t
    let entries := (seed++(previous t).map Prod.fst).eraseDups
    have hNodup : entries.Nodup := eraseDups_nodup _
    have hBound := Nat.card_le_card_of_injective entries.get hNodup.injective_get
    simp only [Nat.card_fin] at hBound
    change cycle+entries.length ≤ N+cycle
    omega
  · intro t
    dsimp only [fresh,during,previous]
    rw [show t.succ.val = t.val+1 from rfl,flat_traversal_prefix_succ]
    simp only [List.take_length,List.map_append,List.append_assoc,Fin.val_castSucc]
  · intro t
    have hOriginal := (hPathProperties t).2.1
    have hInjective : Function.Injective (fun a : Fin N => (ν a).val) :=
      fun a b hab => ν.injective (Fin.ext hab)
    have hNodup := hOriginal.map hInjective
    have hMap : (paths t).map (fun v => Census.quotient cycle (name v)) =
        ((paths t).map Prod.fst).map (fun a => (ν a).val) := by
      rw [List.map_map]
      exact List.map_congr_left (fun v _ => (hAll v).1)
    rw [hMap]
    exact hNodup
  · intro t current rest hQueue r hr
    let v := (paths t)[r]
    change (v ∈ Set.range (fun j => (dd current j).fst) →
        name v < fresh t.castSucc ∧ during t (r+1) = during t r) ∧
      (v ∉ Set.range (fun j => (dd current j).fst) →
        name v = during t r ∧ during t (r+1) = during t r+1 ∧ during t r < N+cycle)
    have hv : v ∈ paths t := List.getElem_mem hr
    have hCurrentMem : current ∈ waiting t.castSucc := hQueue.symm ▸ List.mem_cons_self
    have hOld : v.1 ∈ seed++(previous t.castSucc).map Prod.fst ↔
        v ∈ Set.range (fun j => (dd current j).fst) :=
      (hSeen _ _).trans (hOldClass t current rest hQueue v hv)
    have hWithin : v.1 ∉ ((paths t).take r).map Prod.fst :=
      projected_entry_not_mem_prefix Prod.fst (paths t) (hPathProperties t).2.1 r hr
    have hPrefixNext : (paths t).take (r+1) = (paths t).take r++[v] :=
      List.take_succ_eq_append_getElem hr
    have hLists : seed++(previous t.castSucc).map Prod.fst++((paths t).take (r+1)).map Prod.fst =
        (seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst)++[v.1] := by
      rw [hPrefixNext,List.map_append,List.map_singleton]
      simp only [List.append_assoc]
    constructor
    · intro hBoundary
      have hOldLabel := hOld.mpr hBoundary
      have hSeenBefore : v.1 ∈ seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst :=
        List.mem_append_left _ hOldLabel
      refine ⟨?_,?_⟩
      · obtain ⟨j,hj⟩ := hBoundary
        simpa only [hj] using hAssignedBoundary t.castSucc current hCurrentMem j
      · dsimp only [during]
        rw [hLists,eraseDups_append_singleton,ite_eq_left hSeenBefore]
    · intro hNotBoundary
      have hNotOld : v.1 ∉ seed++(previous t.castSucc).map Prod.fst := fun h => hNotBoundary (hOld.mp h)
      have hFreshBefore : v.1 ∉ seed++(previous t.castSucc).map Prod.fst++((paths t).take r).map Prod.fst := by
        intro h
        exact (List.mem_append.mp h).elim hNotOld hWithin
      let before := previous t.castSucc++(paths t).take r
      let after := (paths t).drop (r+1)++((List.ofFn paths).drop (t.val+1)).flatten
      have hSplit : trace = before++v::after := by
        have h := flat_traversal_split paths t r
        rw [List.drop_eq_getElem_cons hr] at h
        simpa only [before,after,trace,previous,v,Fin.val_castSucc,List.cons_append,List.append_assoc] using h
      have hFreshSource : v.1 ∉ seed++before.map Prod.fst := by
        simpa only [before,List.map_append,List.append_assoc] using hFreshBefore
      have hName := hNew before after v hSplit hFreshSource
      have hNameDuring : name v = during t r := by
        simpa only [before,during,seed,first,previous,Fin.val_castSucc,List.map_append,List.append_assoc] using hName
      refine ⟨hNameDuring,?_,?_⟩
      · dsimp only [during]
        rw [hLists,eraseDups_append_singleton,ite_eq_right hFreshBefore,List.length_append,List.length_singleton]
        omega
      · have hBound := (hAll v).2
        rw [hNameDuring] at hBound
        exact hBound

  · obtain ⟨signed,hSigned,hSignedAnti⟩ := exists_signed_label_equivalence ν ε
    have hRepresent (v : LiftedVertex N)
        (hv : v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace) :
        ((signed v).1).val = Census.quotient cycle (name v) ∧
          (signed v).2 = Census.sheet cycle (name v) := by
      rw [hSigned]
      refine ⟨(hAll v).1.symm,?_⟩
      rcases hv with ⟨j,hj⟩ | hv
      · have hFull : v.1 ∈ Set.range (fun j => (d j).fst.1) := ⟨j,congrArg Prod.fst hj⟩
        rw [hBoundaryLabels] at hFull
        obtain ⟨i,hi⟩ := hFull
        have hSlot : (ν v.1).val < cycle := by
          rw [← hi,(hSeed i).1]
          exact i.isLt
        rw [hName]
        exact ((Census.quotient_sheet_name_code cycle (ν v.1).val (v.2.xor (ε v.1))).2.trans
          (ite_eq_left hSlot)).symm
      · exact (hSheet v hv).symm
    refine ⟨signed,hSigned,hSignedAnti,hRepresent,?_⟩
    intro u hu v hv hNameEq
    apply signed.injective
    apply Prod.ext
    · apply Fin.ext
      exact (hRepresent u hu).1.trans ((congrArg (Census.quotient cycle) hNameEq).trans (hRepresent v hv).1.symm)
    · exact (hRepresent u hu).2.trans ((congrArg (Census.sheet cycle) hNameEq).trans (hRepresent v hv).2.symm)

theorem exists_named_contact_peeling {N cycle : ℕ} (P : LinePacking 3 N)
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
        Set.InjOn name {v | v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace} := by
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  obtain ⟨_hUdata,B₀,⟨hBopen,hBsphere,hBclock⟩,H₀,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hRest⟩ :=
    exists_named_contact_peeling_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩

end LinePackings
