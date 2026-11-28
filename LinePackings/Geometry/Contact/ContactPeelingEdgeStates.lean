module

public import LinePackings.Geometry.Peeling.NamedContactPeeling
public import LinePackings.Geometry.NamedBoundaryEdges
public import LinePackings.Census.EdgeStates
public import LinePackings.Census.SignedEdgeRealizations
public import LinePackings.Geometry.SignedLabelConfigurations

/-! # The actual named peeling history with its complete raw edge inventories

The original geometry and naming witnesses are retained. All RawState
fields are constructed literally; original and processed physical edges
characterize diskEdges, and the signed list realizes the same packing.
This proves the loop, projective-pair and old-boundary consistency guards.
Degree, short-path, corner and full search acceptance remain separate.
-/

public section

namespace LinePackings

open scoped OnePoint

private theorem ofFn_map_heq {α β : Type*} {n m : ℕ} {f : Fin n → α} {g : Fin m → α}
    (h : n = m) (hfg : HEq f g) (η : α → β) :
    List.ofFn (fun i => η (f i)) = List.ofFn (fun i => η (g i)) := by
  subst m
  have hEq : f = g := eq_of_heq hfg
  rw [hEq]

theorem exists_contact_peeling_edge_states_with_supplied_charts {N cycle : ℕ} (P : LinePacking 3 N)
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
      ∀ e : ContactDart P,
        (Census.quotient cycle (name e.fst) == Census.quotient cycle (name e.snd)) = false := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  classical
  have hnp : 0 < 2*cycle := by omega
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    obtain ⟨y,hy,_⟩ := (hSdef ▸ hz : z ∈ T ⁻¹' ((↑) '' U))
    exact ⟨y,hy⟩
  have hAnti := (antipode_image_supplied_polygon_region hn c hc hseg Φ T hTΦ
    U hUne hUoff hUbounded hUcomponent S hSdef
    ((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ)) hhalf).1
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed⟩ :=
    exists_named_contact_peeling_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf
  let first : Fin cycle → LiftedVertex N := fun i => (d ⟨i.val,by omega⟩).fst
  let trace := (List.ofFn paths).flatten
  let seed := List.ofFn (fun i => (first i).1)
  let previous (t : Fin (M+1)) := ((List.ofFn paths).take t.val).flatten
  let fresh (t : Fin (M+1)) := cycle+(seed++(previous t).map Prod.fst).eraseDups.length
  let faceWords := List.ofFn (fun t : Fin M => (paths t).map name)
  let rawAt (t : Fin (M+1)) := (Census.initial cycle).diskEdges++
    ((faceWords.take t.val).flatMap Census.boundaryEdges)
  let used : Set (LiftedVertex N) := {v | liftedSpherePoint P v ∈ closure S}
  let pathEdges (t : Fin M) := Census.boundaryEdges ((paths t).map name)
  let oldArc (t : Fin (M+1)) (e : ContactDart P) : Prop :=
    sphereContactArc P e ⊆ Set.range Φ ∨ ∃ x ∈ done t, sphereContactArc P e ⊆ frontier (contactFace P x)
  let facePairs (x : ContactFaceBase P) : Set (ℕ × ℕ) :=
    {p | ∃ e : ContactDart P, sphereContactArc P e ⊆ frontier (contactFace P x) ∧
      Census.orderedPair (name e.fst) (name e.snd) = p}
  have hQuotient (v : LiftedVertex N) : Census.quotient cycle (name v) = (ν v.1).val := (hAll v).1
  have hInjClosed : Set.InjOn name used :=
    name_injective_on_closed_cut P hnp d hhead Φ hmark S hfS hAnti ν name hQuotient hBoundaryNames
  have hSheetUsed (v : LiftedVertex N)
      (hv : v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace) :
      Census.sheet cycle (name v) = v.2.xor (ε v.1) := by
    have h := (hRepresent v hv).2
    rw [hSigned] at h
    exact h.symm
  obtain ⟨Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj⟩ :=
    exists_signed_label_configuration P ν ε
  have hcY : 0 < coherence Y := hYCoherence.symm ▸ hc0
  have hInitialArc (j : Fin (2*cycle)) : sphereContactArc P (d j) ⊆ Set.range Φ :=
    (sphereContactArc_subset_marked_curve_iff P hnp d Φ hmark (d j)).mpr ⟨j,Or.inl rfl⟩
  have hInitialUsed (j : Fin (2*cycle)) : (d j).fst ∈ used :=
    frontier_subset_closure (hfS.symm ▸ hInitialArc j (fst_mem_sphereContactArc P (d j)))
  have hInitialWord : List.ofFn (fun j => name (d j).fst) = List.range (2*cycle) := by
    calc
      List.ofFn (fun j => name (d j).fst) = List.ofFn (fun j : Fin (2*cycle) => j.val) :=
        congrArg List.ofFn (funext hBoundaryNames)
      _ = List.range (2*cycle) := Census.ofFn_finVal _
  have hRootWord : List.ofFn (fun j => name (dd root j).fst) = List.range (2*cycle) := by
    exact (ofFn_map_heq hInit.1 hInit.2.1 (fun e : ContactDart P => name e.fst)).trans hInitialWord
  have hWaiting0 : (waiting 0).map (fun i => List.ofFn (fun j => name (dd i j).fst)) =
      [List.range (2*cycle)] := by
    rw [hStart.1,List.map_singleton,hRootWord]
  change fresh 0 = 2*cycle at hFresh0
  obtain ⟨states,hInitial,hFields,hNodup,hStateSteps⟩ := Census.exists_edge_states cycle hn
    (fun t => (waiting t).map (fun i => List.ofFn (fun j => name (dd i j).fst)))
    (fun t => (paths t).map name) fresh hWaiting0 hFresh0
  have hFaceSub (t : Fin (M+1)) (x : ContactFaceBase P) (hx : x ∈ done t) :
      closure (contactFace P x) ⊆ closure S :=
    closure_mono ((hState t).2.2.2.1 x hx)
  have hOldSub (t : Fin (M+1)) (e : ContactDart P) (he : oldArc t e) :
      sphereContactArc P e ⊆ closure S := by
    rcases he with hRoot | ⟨x,hx,hFace⟩
    · exact (hfS.symm ▸ hRoot).trans frontier_subset_closure
    · exact hFace.trans (frontier_subset_closure.trans (hFaceSub t x hx))
  have hTrace (t : Fin M) (v : LiftedVertex N) (hv : v ∈ paths t) : v ∈ trace :=
    List.mem_flatten.mpr ⟨paths t,List.mem_ofFn.mpr ⟨t,rfl⟩,hv⟩
  have hOldUsed (t : Fin (M+1)) (e : ContactDart P) (he : oldArc t e)
      (v : LiftedVertex N) (hv : liftedSpherePoint P v ∈ sphereContactArc P e) :
      v ∈ Set.range (fun j => (d j).fst) ∨ v ∈ trace := by
    rcases he with hRoot | ⟨x,hx,hFace⟩
    · exact Or.inl ((liftedSpherePoint_mem_marked_curve_iff P hnp d hhead Φ hmark v).mp (hRoot hv))
    · have hVert : v ∈ contactFaceVertices P x := (mem_contactFaceVertices P x v).mpr (hFace hv)
      have hPrev := (hOldPrefix t v).mpr ⟨x,hx,hVert⟩
      obtain ⟨word,hWord,hvWord⟩ := List.mem_flatten.mp hPrev
      exact Or.inr (List.mem_flatten.mpr ⟨word,List.mem_of_mem_take hWord,hvWord⟩)
  have hMeta (t : Fin M) : ∃ x : ContactFaceBase P,
      done t.succ = done t.castSucc++[x] ∧ ∀ p : ℕ × ℕ, p ∈ pathEdges t ↔ p ∈ facePairs x := by
    obtain ⟨current,_hCurrent,_rest,_hQueue,x,hX,_u,_hu,_p,_hP,hL,_v,_hV,f,hF,hWord,
      Fface,hFace,_hRest⟩ := hSteps t
    have hFaceSubS : closure (contactFace P x) ⊆ closure S := hX.2.2.1.trans (hSub current).2
    have hDone : done t.succ = done t.castSucc++[x] := by
      rcases _hRest with ⟨_hFaceLength,_q,_hq,_hqBounds,_s,_v,_hOrder,_hClock,_hOldFace,_hOldBoundary,
        _hStrictFace,_hStrictBoundary,_hClosingClock,_hAllClock⟩
      dsimp only at _hAllClock
      obtain ⟨_k,_ends,_m,_hm,_dg,_Φg,_cg,_Ug,_G,_Bg,_Hg,_r,_l,_a,_hEnds,_hGaps,_hEntries,_hWords,
        _hMapped,_hSubs,_hDisjoint,_hOpenCover,_hComponents,_hClosedCover,_children,_hChildren,
        _hWaiting,hDone,_hQueueWords⟩ := _hAllClock
      exact hDone
    have hWordNames : (paths t).map name = List.ofFn (fun j => name (f j).fst) := by
      rw [hWord,List.map_ofFn]
      rfl
    have hFUsed (j : Fin _p.length) : (f j).fst ∈ used := by
      apply (hPathProperties t).2.2
      rw [hWord]
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    have hFArc (j : Fin _p.length) : sphereContactArc P (f j) ⊆ frontier (contactFace P x) :=
      hFace.2.2.1 ▸ (sphereContactArc_subset_marked_curve_iff P hL f Fface hFace.2.1 (f j)).mpr ⟨j,Or.inl rfl⟩
    refine ⟨x,hDone,?_⟩
    intro p
    constructor
    · intro hp
      change p ∈ Census.boundaryEdges ((paths t).map name) at hp
      rw [hWordNames] at hp
      obtain ⟨j,hj⟩ := (Census.mem_boundaryEdges_ofFn (fun j => name (f j).fst) p).mp hp
      refine ⟨f j,hFArc j,?_⟩
      rw [hF.2.1 j]
      exact hj
    · rintro ⟨e,he,hp⟩
      have heS := he.trans (frontier_subset_closure.trans hFaceSubS)
      have hWordMem := (named_boundaryEdge_iff P hL f hF.2.1 Fface hFace.2.1 name used hInjClosed
        hFUsed e (heS (fst_mem_sphereContactArc P e)) (heS (snd_mem_sphereContactArc P e))).mpr
        (hFace.2.2.1.symm ▸ he)
      change p ∈ Census.boundaryEdges ((paths t).map name)
      rw [hWordNames]
      exact hp ▸ hWordMem
  have hProcessedPairs := processed_vertices_eq_traversal_prefix pathEdges done facePairs hStart.2.1 hMeta
  have hFlat (t : Fin (M+1)) : (faceWords.take t.val).flatMap Census.boundaryEdges =
      ((List.ofFn pathEdges).take t.val).flatten := by
    rw [List.flatMap_def,List.map_take]
    dsimp only [faceWords]
    rw [List.map_ofFn]
    rfl
  have hRootMeaning (p : ℕ × ℕ) : p ∈ (Census.initial cycle).diskEdges ↔
      ∃ e : ContactDart P, sphereContactArc P e ⊆ Set.range Φ ∧ Census.orderedPair (name e.fst) (name e.snd) = p := by
    change p ∈ Census.boundaryEdges (List.range (2*cycle)) ↔ _
    rw [← hInitialWord]
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := (Census.mem_boundaryEdges_ofFn (fun j => name (d j).fst) p).mp hp
      refine ⟨d j,hInitialArc j,?_⟩
      rw [hhead j]
      exact hj
    · rintro ⟨e,he,hp⟩
      have heS := (hfS.symm ▸ he).trans frontier_subset_closure
      have hMem := (named_boundaryEdge_iff P hnp d hhead Φ hmark name used hInjClosed hInitialUsed
        e (heS (fst_mem_sphereContactArc P e)) (heS (snd_mem_sphereContactArc P e))).mpr he
      exact hp ▸ hMem
  have hRawMeaning (t : Fin (M+1)) (p : ℕ × ℕ) : p ∈ rawAt t ↔
      ∃ e : ContactDart P, oldArc t e ∧ Census.orderedPair (name e.fst) (name e.snd) = p := by
    change p ∈ (Census.initial cycle).diskEdges++(faceWords.take t.val).flatMap Census.boundaryEdges ↔ _
    rw [List.mem_append,hRootMeaning,hFlat,hProcessedPairs]
    constructor
    · rintro (⟨e,he,hp⟩ | ⟨x,hx,e,he,hp⟩)
      · exact ⟨e,Or.inl he,hp⟩
      · exact ⟨e,Or.inr ⟨x,hx,he⟩,hp⟩
    · rintro ⟨e,(he | ⟨x,hx,he⟩),hp⟩
      · exact Or.inl ⟨e,he,hp⟩
      · exact Or.inr ⟨x,hx,e,he,hp⟩
  have hRawOld (t : Fin (M+1)) (e : ContactDart P) (he : sphereContactArc P e ⊆ closure S) :
      Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges ↔ oldArc t e := by
    rw [(hFields t).2.2.2.1,List.mem_eraseDups,hRawMeaning]
    constructor
    · rintro ⟨f,hf,hPair⟩
      have hfS := hOldSub t f hf
      rcases contactDart_eq_or_symm_of_name_pair P name used hInjClosed f e
        (hfS (fst_mem_sphereContactArc P f)) (hfS (snd_mem_sphereContactArc P f))
        (he (fst_mem_sphereContactArc P e)) (he (snd_mem_sphereContactArc P e)) hPair with h | h
      · exact h ▸ hf
      · simpa only [oldArc,h,sphereContactArc_symm] using hf
    · exact fun h => ⟨e,h,rfl⟩
  have hReal (t : Fin (M+1)) : Census.RealizesContactEdges Y (states t).edges := by
    intro code hcode
    rw [(hFields t).2.2.2.2] at hcode
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hcode)
    obtain ⟨e,he,hp⟩ := (hRawMeaning t p).mp hp
    have hSound := Census.realizes_edgeCode_of_signed_adj hYPacking.1 hcY ν ε name hQuotient
      e.fst e.snd
      (hSheetUsed e.fst (hOldUsed t e he e.fst (fst_mem_sphereContactArc P e)))
      (hSheetUsed e.snd (hOldUsed t e he e.snd (snd_mem_sphereContactArc P e)))
      ((hYAdj e.fst e.snd).mpr e.adj)
    rw [hp] at hSound
    exact hSound _ (List.mem_singleton_self _)
  have hOrdered (t : Fin (M+1)) (e : Census.SignedEdge) (he : e ∈ (states t).edges) : e.first ≤ e.second := by
    rw [(hFields t).2.2.2.2] at he
    obtain ⟨p,_hp,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp he)
    exact Census.edgeCode_ordered cycle p
  have hDiskSmall (i : Fin A) :
      (∀ j, (dd i j).snd = (dd i (finRotate (dn i) j)).fst) ∧
      (∀ j t, dPhi i (cyclicIntervalPoint j t) = contactArcParam P (dd i j) t) ∧
      IsOpen (dS i) ∧ frontier (dS i) = Set.range (dPhi i) := by
    obtain ⟨hHead,_hInj,_hPhi,hMark,_hC,_hSeg,_hT,_hoU,_hcU,_hCompU,_hfU,_hIntU,
      _hChar,_hOff,_hBound,_hComp,_hDef,hOpen,_hConn,hFront,_hCharts⟩ := hDisk i
    exact ⟨hHead,hMark,hOpen,hFront⟩
  have hFrontCover (t : Fin (M+1)) (i : Fin A) (hi : i ∈ waiting t) :
      frontier (dS i) ⊆ frontier S ∪ ⋃ x ∈ done t, frontier (contactFace P x) := by
    obtain ⟨_hLength,_hNodup,hPair,_hDoneSub,hSeparate,_hClosed,_hOpen,hWaiting,_hComponents,_hRaw⟩ := hState t
    have hProcOpen : ∀ C ∈ (done t).map (contactFace P), IsOpen C := by
      intro C hC
      obtain ⟨x,_hx,rfl⟩ := List.mem_map.mp hC
      exact isOpen_contactFace P x
    have hWaitOpen : ∀ D ∈ (waiting t).map dS, IsOpen D := by
      intro D hD
      obtain ⟨j,_hj,rfl⟩ := List.mem_map.mp hD
      exact (hDiskSmall j).2.2.1
    have hSep : ∀ C ∈ (done t).map (contactFace P), ∀ D ∈ (waiting t).map dS, Disjoint C D := by
      intro C hC D hD
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hC
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hD
      exact hSeparate x hx j hj
    have hWaitSub : ∀ D ∈ (waiting t).map dS, closure D ⊆ closure S := by
      intro D hD
      obtain ⟨j,_hj,rfl⟩ := List.mem_map.mp hD
      exact (hSub j).2
    have hCover (z : UnitSphere (Space 3)) : (∃ D ∈ (waiting t).map dS, z ∈ D) ↔
        z ∈ S ∧ ∀ C ∈ (done t).map (contactFace P), z ∉ closure C := by
      constructor
      · rintro ⟨D,hD,hz⟩
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hD
        obtain ⟨hzS,hAvoid⟩ := (hWaiting z).mp ⟨j,hj,hz⟩
        refine ⟨hzS,?_⟩
        intro C hC
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hC
        exact hAvoid x hx
      · rintro ⟨hzS,hAvoid⟩
        have hOld : ∀ x ∈ done t, z ∉ closure (contactFace P x) :=
          fun x hx => hAvoid _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
        obtain ⟨j,hj,hz⟩ := (hWaiting z).mpr ⟨hzS,hOld⟩
        exact ⟨dS j,List.mem_map.mpr ⟨j,hj,rfl⟩,hz⟩
    have hFront := frontier_waiting_subset S ((done t).map (contactFace P)) ((waiting t).map dS)
      hProcOpen hWaitOpen hPair hSep hWaitSub hCover (dS i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    intro z hz
    rcases hFront hz with hzS | hOld
    · exact Or.inl hzS
    · obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hOld
      obtain ⟨hC,hzC⟩ := Set.mem_iUnion.mp hC
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hC
      exact Or.inr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,hzC⟩⟩)
  have hReuse (t : Fin (M+1)) (i : Fin A) (hi : i ∈ waiting t)
      (e : ContactDart P) (he : sphereContactArc P e ⊆ closure (dS i)) :
      (states t).diskEdges.contains (Census.orderedPair (name e.fst) (name e.snd)) =
        (Census.boundaryEdges (List.ofFn (fun j => name (dd i j).fst))).contains
          (Census.orderedPair (name e.fst) (name e.snd)) := by
    have hm : 0 < dn i := by have := hdn i; omega
    have heS := he.trans (hSub i).2
    have hUsedBoundary (j : Fin (dn i)) : (dd i j).fst ∈ used := by
      have hArc := (sphereContactArc_subset_marked_curve_iff P hm (dd i) (dPhi i)
        (hDiskSmall i).2.1 (dd i j)).mpr ⟨j,Or.inl rfl⟩
      exact (hSub i).2 (frontier_subset_closure ((hDiskSmall i).2.2.2.symm ▸
        hArc (fst_mem_sphereContactArc P (dd i j))))
    have hCurrentWord := named_boundaryEdge_iff P hm (dd i) (hDiskSmall i).1 (dPhi i)
      (hDiskSmall i).2.1 name used hInjClosed hUsedBoundary e
      (heS (fst_mem_sphereContactArc P e)) (heS (snd_mem_sphereContactArc P e))
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro hOld
      have hExposed := (hRawOld t e heS).mp hOld
      have hOldFront : sphereContactArc P e ⊆ frontier S ∨
          ∃ x ∈ done t, sphereContactArc P e ⊆ frontier (contactFace P x) :=
        hExposed.imp_left (fun h => hfS.symm ▸ h)
      have hBoundary := (exposed_contactArc_waiting_boundary_iff P hm S hoS (dd i) (dPhi i)
        (hDiskSmall i).2.1 (dS i) (hDiskSmall i).2.2.1 (hSub i).1 (hDiskSmall i).2.2.2
        (done t) (fun x hx => (hState t).2.2.2.2.1 x hx i hi) e hOldFront).mp he
      exact hCurrentWord.mpr ((sphereContactArc_subset_marked_curve_iff P hm (dd i) (dPhi i)
        (hDiskSmall i).2.1 e).mpr hBoundary)
    · intro hCurrent
      have hFront : sphereContactArc P e ⊆ frontier (dS i) :=
        (hDiskSmall i).2.2.2.symm ▸ hCurrentWord.mp hCurrent
      exact (hRawOld t e heS).mpr (boundary_contactArc_exposed P hc0 hstar hnp d Φ hmark S hfS
        (dS i) (done t) (hFrontCover t i hi) e hFront)
  have hAlias (e f : ContactDart P) (he : sphereContactArc P e ⊆ closure S)
      (hf : sphereContactArc P f ⊆ closure S)
      (hPair : Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) =
        Census.orderedPair (Census.quotient cycle (name f.fst)) (Census.quotient cycle (name f.snd))) :
      Census.orderedPair (name e.fst) (name e.snd) = Census.orderedPair (name f.fst) (name f.snd) ∨
        (Census.orderedPair (name e.fst) (name e.snd) ∈ (Census.initial cycle).diskEdges ∧
          Census.orderedPair (name f.fst) (name f.snd) ∈ (Census.initial cycle).diskEdges) := by
    have hLabels := (named_projective_pair_eq_iff ν name hQuotient e.fst e.snd f.fst f.snd).mp hPair
    rcases projective_contactEdge_alias_in_closed_cut P hc0 S hAnti e f he hf hLabels with
      (h | h) | ⟨hE,hF⟩
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [h]; exact Census.orderedPair_comm _ _)
    · exact Or.inr ⟨(hRootMeaning _).mpr ⟨e,hfS ▸ hE,rfl⟩,
        (hRootMeaning _).mpr ⟨f,hfS ▸ hF,rfl⟩⟩
  have hInitialMem (t : Fin (M+1)) (p : ℕ × ℕ) (hp : p ∈ (Census.initial cycle).diskEdges) :
      p ∈ (states t).diskEdges := by
    rw [(hFields t).2.2.2.1,List.mem_eraseDups]
    exact List.mem_append_left _ hp
  have hProjectiveMem (t : Fin (M+1)) (e : ContactDart P) (he : sphereContactArc P e ⊆ closure S) :
      Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)) ∈
          ((states t).edges.map (fun f => Census.orderedPair f.first f.second)) ↔
        Census.orderedPair (name e.fst) (name e.snd) ∈ (states t).diskEdges := by
    constructor
    · intro hMem
      obtain ⟨code,hcode,hPair⟩ := List.mem_map.mp hMem
      rw [(hFields t).2.2.2.2] at hcode
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hcode)
      obtain ⟨f,hf,hp⟩ := (hRawMeaning t p).mp hp
      rw [← hp,Census.edgeCode_endpoints] at hPair
      rcases hAlias e f he (hOldSub t f hf) hPair.symm with h | ⟨hE,_hF⟩
      · rw [h]
        exact (hRawOld t f (hOldSub t f hf)).mpr hf
      · exact hInitialMem t _ hE
    · intro hMem
      have hp : Census.orderedPair (name e.fst) (name e.snd) ∈ rawAt t := by
        rw [(hFields t).2.2.2.1] at hMem
        exact List.mem_eraseDups.mp hMem
      apply List.mem_map.mpr
      refine ⟨Census.edgeCode cycle (Census.orderedPair (name e.fst) (name e.snd)),?_,?_⟩
      · rw [(hFields t).2.2.2.2]
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩)
      · exact Census.edgeCode_endpoints _ _ _
  have hDuplicateFalse (t : Fin (M+1)) (e : ContactDart P) (he : sphereContactArc P e ⊆ closure S)
      (hNewEdge : Census.orderedPair (name e.fst) (name e.snd) ∉ (states t).diskEdges) :
      ((states t).edges.any (fun f => Census.orderedPair f.first f.second ==
        Census.orderedPair (Census.quotient cycle (name e.fst)) (Census.quotient cycle (name e.snd)))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hAny
    obtain ⟨code,hcode,hPair⟩ := List.any_eq_true.mp hAny
    exact hNewEdge ((hProjectiveMem t e he).mp
      (List.mem_map.mpr ⟨code,hcode,beq_iff_eq.mp hPair⟩))
  refine ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,paths,
    hStart,hState,hOccurs,hFaces,hSteps,hProj,hPathProperties,hOldPrefix,hBoundarySeen,hOldClass,
    ν,ε,name,hν,hName,hSeed,hAll,hSheet,hInterior,hPrefix,hNew,hAssigned,
    hBoundaryNames,hFresh0,hFreshBound,hNextFresh,hWaitingAssigned,hQuotientNodup,hNameStep,
    signed,hSigned,hSignedAnti,hRepresent,hInjUsed,hInjClosed,
    Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,hYAdj,
    states,hInitial,hFields,?_,hStateSteps,hRawOld,hReuse,hAlias,hProjectiveMem,hDuplicateFalse,?_⟩
  · intro t
    exact ⟨(hNodup t).1,(hNodup t).2,hReal t,hOrdered t,
      (hReal t).nodup_endpointPairs hcY (hOrdered t) (hNodup t).2⟩
  · intro e
    apply Bool.eq_false_iff.mpr
    intro hLoop
    exact named_contactEdge_quotient_ne P ν name hQuotient e (beq_iff_eq.mp hLoop)

theorem exists_contact_peeling_edge_states {N cycle : ℕ} (P : LinePacking 3 N)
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
      ∀ e : ContactDart P,
        (Census.quotient cycle (name e.fst) == Census.quotient cycle (name e.snd)) = false := by
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  obtain ⟨_hUdata,B₀,⟨hBopen,hBsphere,hBclock⟩,H₀,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hRest⟩ :=
    exists_contact_peeling_edge_states_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole hhalf
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩

end LinePackings
