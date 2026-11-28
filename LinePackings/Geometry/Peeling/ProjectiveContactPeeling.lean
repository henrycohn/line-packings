module

public import LinePackings.Geometry.Peeling.GlobalContactPeeling
public import LinePackings.Geometry.Spherical.AntipodalSuppliedRegions

/-! # Projective freshness in the same complete actual peeling history

The initial antipodal circle exchanges the supplied disk with its exterior.
An opposite lift of an old interior vertex therefore lies outside the
whole initial closure. Old boundary antipodes are themselves old boundary
vertices. The same constructed history and every chart are retained.
-/

public section

namespace LinePackings

open scoped OnePoint

private theorem exposed_projective_lift_cases {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (hfS : frontier S = Set.range Φ)
    (b : AddCircle (n : ℝ)) (hhalf : ∀ y, Φ (y+b) = unitSphereAntipode (Φ y))
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (done : List (ContactFaceBase P))
    (hDone : ∀ x ∈ done, closure (contactFace P x) ⊆ closure S)
    (w : LiftedVertex N)
    (hOld : ∃ v : LiftedVertex N, v.1 = w.1 ∧
      (v ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done, v ∈ contactFaceVertices P x)) :
    (w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done, w ∈ contactFaceVertices P x) ∨
      liftedSpherePoint P w ∉ closure S := by
  obtain ⟨v,hvw,hvOld⟩ := hOld
  rcases liftedVertex_eq_or_antipode_of_fst_eq hvw with hw | hw
  · subst w
    exact Or.inl hvOld
  · subst w
    by_cases hvBoundary : v ∈ Set.range (fun i => (d i).fst)
    · have hvPoint : liftedSpherePoint P v ∈ Set.range Φ :=
        (liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark v).mpr hvBoundary
      have hCurve := antipode_image_curve_of_halfturn (n : ℝ) Φ b hhalf
      have hAntiPoint : liftedSpherePoint P (liftedAntipode v) ∈ Set.range Φ := by
        rw [liftedSpherePoint_antipode]
        rw [← hCurve]
        exact Set.mem_image_of_mem unitSphereAntipode hvPoint
      exact Or.inl (Or.inl ((liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark _).mp hAntiPoint))
    · rcases hvOld with hvOld | ⟨x,hx,hv⟩
      · exact False.elim (hvBoundary hvOld)
      · have hvClosed : liftedSpherePoint P v ∈ closure S :=
          hDone x hx (frontier_subset_closure ((mem_contactFaceVertices P x v).mp hv))
        have hvNotFront : liftedSpherePoint P v ∉ frontier S := by
          intro hvFront
          rw [hfS] at hvFront
          exact hvBoundary ((liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark v).mp hvFront)
        have hvInside : liftedSpherePoint P v ∈ S := by
          have hUnion : liftedSpherePoint P v ∈ S ∪ frontier S :=
            closure_eq_self_union_frontier S ▸ hvClosed
          exact hUnion.resolve_right hvNotFront
        apply Or.inr
        rw [liftedSpherePoint_antipode]
        have hOutside : unitSphereAntipode (liftedSpherePoint P v) ∈ unitSphereAntipode '' S :=
          Set.mem_image_of_mem unitSphereAntipode hvInside
        rw [hAnti] at hOutside
        exact hOutside

theorem exists_initial_projective_contact_peeling_with_supplied_charts {N n : ℕ} (P : LinePacking 3 N)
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
    (hBclock : ∀ y, (B₀ (standardDiskBoundaryPoint (n : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = c y)
    (H₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S)
    (hHvalue : ∀ z, (H₀ z).val = T.symm ((B₀ z).val : OnePoint ℂ))
    (hHopen : H₀ '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S})
    (hHsphere : H₀ '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ})
    (hHclock : ∀ y, (H₀ (standardDiskBoundaryPoint (n : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = Φ y)
    (hpole : T.symm ∞ ∉ closure S)
    (b : AddCircle (n : ℝ)) (hhalf : ∀ y, Φ (y+b) = unitSphereAntipode (Φ y))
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
      (dn root = n ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S ∧ HEq (dB root) B₀ ∧ HEq (dH root) H₀) ∧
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
      ∀ t, ∀ w : LiftedVertex N,
        (∃ v : LiftedVertex N, v.1 = w.1 ∧
          (v ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, v ∈ contactFaceVertices P x)) →
        ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
          w ∈ Set.range (fun j => (dd i j).fst) := by
  have hnp : 0 < n := by omega
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  have hAnti := (antipode_image_supplied_polygon_region hn c hc hseg Φ T hTΦ
    U hUne hUoff hUbounded hUcomponent S hSdef b hhalf).1
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,
    hStart,hState,hOccurs,hFaces,hSteps⟩ :=
    exists_global_contact_peeling_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole
  refine ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hDisk,hSub,waiting,done,
    hStart,hState,hOccurs,hFaces,hSteps,?_⟩
  intro t w hOld i hi
  obtain ⟨_hLength,_hNodup,_hPair,hDone,_hSeparate,_hClosed,_hOpen,_hWaiting,_hComponents,hRaw⟩ := hState t
  have hDoneClosed : ∀ x ∈ done t, closure (contactFace P x) ⊆ closure S :=
    fun x hx => closure_mono (hDone x hx)
  rcases exposed_projective_lift_cases P hnp d hhead Φ hmark S hfS b hhalf hAnti (done t) hDoneClosed w hOld with
    hRawOld | hOutside
  · exact hRaw w hRawOld i hi
  · constructor
    · intro hw
      exact False.elim (hOutside ((hSub i).2 hw))
    · intro hw
      obtain ⟨hHead,_hInj,_hPhi,hMark,_hC,_hSeg,_hT,_hOpenU,_hConnU,_hCompactU,_hfU,_hIntU,
        _hChar,_hOff,_hBounded,_hComponent,_hSdef,_hOpenS,_hConnS,hFront,_hCharts⟩ := hDisk i
      have hPoint : liftedSpherePoint P w ∈ Set.range (dPhi i) :=
        (liftedSpherePoint_mem_marked_curve_iff P (by have := hdn i; omega) (dd i) hHead (dPhi i) hMark w).mpr hw
      have hClosed : liftedSpherePoint P w ∈ closure (dS i) := frontier_subset_closure (hFront.symm ▸ hPoint)
      exact False.elim (hOutside ((hSub i).2 hClosed))

theorem exists_initial_projective_contact_peeling {N n : ℕ} (P : LinePacking 3 N)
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
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (b : AddCircle (n : ℝ)) (hhalf : ∀ y, Φ (y+b) = unitSphereAntipode (Φ y))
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
      (dn root = n ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S) ∧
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
      ∀ t, ∀ w : LiftedVertex N,
        (∃ v : LiftedVertex N, v.1 = w.1 ∧
          (v ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, v ∈ contactFaceVertices P x)) →
        ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
          w ∈ Set.range (fun j => (dd i j).fst) := by
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  obtain ⟨_hUdata,B₀,⟨hBopen,hBsphere,hBclock⟩,H₀,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hRest⟩ :=
    exists_initial_projective_contact_peeling_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole b hhalf
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩

end LinePackings
