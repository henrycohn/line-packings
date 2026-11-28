module

public import LinePackings.Geometry.SplitChordCircles
public import LinePackings.Geometry.PrefixChordEdges
public import LinePackings.Geometry.Topology.PolygonSplitVertices

/-! # Two strictly smaller marked polygon boundaries from the same diagonal

Every old edge keeps its full parameter interval, including the original
cyclic wrap. The two closing edges traverse the same chord in opposite
orders. Exact curve and vertex intersections and complete old vertex coverage
are retained. This constructs boundary curves, without assuming filled disks.
-/

public section

namespace LinePackings

theorem exists_marked_polygon_split {n : ℕ} (hn : 4 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (j k : Fin n) (hjk : j ≠ k) (hnextjk : finRotate n j ≠ k) (hnextkj : finRotate n k ≠ j)
    (havoid : Disjoint (openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k)) (Set.range c)) :
    ∃ m q : ℕ, m = cyclicIndexDistance j k ∧ m+q = n ∧
      3 ≤ m+1 ∧ m+1 < n ∧ 3 ≤ q+1 ∧ q+1 < n ∧
    ∃ F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ, ∃ G : AddCircle ((q+1 : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+1 : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval, F (cyclicIntervalPoint (Fin.last m) t) =
        AffineMap.lineMap (cyclicPolygon c k) (cyclicPolygon c j) (t : ℝ)) ∧
      (∀ t : unitInterval, G (cyclicIntervalPoint (Fin.last q) t) =
        AffineMap.lineMap (cyclicPolygon c j) (cyclicPolygon c k) (t : ℝ)) ∧
      (∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
        segment ℝ (F (cyclicIntervalPoint i 0)) (F (cyclicIntervalPoint (finRotate (m+1) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => G (cyclicIntervalPoint i t)) =
        segment ℝ (G (cyclicIntervalPoint i 0)) (G (cyclicIntervalPoint (finRotate (q+1) i) 0))) ∧
      (∀ i : Fin (m+1), F (cyclicIntervalPoint i 0) =
        c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ i : Fin (q+1), G (cyclicIntervalPoint i 0) =
        c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc (m : ℝ) (n : ℝ) ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range F ∩ Set.range G = segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range F ∪ Set.range G = Set.range c ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range (cyclicPolygon F) ∩ Set.range (cyclicPolygon G) = {cyclicPolygon c j,cyclicPolygon c k} ∧
      Set.range (cyclicPolygon F) ∪ Set.range (cyclicPolygon G) = Set.range (cyclicPolygon c) ∧
      (∀ t : unitInterval, F (cyclicIntervalPoint (Fin.last m) t) =
        G (cyclicIntervalPoint (Fin.last q) (unitInterval.symm t))) ∧
      segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∩ Set.range c =
        {cyclicPolygon c j,cyclicPolygon c k} := by
  let m := cyclicIndexDistance j k
  let q := n-m
  obtain ⟨hm2,hmn2⟩ := cyclicIndexDistance_bounds hn j k hjk hnextjk hnextkj
  have hmn : m < n := cyclicIndexDistance_lt j k
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hqn : q < n := by dsimp [q]; omega
  have hsum : m+q = n := by dsimp [q]; omega
  have hm0 : 0 < m := by omega
  have hq0 : 0 < q := by omega
  have hK : (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) = cyclicIntervalPoint k 0 :=
    (cyclicIntervalPoint_cyclicIndexDistance j k).symm
  have havoid' : Disjoint
      (openSegment ℝ (c (cyclicIntervalPoint j 0))
        (c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))) (Set.range c) := by
    rw [hK]
    exact havoid
  obtain ⟨F,G,hF,hG,hFleft,hFclose,hGleft,hGclose,hFrange,hGrange,hinter,hunion,hreverse⟩ :=
    exists_nat_split_chord_circles hm0 hq0 hsum c hc (cyclicIntervalPoint j 0) havoid'
  have hsR : (m : ℝ)+(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hdiff : (n : ℝ)-(m : ℝ) = (q : ℝ) := by linarith only [hsR]
  have hJ : (((q : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) = cyclicIntervalPoint j 0 := by
    have h := addCircle_complement_add (p := (n : ℝ)) (m := (m : ℝ)) (cyclicIntervalPoint j 0)
    rw [hdiff,hK] at h
    exact h
  have hGleft' (x : ℝ) (hx : x ∈ Set.Icc 0 (q : ℝ)) :
      G (x : AddCircle ((q+1 : ℕ) : ℝ)) = c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) := by
    apply (hGleft x hx).trans
    apply congrArg c
    rw [AddCircle.coe_add]
    calc
      ((m : ℝ) : AddCircle (n : ℝ))+(x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 =
          (x : AddCircle (n : ℝ))+(((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by ac_rfl
      _ = _ := congrArg (fun z : AddCircle (n : ℝ) => (x : AddCircle (n : ℝ))+z) hK
  have hGclose' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      G (((q : ℝ)+t : ℝ) : AddCircle ((q+1 : ℕ) : ℝ)) =
        AffineMap.lineMap (c (((q : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0))
          (c (cyclicIntervalPoint k 0)) t := by
    rw [hJ]
    simpa only [hK] using hGclose t ht
  have hFseg := prefix_chord_circle_straight_edges hmn c j hseg F hFleft hFclose
  have hGseg := prefix_chord_circle_straight_edges hqn c k hseg G hGleft' hGclose'
  have hFV := prefix_chord_circle_vertices c j F hFleft
  have hGV := prefix_chord_circle_vertices c k G hGleft'
  have hF0 : cyclicPolygon F (0 : Fin (m+1)) = cyclicPolygon c j := by
    change F (cyclicIntervalPoint (0 : Fin (m+1)) 0) = c (cyclicIntervalPoint j 0)
    simpa only [Fin.val_zero,Nat.cast_zero,AddCircle.coe_zero,zero_add] using hFV 0
  have hFlast : cyclicPolygon F (Fin.last m) = cyclicPolygon c k :=
    (hFV (Fin.last m)).trans (congrArg c hK)
  have hG0 : cyclicPolygon G (0 : Fin (q+1)) = cyclicPolygon c k := by
    change G (cyclicIntervalPoint (0 : Fin (q+1)) 0) = c (cyclicIntervalPoint k 0)
    simpa only [Fin.val_zero,Nat.cast_zero,AddCircle.coe_zero,zero_add] using hGV 0
  have hGlast : cyclicPolygon G (Fin.last q) = cyclicPolygon c j :=
    (hGV (Fin.last q)).trans (congrArg c hJ)
  have hFends : {cyclicPolygon c j,cyclicPolygon c k} ⊆ Set.range (cyclicPolygon F) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · exact ⟨0,hF0.trans hz.symm⟩
    · exact ⟨Fin.last m,hFlast.trans (Set.mem_singleton_iff.mp hz).symm⟩
  have hGends : {cyclicPolygon c j,cyclicPolygon c k} ⊆ Set.range (cyclicPolygon G) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · exact ⟨Fin.last q,hGlast.trans hz.symm⟩
    · exact ⟨0,hG0.trans (Set.mem_singleton_iff.mp hz).symm⟩
  rw [hK] at hFrange hGrange hinter hunion
  have hVunion := split_circle_vertex_union hm0 hq0 hsum c j k hK.symm F G hFV hGV
  have hVinter := split_circle_vertex_inter c F G hVunion hinter havoid hFends hGends
  have hDinter := segment_inter_eq_pair_of_open_disjoint (Set.range c)
    (Set.mem_range_self (cyclicIntervalPoint j 0)) (Set.mem_range_self (cyclicIntervalPoint k 0)) havoid
  refine ⟨m,q,rfl,hsum,by omega,by omega,by omega,by omega,F,G,hF,hG,hFleft,hGleft',
    ?_,?_,hFseg,hGseg,hFV,hGV,hFrange,hGrange,hinter,hunion,hVinter,hVunion,?_,hDinter⟩
  · intro t
    have h := hFclose (t : ℝ) t.property
    rw [hK] at h
    exact h
  · intro t
    have h := hGclose (t : ℝ) t.property
    rw [hK] at h
    exact h
  · intro t
    exact hreverse (t : ℝ) t.property

end LinePackings
