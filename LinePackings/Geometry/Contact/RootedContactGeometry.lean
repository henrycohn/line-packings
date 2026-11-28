module

public import LinePackings.Geometry.Topology.CyclicCutWords
public import LinePackings.Geometry.Contact.ContactMarkedOrder
public import LinePackings.Geometry.Contact.ContactOldBoundaryEdges

/-! # Boundary membership outside a retained original face prefix

The current root word consists of a face prefix and an original parent
suffix. Outside that prefix, a current old face vertex is an ORIGINAL old
vertex. A genuinely new next face edge is still new for the current disk.
The original parent suffix includes its actual closing root parameter.
-/

public section

namespace LinePackings

theorem rooted_contact_prefix_membership {N m L R : ℕ} (P : LinePacking 3 N)
    (hL : 0 < L) (root : Fin m) (g : Fin m → ContactDart P)
    (Φ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (f : Fin L → ContactDart P) (hR : R ≤ L)
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans_le hR⟩) :
    ∀ k, k < R → sphereContactArc P (f (((finRotate L)^k) ⟨0,hL⟩)) ⊆ Set.range Φ := by
  intro k hk
  have hclock : ((finRotate L)^k) (⟨0,hL⟩ : Fin L) = ⟨k,hk.trans_le hR⟩ :=
    Fin.ext (finRotate_pow_zero_val hL k (hk.trans_le hR))
  rw [hclock,← hprefix k hk,range_contact_marked_curve P root.pos g Φ hmark]
  exact Set.subset_iUnion (fun i => sphereContactArc P (g i)) (((finRotate m)^k) root)

theorem rooted_contact_vertex_old_of_outside_prefix {N m n L R J : ℕ} (P : LinePacking 3 N)
    (hL : 0 < L) (root : Fin m)
    (d : Fin n → ContactDart P) (Φold : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hOldMark : ∀ i t, Φold (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (g : Fin m → ContactDart P) (Φ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hhead : ∀ i, (g i).snd = (g (finRotate m i)).fst)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (hR : R ≤ L) (hJ : J ≤ n) (hm : m = R+(n-J))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans_le hR⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J, g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (t : Fin L) (ht : R ≤ t.val) (hmem : F (cyclicIntervalPoint t 0) ∈ Set.range Φ) :
    F (cyclicIntervalPoint t 0) ∈ Set.range Φold := by
  obtain ⟨_,hfinj,_,_⟩ := contact_marked_curve_incidence P hL f F hF hFmark
  have hpoint := hmem
  rw [hFmark,contactArcParam_zero] at hpoint
  obtain ⟨i,hi⟩ := (liftedSpherePoint_mem_marked_curve_iff P root.pos g hhead Φ hmark (f t).fst).mp hpoint
  rcases cyclic_family_prefix_suffix_cases root d f g hR hJ hm hprefix hsuffix i with
      ⟨k,hk,hg⟩ | ⟨j,_,hg⟩
  · rw [hg] at hi
    have heq := congrArg Fin.val (hfinj hi)
    omega
  · rw [hg] at hi
    refine ⟨cyclicIntervalPoint j 0,?_⟩
    exact ((hOldMark j 0).trans (contactArcParam_zero P (d j))).trans
      ((congrArg (liftedSpherePoint P) hi).trans ((hFmark t 0).trans (contactArcParam_zero P (f t))).symm)

theorem rooted_contact_new_edge {N m n L R J : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (hLength : 3 ≤ L) (root : Fin m)
    (d : Fin n → ContactDart P) (Φold : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hOldMark : ∀ i t, Φold (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (g : Fin m → ContactDart P) (Φ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (hR : R < L) (hJ : J ≤ n) (hm : m = R+(n-J))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans hR⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J, g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (hnew : ¬ sphereContactArc P (f ⟨R,hR⟩) ⊆ Set.range Φold) :
    ¬ sphereContactArc P (f ⟨R,hR⟩) ⊆ Set.range Φ := by
  intro hcur
  obtain ⟨hfhead,hfinj,_,_⟩ := contact_marked_curve_incidence P (by omega : 0 < L) f F hF hFmark
  obtain ⟨i,hi | hi⟩ := (sphereContactArc_subset_marked_curve_iff P root.pos g Φ hmark (f ⟨R,hR⟩)).mp hcur
  · rcases cyclic_family_prefix_suffix_cases root d f g hR.le hJ hm hprefix hsuffix i with
        ⟨k,hk,hg⟩ | ⟨j,_,hg⟩
    · rw [hg] at hi
      have hval := congrArg Fin.val (hfinj (congrArg (fun e : ContactDart P => e.fst) hi))
      change R = k.val at hval
      omega
    · exact hnew ((sphereContactArc_subset_marked_curve_iff P hn d Φold hOldMark _).mpr ⟨j,Or.inl (hi.trans hg)⟩)
  · rcases cyclic_family_prefix_suffix_cases root d f g hR.le hJ hm hprefix hsuffix i with
        ⟨k,hk,hg⟩ | ⟨j,_,hg⟩
    · rw [hg] at hi
      exact directed_cycle_dart_ne_symm (liftedContactGraph P.val) hLength f hfhead hfinj ⟨R,hR⟩ k hi
    · exact hnew ((sphereContactArc_subset_marked_curve_iff P hn d Φold hOldMark _).mpr
        ⟨j,Or.inr (hi.trans (congrArg SimpleGraph.Dart.symm hg))⟩)

theorem rooted_contact_tail_mark {N m n L R J : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (hL : 0 < L) (root : Fin m)
    (d : Fin n → ContactDart P) (Φold : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hOldMark : ∀ i t, Φold (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (hfirst : f ⟨0,hL⟩ = d ⟨0,hn⟩)
    (g : Fin m → ContactDart P) (Φ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (hR0 : 0 < R) (hR : R ≤ L) (hJ : J ≤ n) (hm : m = R+(n-J))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans_le hR⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J, g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (K : ℕ) (hJK : J ≤ K) (hKn : K ≤ n) :
    Φ (cyclicIntervalPoint (((finRotate m)^(R+(K-J))) root) 0) =
      Φold ((K : ℝ) : AddCircle (n : ℝ)) := by
  rcases lt_or_eq_of_le hKn with hlt | heq
  · have h := hsuffix (K-J) (by omega : K-J < n-J)
    have hindex : (⟨J+(K-J),by omega⟩ : Fin n) = ⟨K,hlt⟩ := Fin.ext (by change J+(K-J) = K; omega)
    rw [hindex] at h
    rw [hmark,h,← hOldMark,cyclicIntervalPoint_zero]
  · subst K
    rw [← hm,finRotate_pow_period,hmark]
    have h := hprefix 0 hR0
    rw [pow_zero,Equiv.Perm.one_apply] at h
    rw [h,hfirst,← hOldMark,cyclicIntervalPoint_zero,AddCircle.coe_period]
    simp only [Nat.cast_zero,AddCircle.coe_zero]

theorem contact_old_return_forward {N n L l : ℕ} (P : LinePacking 3 N)
    (hn : 3 ≤ n) (hLength : 3 ≤ L)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hfirst : f ⟨0,by omega⟩ = d ⟨0,by omega⟩)
    (r : Fin L) (J : Fin n) (hJ0 : 0 < J.val) (K : ℕ) (hJK : J.val < K) (hKn : K ≤ n)
    (hl : 0 < l)
    (hstart : F (cyclicIntervalPoint r 0) = Φ (cyclicIntervalPoint J 0))
    (hend : F (cyclicIntervalPoint (((finRotate L)^l) r) 0) = Φ ((K : ℝ) : AddCircle (n : ℝ)))
    (hnohit : ∀ k, 0 < k → k < l → F (cyclicIntervalPoint (((finRotate L)^k) r) 0) ∉ Set.range Φ)
    (hold : sphereContactArc P (f r) ⊆ Set.range Φ) :
    l = 1 ∧ K = J.val+1 ∧ f r = d J := by
  have hnp : 0 < n := by omega
  have hLp : 0 < L := by omega
  obtain ⟨hd,_,_,_⟩ := contact_marked_curve_incidence P hnp d Φ hΦ hmark
  obtain ⟨hf,hfinj,_,_⟩ := contact_marked_curve_incidence P hLp f F hF hFmark
  have hl1 : l = 1 := by
    by_contra hnot
    apply hnohit 1 (by decide) (by omega)
    rw [pow_one,← cyclicIntervalPoint_seam,hFmark]
    exact hold (contactArcParam_mem P (f r) 1)
  let k : Fin n := ⟨K%n,Nat.mod_lt K hnp⟩
  have hKmark : cyclicIntervalPoint k 0 = ((K : ℝ) : AddCircle (n : ℝ)) := by
    rw [cyclicIntervalPoint_zero]
    exact addCircle_nat_mod K n
  have hend1 : F (cyclicIntervalPoint (finRotate L r) 0) = Φ (cyclicIntervalPoint k 0) := by
    rw [hl1,pow_one] at hend
    exact hend.trans (congrArg Φ hKmark).symm
  have hs := contact_marked_vertex_eq P d f Φ F hmark hFmark J r hstart.symm
  have ht := (contact_marked_vertex_eq P d f Φ F hmark hFmark k (finRotate L r) hend1.symm).trans (hf r).symm
  have hdist : cyclicIndexDistance J k = K-J.val := by
    rcases lt_or_eq_of_le hKn with hlt | heq
    · have hk : k = (⟨K,hlt⟩ : Fin n) := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hk,cyclicIndexDistance_of_le J ⟨K,hlt⟩ (show J.val ≤ K from hJK.le)]
    · subst K
      have hk : k = (⟨0,hnp⟩ : Fin n) := Fin.ext (Nat.mod_self n)
      rw [hk,cyclicIndexDistance_of_gt J ⟨0,hnp⟩ (show 0 < J.val from hJ0)]
      change n-J.val+0 = n-J.val
      exact Nat.add_zero _
  have hne : J ≠ k := by
    intro h
    rw [← h,cyclicIndexDistance_self] at hdist
    omega
  rcases contact_old_edge_endpoint_indices P hnp d Φ hΦ hmark (f r) hold J k hs ht with hforward | hreverse
  · have hone := cyclicIndexDistance_rotate_pow J 1 (by omega : 1 < n)
    rw [pow_one,hforward] at hone
    refine ⟨hl1,by omega,?_⟩
    apply SimpleGraph.Dart.ext
    exact Prod.ext hs.symm (ht.symm.trans
      ((congrArg (fun i => (d i).fst) hforward.symm).trans (hd J).symm))
  · have hone := cyclicIndexDistance_rotate_pow k 1 (by omega : 1 < n)
    rw [pow_one,hreverse] at hone
    have hsum := cyclicIndexDistance_add_reverse J k hne
    rw [hdist,hone] at hsum
    have hK : K = n := by omega
    have hk : k = (⟨0,hnp⟩ : Fin n) := Fin.ext (by change K%n = 0; rw [hK,Nat.mod_self])
    have hedge : f r = (d k).symm := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext (hs.symm.trans
        ((congrArg (fun i => (d i).fst) hreverse.symm).trans (hd k).symm)) ht.symm
    rw [hk,← hfirst] at hedge
    exact False.elim (directed_cycle_dart_ne_symm (liftedContactGraph P.val) hLength f hf hfinj r ⟨0,hLp⟩ hedge)

end LinePackings
