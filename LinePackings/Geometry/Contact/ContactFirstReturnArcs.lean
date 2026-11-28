module

public import LinePackings.Geometry.Contact.ContactBoundaryTrace
public import LinePackings.Geometry.Topology.CyclicFirstReturn
public import LinePackings.Geometry.Topology.CyclicPrefixArcs
import Mathlib.Tactic.NormNum

/-! # Every point of the actual first-return contact arc is proper

The finite first-return data exclude internal old-boundary vertices. Exact
contact-edge intersections exclude every other boundary crossing. The full
face closure then places every open arc point in the selected region.
All original contact parameters and both original endpoint marks remain.
-/

public section

namespace LinePackings

theorem contact_first_return_arc_properties {N n L m : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (hm : 0 < m) (hmL : m < L)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (S : Set (UnitSphere (Space 3))) (hfS : frontier S = Set.range Φ)
    (hFcl : Set.range F ⊆ closure S) (r : Fin L)
    (hstart : F (cyclicIntervalPoint r 0) ∈ Set.range Φ)
    (hend : F (cyclicIntervalPoint (((finRotate L)^m) r) 0) ∈ Set.range Φ)
    (hnohit : ∀ k, 0 < k → k < m → F (cyclicIntervalPoint (((finRotate L)^k) r) 0) ∉ Set.range Φ)
    (hedges : ∀ k, k < m → ¬ sphereContactArc P (f (((finRotate L)^k) r)) ⊆ Set.range Φ) :
    let a := cyclicPrefixArc F m r
    ∃ j k : Fin n, j ≠ k ∧ Topology.IsClosedEmbedding a ∧
      a 0 = Φ (cyclicIntervalPoint j 0) ∧ a 1 = Φ (cyclicIntervalPoint k 0) ∧
      Set.range a ⊆ Set.range F ∧ Set.range a ⊆ closure S ∧
      (∀ i : Fin m, ∀ t, a (arcIntervalPoint hm i t) =
        contactArcParam P (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) t) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ ∧ a t ∈ S := by
  let a := cyclicPrefixArc F m r
  have ha : Topology.IsClosedEmbedding a := isClosedEmbedding_cyclicPrefixArc hm hmL F hF r
  have hsub : Set.range a ⊆ Set.range F := by
    rintro z ⟨t,rfl⟩
    exact ⟨((((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (L : ℝ))+cyclicIntervalPoint r 0),rfl⟩
  have hcl : Set.range a ⊆ closure S := hsub.trans hFcl
  have hpiece (i : Fin m) (t : unitInterval) : a (arcIntervalPoint hm i t) =
      contactArcParam P (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) t := by
    dsimp only [a]
    rw [cyclicPrefixArc_piece hm hmL F r i t,hFmark]
  have hproperOff (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : a t ∉ Set.range Φ := by
    obtain ⟨⟨i,s⟩,rfl⟩ := arcIntervalPoint_surjective hm t
    dsimp only [a]
    rw [cyclicPrefixArc_piece hm hmL F r i s]
    by_cases hs0 : s = 0
    · subst s
      have hi0 : 0 < i.val := by
        by_contra hbad
        have hiz : i.val = 0 := by omega
        exact ht0 (arcIntervalPoint_zero hm i hiz)
      rw [finCycle_eq_finRotate_pow]
      exact hnohit i.val hi0 i.isLt
    · by_cases hs1 : s = 1
      · subst s
        have hi1 : i.val+1 < m := by
          by_contra hbad
          have hieq : i.val+1 = m := by omega
          exact ht1 (arcIntervalPoint_one hm i hieq)
        rw [cyclicIntervalPoint_seam,finCycle_eq_finRotate_pow,finRotate_apply_pow]
        exact hnohit (i.val+1) (Nat.succ_pos _) hi1
      · rw [hFmark]
        have hnot : ¬ sphereContactArc P (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) ⊆ Set.range Φ := by
          rw [finCycle_eq_finRotate_pow]
          exact hedges i.val i.isLt
        exact open_contactArc_avoids_marked_curve P hn d Φ hmark
          (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) hnot s hs0 hs1
  have hproper (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : a t ∉ Set.range Φ ∧ a t ∈ S := by
    have hoff := hproperOff t ht0 ht1
    have hc := hcl (Set.mem_range_self t)
    rw [closure_eq_self_union_frontier,hfS] at hc
    exact ⟨hoff,hc.resolve_right hoff⟩
  have ha0 : a 0 = F (cyclicIntervalPoint r 0) := cyclicPrefixArc_zero F m r
  have hlast : (((m : ℝ) : AddCircle (L : ℝ))+cyclicIntervalPoint r 0) =
      cyclicIntervalPoint (((finRotate L)^m) r) 0 := by
    rw [cyclicIntervalPoint_rotate_pow]
    exact add_comm _ _
  have ha1 : a 1 = F (cyclicIntervalPoint (((finRotate L)^m) r) 0) :=
    (cyclicPrefixArc_one F m r).trans (congrArg F hlast)
  have hstartV : liftedSpherePoint P (f r).fst ∈ Set.range Φ :=
    ((hFmark r 0).trans (contactArcParam_zero P (f r))) ▸ hstart
  have hendV : liftedSpherePoint P (f (((finRotate L)^m) r)).fst ∈ Set.range Φ :=
    ((hFmark _ 0).trans (contactArcParam_zero P (f _))) ▸ hend
  obtain ⟨j,hj⟩ := (liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark (f r).fst).mp hstartV
  obtain ⟨k,hk⟩ := (liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark
    (f (((finRotate L)^m) r)).fst).mp hendV
  have haj : a 0 = Φ (cyclicIntervalPoint j 0) := ha0.trans ((hFmark r 0).trans
    ((contactArcParam_zero P (f r)).trans ((congrArg (liftedSpherePoint P) hj.symm).trans
      ((hmark j 0).trans (contactArcParam_zero P (d j))).symm)))
  have hak : a 1 = Φ (cyclicIntervalPoint k 0) := ha1.trans ((hFmark _ 0).trans
    ((contactArcParam_zero P (f _)).trans ((congrArg (liftedSpherePoint P) hk.symm).trans
      ((hmark k 0).trans (contactArcParam_zero P (d k))).symm)))
  have hjk : j ≠ k := by
    intro h
    have h01 : (0 : unitInterval) = 1 := ha.injective
      (haj.trans ((congrArg (fun i => Φ (cyclicIntervalPoint i 0)) h).trans hak.symm))
    have hv := congrArg Subtype.val h01
    norm_num at hv
  exact ⟨j,k,hjk,ha,haj,hak,hsub,hcl,hpiece,hproper⟩

end LinePackings
