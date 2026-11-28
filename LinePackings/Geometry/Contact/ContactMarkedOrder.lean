module

public import LinePackings.Geometry.Contact.ContactArcCutBoundaries
public import LinePackings.Geometry.DirectedCyclePrefixes
public import LinePackings.Geometry.Topology.CyclicDistanceOrder
public import LinePackings.Geometry.Topology.CyclicPrefixArcs

/-! # Original marked contact clocks, old visits and first-return order

The full sphere parameters identify the actual contact darts. A common
trace and first dart determine the whole marked cycle. Before a departing
face edge, the original face clock follows the parent's rooted clock;
its next old endpoint is strictly later or is the closing root.
-/

public section

namespace LinePackings

theorem cyclicIntervalPoint_zero_injective {n : ℕ} :
    Function.Injective (fun i : Fin n => cyclicIntervalPoint i 0) := by
  intro i j h
  rcases (cyclicIntervalPoint_eq_iff i j 0 0).mp h with
    ⟨hij,_⟩ | ⟨hbad,_,_⟩ | ⟨_,hbad,_⟩
  · exact hij
  · exact False.elim ((zero_ne_one : (0 : unitInterval) ≠ 1) hbad)
  · exact False.elim ((zero_ne_one : (0 : unitInterval) ≠ 1) hbad)

theorem contact_marked_cycle_eq_of_range_eq {N n : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (d f : Fin n → ContactDart P)
    (Φ F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ) (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hfirst : f ⟨0,hn⟩ = d ⟨0,hn⟩) (hrange : Set.range F = Set.range Φ) :
    f = d ∧ F = Φ := by
  obtain ⟨hd,hdi,_,_⟩ := contact_marked_curve_incidence P hn d Φ hΦ hmark
  obtain ⟨hf,hfi,_,_⟩ := contact_marked_curve_incidence P hn f F hF hFmark
  have hold (i : Fin n) : ∃ j, f i = d j ∨ f i = (d j).symm := by
    apply (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark (f i)).mp
    rw [← hrange,range_contact_marked_curve P hn f F hFmark]
    exact Set.subset_iUnion (fun j => sphereContactArc P (f j)) i
  have hfd := directed_cycle_eq_of_old_edges (liftedContactGraph P.val) hn d f hd hf hdi hfi hfirst hold
  refine ⟨hfd,?_⟩
  funext y
  obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn y
  rw [hFmark,hfd,← hmark]

theorem proper_arc_old_mark_mem_iff {X : Type*} {n : ℕ}
    (Φ : AddCircle (n : ℝ) → X) (hinj : Function.Injective Φ)
    (a : unitInterval → X) (j k : Fin n)
    (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0))
    (hproper : ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ) (i : Fin n) :
    Φ (cyclicIntervalPoint i 0) ∈ Set.range a ↔ i = j ∨ i = k := by
  constructor
  · rintro ⟨t,ht⟩
    by_cases ht0 : t = 0
    · subst t
      exact Or.inl (cyclicIntervalPoint_zero_injective (hinj (ht.symm.trans ha0)))
    · by_cases ht1 : t = 1
      · subst t
        exact Or.inr (cyclicIntervalPoint_zero_injective (hinj (ht.symm.trans ha1)))
      · exact False.elim (hproper t ht0 ht1 ⟨cyclicIntervalPoint i 0,ht.symm⟩)
  · rintro (rfl | rfl)
    · exact ⟨0,ha0⟩
    · exact ⟨1,ha1⟩

theorem proper_arc_avoids_open_contact_boundary_edge {N n : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (a : unitInterval → UnitSphere (Space 3)) (j k : Fin n)
    (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0))
    (hproper : ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ)
    (i : Fin n) (s : unitInterval) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    contactArcParam P (d i) s ∉ Set.range a := by
  rintro ⟨t,ht⟩
  have hend (q : Fin n) (h : contactArcParam P (d i) s = Φ (cyclicIntervalPoint q 0)) : False := by
    rw [hmark,contactArcParam_zero] at h
    rcases (contactArcParam_eq_liftedSpherePoint_iff P (d i) s (d q).fst).mp h with ⟨hs,_⟩ | ⟨hs,_⟩
    · exact hs0 hs
    · exact hs1 hs
  by_cases ht0 : t = 0
  · subst t
    exact hend j (ht.symm.trans ha0)
  · by_cases ht1 : t = 1
    · subst t
      exact hend k (ht.symm.trans ha1)
    · exact hproper t ht0 ht1 ⟨cyclicIntervalPoint i s,(hmark i s).trans ht.symm⟩

theorem contact_first_return_order {N n L m : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (hL : 0 < L) (hm : 0 < m)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (root : Fin n) (hfirst : f ⟨0,hL⟩ = d root) (r : Fin L)
    (hnonwrap : r.val+m ≤ L)
    (hbefore : ∀ q, q < r.val → sphereContactArc P (f (((finRotate L)^q) ⟨0,hL⟩)) ⊆ Set.range Φ)
    (a : unitInterval → UnitSphere (Space 3)) (hformula : ∀ t, a t = cyclicPrefixArc F m r t)
    (j k : Fin n) (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0)) :
    r.val < n ∧ cyclicIndexDistance root j = r.val ∧
      (∀ q, q < r.val → f (((finRotate L)^q) ⟨0,hL⟩) = d (((finRotate n)^q) root)) ∧
      ((r.val+m = L ∧ k = root) ∨
        (r.val+m < L ∧ r.val < cyclicIndexDistance root k)) := by
  obtain ⟨hd,hdi,_,_⟩ := contact_marked_curve_incidence P hn d Φ hΦ hmark
  obtain ⟨hf,hfi,_,_⟩ := contact_marked_curve_incidence P hL f F hF hFmark
  obtain ⟨hrn,hprefix,hvertices⟩ := directed_cycle_old_prefix (liftedContactGraph P.val)
    hn hL d hd hdi f hf hfi root hfirst r (fun q hq =>
      (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark _).mp (hbefore q hq))
  have hrclock : ((finRotate L)^r.val) (⟨0,hL⟩ : Fin L) = r :=
    Fin.ext (finRotate_pow_zero_val hL r.val r.isLt)
  have hendclock : ((finRotate L)^m) r = ((finRotate L)^(r.val+m)) (⟨0,hL⟩ : Fin L) := by
    exact (congrArg (fun q => ((finRotate L)^m) q) hrclock.symm).trans
      (finRotate_pow_add_apply ⟨0,hL⟩ r.val m)
  have haF0 : a 0 = F (cyclicIntervalPoint r 0) := (hformula 0).trans (cyclicPrefixArc_zero F m r)
  have haF1 : a 1 = F (cyclicIntervalPoint (((finRotate L)^m) r) 0) := by
    rw [hformula,cyclicPrefixArc_one,cyclicIntervalPoint_rotate_pow]
    exact congrArg F (add_comm _ _)
  rw [hendclock] at haF1
  have hmarkeq (i : Fin n) (q : Fin L)
      (h : Φ (cyclicIntervalPoint i 0) = F (cyclicIntervalPoint q 0)) : (d i).fst = (f q).fst := by
    have heq := ((hmark i 0).trans (contactArcParam_zero P (d i))).symm.trans
      (h.trans ((hFmark q 0).trans (contactArcParam_zero P (f q))))
    exact liftedPoint_injective P.property (congrArg Subtype.val heq)
  have hstart := hmarkeq j r (ha0.symm.trans haF0)
  have hvr := hvertices r.val le_rfl
  rw [hrclock] at hvr
  have hj : j = ((finRotate n)^r.val) root := hdi (hstart.trans hvr)
  refine ⟨hrn,?_,hprefix,?_⟩
  · rw [hj]
    exact cyclicIndexDistance_rotate_pow root r.val hrn
  · have hreturn := hmarkeq k _ (ha1.symm.trans haF1)
    rcases lt_or_eq_of_le hnonwrap with hlt | heq
    · apply Or.inr
      refine ⟨hlt,?_⟩
      by_contra hnot
      have hkle : cyclicIndexDistance root k ≤ r.val := by omega
      have hclockk : ((finRotate n)^(cyclicIndexDistance root k)) root = k := by
        rw [← finCycle_eq_finRotate_pow root ⟨cyclicIndexDistance root k,cyclicIndexDistance_lt root k⟩]
        exact cyclicIndexDistance_spec root k
      have hv := hvertices (cyclicIndexDistance root k) hkle
      rw [hclockk] at hv
      have hindices := congrArg Fin.val (hfi (hv.trans hreturn))
      rw [finRotate_pow_zero_val hL _ (hkle.trans_lt r.isLt),finRotate_pow_zero_val hL _ hlt] at hindices
      omega
    · apply Or.inl
      refine ⟨heq,?_⟩
      rw [heq,finRotate_pow_period,hfirst] at hreturn
      exact hdi hreturn

end LinePackings
