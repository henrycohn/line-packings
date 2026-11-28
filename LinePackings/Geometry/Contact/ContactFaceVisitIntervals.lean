module

public import LinePackings.Geometry.Contact.ContactFacePeelingCuts
public import LinePackings.Geometry.Contact.ContactCutRootOrder

/-! # Consecutive old face visits have no old face vertex between them

The supplied original face clock may be used at ANY consecutive boundary
visits. The whole original J,T cut constructs the actual gap away from the
root edge. Every original boundary mark in its open interval is excluded
from the whole face closure, in either direction of the selected arc.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem contact_face_return_no_intermediate_old_mark {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hx : x.val ∈ S)
    (he0 : sphereContactArc P (d ⟨0,by omega⟩) ⊆ frontier (contactFace P x))
    {L l : ℕ} (hl : 0 < l) (hlL : l < L)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hFrange : Set.range Fface = frontier (contactFace P x)) (r : Fin L) (j k : Fin n)
    (hjpos : 0 < j.val) (hkpos : 0 < k.val)
    (hstart : Fface (cyclicIntervalPoint r 0) = Φ (cyclicIntervalPoint j 0))
    (hend : Fface (cyclicIntervalPoint (((finRotate L)^l) r) 0) = Φ (cyclicIntervalPoint k 0))
    (hnohit : ∀ q, 0 < q → q < l → Fface (cyclicIntervalPoint (((finRotate L)^q) r) 0) ∉ Set.range Φ)
    (hoffEdges : ∀ q, q < l → ¬ sphereContactArc P (f (((finRotate L)^q) r)) ⊆ Set.range Φ) :
    ∀ i : Fin n, min j.val k.val < i.val → i.val < max j.val k.val →
      liftedSpherePoint P (d i).fst ∉ closure (contactFace P x) := by
  let : Fact ((0 : ℝ) < (n : ℝ)) := ⟨Nat.cast_pos.mpr (by omega : 0 < n)⟩
  have hΦvalue : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦvalue]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  have htrace : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P (by omega : 0 < n) d Φ hmark
  obtain ⟨hfaceS,hclFaceS⟩ := contactFace_subset_open_boundary_region P S hoS hS.isPreconnected htrace x hx
  have hFcl : Set.range Fface ⊆ closure S := by
    rw [hFrange]
    exact frontier_subset_closure.trans hclFaceS
  let a := cyclicPrefixArc Fface l r
  obtain ⟨j',k',hjk,ha,ha0,ha1,hsubF,hacl,hpiece,hproper⟩ :=
    contact_first_return_arc_properties P (by omega : 0 < n) hl hlL d hhead Φ hmark f Fface hFface hFmark
      S hfS hFcl r ⟨cyclicIntervalPoint j 0,hstart.symm⟩ ⟨cyclicIntervalPoint k 0,hend.symm⟩ hnohit hoffEdges
  have haStart : a 0 = Φ (cyclicIntervalPoint j 0) := (cyclicPrefixArc_zero Fface l r).trans hstart
  have haEnd : a 1 = Φ (cyclicIntervalPoint k 0) := by
    have hlast : (((l : ℝ) : AddCircle (L : ℝ))+cyclicIntervalPoint r 0) =
        cyclicIntervalPoint (((finRotate L)^l) r) 0 := by
      rw [cyclicIntervalPoint_rotate_pow]
      exact add_comm _ _
    exact (cyclicPrefixArc_one Fface l r).trans ((congrArg Fface hlast).trans hend)
  have hj' : j' = j := cyclicIntervalPoint_zero_injective (hΦ.injective (ha0.symm.trans haStart))
  have hk' : k' = k := cyclicIntervalPoint_zero_injective (hΦ.injective (ha1.symm.trans haEnd))
  rw [hj'] at ha0
  rw [hk'] at ha1
  rw [hj',hk'] at hjk
  have hformula (t : unitInterval) : a t = cyclicPrefixArc Fface l r t := rfl
  have hafront : Set.range a ⊆ frontier (contactFace P x) := by rw [← hFrange]; exact hsubF
  obtain ⟨cface,hcface,hcfaceMem,hTFface,hcfacePiece,A,hA,hAformula,hA0,hA1,hArange,hApiece,hAseg,hAdiagram⟩ :=
    exists_supplied_contact_planar_prefix_arc P hc0 hstar hl hlL r F₀ C hC ψ J g0 w0 hheight hbound hJ T hTpatch f Fface hFface hFmark
  have hTA (t : unitInterval) : T (a t) = (A t : OnePoint ℂ) := by
    rw [hformula t]
    exact hAdiagram t
  obtain ⟨hoU,hUne,hUconn,hUcompact,hUfront,hUint,hUcomp,hUchar,hAinside,hAcl,Bparent,hBopen,hBsphere,hBclock,
    m1,m2,hmdist,hsum,hm1,hm2,hm1l,hm2l,c1,c2,hc1,hc2,hc1old,hc2old,hc1arc,hc2arc,hc1piece,hc2piece,hc1seg,hc2seg,
    hc1range,hc2range,hcInter,hcUnion,hAinter,hreverse,hwitness,U1,U2,ho1,ho2,hne1,hne2,hconn1,hconn2,hcompact1,hcompact2,
    hf1,hf2,hint1,hint2,hcomp1,hcomp2,hchar1,hchar2,hU1U,hU2U,hcl1U,hcl2U,hdisU,hclInterU,hclUnionU,hopenUnionU,hcutComp1,hcutComp2,
    B1,hB1open,hB1sphere,hB1clock,hB1arc,B2,hB2open,hB2sphere,hB2clock,hB2arc,
    Phi1,Phi2,hPhi1,hPhi2,hPhi1value,hPhi2value,hTPhi1,hTPhi2,hPhi1old,hPhi2old,hPhi1arc,hPhi2arc,hPhi1piece,hPhi2piece,
    hPhiInter,hPhiUnion,D1,D2,hD1def,hD2def,hD1open,hD2open,hD1conn,hD2conn,hD1compact,hD2compact,hD1front,hD2front,hD1int,hD2int,
    hD1S,hD2S,hclD1S,hclD2S,hDdis,hDinter,hDunion,hDopenUnion,hDcomp1,hDcomp2,
    H1,hH1value,hH1open,hH1sphere,hH1clock,hH1arc,hpole1,H2,hH2value,hH2open,hH2sphere,hH2clock,hH2arc,hpole2⟩ :=
    exists_spherical_clocked_arc_cut hn hl c hc hseg Φ T hTΦ U hUoff hUbounded hUcomponent
      S hSdef j k A a ha hTA ha0 ha1 hAseg (fun t ht0 ht1 => (hproper t ht0 ht1).2)
  let b1 (i : Fin l) : ContactDart P := (f (finCycle r ⟨i.rev.val,i.rev.isLt.trans hlL⟩)).symm
  let b2 (i : Fin l) : ContactDart P := f (finCycle r ⟨i.val,i.isLt.trans hlL⟩)
  have hclose1 (i : Fin l) (t : unitInterval) :
      Phi1 (cyclicIntervalPoint (⟨m1+i.val,by omega⟩ : Fin (m1+l)) t) = contactArcParam P (b1 i) t := by
    have hs := contactArcParam_symm P (f (finCycle r ⟨i.rev.val,i.rev.isLt.trans hlL⟩)) (unitInterval.symm t)
    rw [unitInterval.symm_symm] at hs
    exact (hPhi1piece i t).trans ((hpiece i.rev (unitInterval.symm t)).trans hs.symm)
  have hclose2 (i : Fin l) (t : unitInterval) :
      Phi2 (cyclicIntervalPoint (⟨m2+i.val,by omega⟩ : Fin (m2+l)) t) = contactArcParam P (b2 i) t :=
    (hPhi2piece i t).trans (hpiece i t)
  have hm1n : m1 < n := by omega
  have hm2n : m2 < n := by omega
  obtain ⟨g1,hg1old,hg1close,hg1mark,hg1head,hg1inj,hg1range,hg1vertices⟩ :=
    exists_contact_prefix_boundary_darts P hl hm1n d Φ hmark j b1 Phi1 hPhi1 hPhi1old hclose1
  obtain ⟨g2,hg2old,hg2close,hg2mark,hg2head,hg2inj,hg2range,hg2vertices⟩ :=
    exists_contact_prefix_boundary_darts P hl hm2n d Φ hmark k b2 Phi2 hPhi2 hPhi2old hclose2
  have hg1old' (i : Fin (m1+l)) (hi : i.val < m1) : g1 i = d (((finRotate n)^i.val) j) :=
    (hg1old i hi).trans (congrArg d (finCycle_eq_finRotate_pow j ⟨i.val,hi.trans hm1n⟩))
  have hg2old' (i : Fin (m2+l)) (hi : i.val < m2) : g2 i = d (((finRotate n)^i.val) k) :=
    (hg2old i hi).trans (congrArg d (finCycle_eq_finRotate_pow k ⟨i.val,hi.trans hm2n⟩))
  have hfirstArc : sphereContactArc P (f r) ⊆ Set.range a :=
    first_contact_edge_subset_prefix_image P hl hlL f r a hpiece
  have hfirstOld : ¬ sphereContactArc P (f r) ⊆ frontier S := by
    rw [hfS]
    simpa only [pow_zero,Equiv.Perm.one_apply] using hoffEdges 0 hl
  have hprogress := contactFace_arc_cut_progress P x S hoS hfaceS a hafront (f r) hfirstArc hfirstOld
    D1 D2 hD1open hD2open hD1S hD2S hDdis hDinter hDopenUnion hDcomp1 hDcomp2
  let root : Fin n := ⟨0,by omega⟩
  have hrootC : sphereContactArc P (d root) ⊆ closure (contactFace P x) := he0.trans frontier_subset_closure
  rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => hjk (Fin.ext h)) with hjklt | hkjlt
  · have hJpos : 0 < cyclicIndexDistance root j := by rw [cyclicIndexDistance_zero_left]; exact hjpos
    have hOrder : cyclicIndexDistance root k = 0 ∨ cyclicIndexDistance root j < cyclicIndexDistance root k :=
      Or.inr (by rw [cyclicIndexDistance_zero_left,cyclicIndexDistance_zero_left]; exact hjklt)
    obtain ⟨iRoot,_,_,hRootRange⟩ := exists_contact_child_root_dart P d root j k hJpos hOrder hmdist hsum
      g2 hg2old' Phi2 hg2mark
    have hRootD2 : sphereContactArc P (d root) ⊆ frontier D2 := by rw [hD2front]; exact hRootRange
    have hNotLeft := contact_cut_root_excludes_first_child P d Φ hmark root j k a ha0 ha1
      (fun t ht0 ht1 => (hproper t ht0 ht1).1) (contactFace P x) D1 D2 hrootC hRootD2 hDinter
    rcases hprogress with hLeft | hRight
    · exact False.elim (hNotLeft hLeft.2.1)
    · have hexclude := cut_gap_old_interval_avoids_face_closure P d Φ hΦ hmark j k hmdist
        g1 hg1old' Phi1 hg1mark (contactFace P x) D1 hD1front a ha0 ha1
        (fun t ht0 ht1 => (hproper t ht0 ht1).1) hRight.2.2.2.2.1
      intro i hlo hhi
      rw [min_eq_left hjklt.le] at hlo
      rw [max_eq_right hjklt.le] at hhi
      apply hexclude i
      · rw [cyclicIndexDistance_of_le j i (show j ≤ i from hlo.le)]
        omega
      · rw [hmdist,cyclicIndexDistance_of_le j i (show j ≤ i from hlo.le),
          cyclicIndexDistance_of_le j k hjklt.le]
        omega
  · have hReverse : m2 = cyclicIndexDistance k j := by
      have hsumDist := cyclicIndexDistance_add_reverse j k hjk
      omega
    have hKpos : 0 < cyclicIndexDistance root k := by rw [cyclicIndexDistance_zero_left]; exact hkpos
    have hOrder : cyclicIndexDistance root j = 0 ∨ cyclicIndexDistance root k < cyclicIndexDistance root j :=
      Or.inr (by rw [cyclicIndexDistance_zero_left,cyclicIndexDistance_zero_left]; exact hkjlt)
    obtain ⟨iRoot,_,_,hRootRange⟩ := exists_contact_child_root_dart P d root k j hKpos hOrder hReverse
      ((Nat.add_comm _ _).trans hsum) g1 hg1old' Phi1 hg1mark
    have hRootD1 : sphereContactArc P (d root) ⊆ frontier D1 := by rw [hD1front]; exact hRootRange
    have hInterSwap : closure D2 ∩ closure D1 = Set.range a := (Set.inter_comm _ _).trans hDinter
    have hNotRight := contact_cut_root_excludes_first_child P d Φ hmark root j k a ha0 ha1
      (fun t ht0 ht1 => (hproper t ht0 ht1).1) (contactFace P x) D2 D1 hrootC hRootD1 hInterSwap
    rcases hprogress with hLeft | hRight
    · let aRev (t : unitInterval) := a (unitInterval.symm t)
      have hRevRange : Set.range aRev = Set.range a := by
        ext z
        constructor
        · rintro ⟨t,rfl⟩
          exact ⟨unitInterval.symm t,rfl⟩
        · rintro ⟨t,rfl⟩
          exact ⟨unitInterval.symm t,congrArg a (unitInterval.symm_symm t)⟩
      have hRev0 : aRev 0 = Φ (cyclicIntervalPoint k 0) := (congrArg a unitInterval.symm_zero).trans ha1
      have hRev1 : aRev 1 = Φ (cyclicIntervalPoint j 0) := (congrArg a unitInterval.symm_one).trans ha0
      have hRevProper (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : aRev t ∉ Set.range Φ :=
        (hproper (unitInterval.symm t) (fun h => ht1 (unitInterval.symm_eq_zero.mp h))
          (fun h => ht0 (unitInterval.symm_eq_one.mp h))).1
      have hRevInter : closure D2 ∩ closure (contactFace P x) = Set.range aRev :=
        hLeft.2.2.2.2.1.trans hRevRange.symm
      have hexclude := cut_gap_old_interval_avoids_face_closure P d Φ hΦ hmark k j hReverse
        g2 hg2old' Phi2 hg2mark (contactFace P x) D2 hD2front aRev hRev0 hRev1 hRevProper hRevInter
      intro i hlo hhi
      rw [min_eq_right hkjlt.le] at hlo
      rw [max_eq_left hkjlt.le] at hhi
      apply hexclude i
      · rw [cyclicIndexDistance_of_le k i (show k ≤ i from hlo.le)]
        omega
      · rw [hReverse,cyclicIndexDistance_of_le k i (show k ≤ i from hlo.le),
          cyclicIndexDistance_of_le k j hkjlt.le]
        omega
    · exact False.elim (hNotRight hRight.2.1)

end LinePackings
