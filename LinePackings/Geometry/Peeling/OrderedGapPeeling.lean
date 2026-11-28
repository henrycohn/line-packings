module

public import LinePackings.Geometry.SuppliedContactReturnCuts
public import LinePackings.Geometry.RootedBoundarySplices
public import LinePackings.Geometry.Contact.RootedContactGeometry
public import LinePackings.Geometry.RootedReturnCoordinates
public import LinePackings.Geometry.Contact.ContactGapBoundaryWords
public import LinePackings.Census.GapBoundaryEntries
public import LinePackings.Geometry.OrderedVisitPairs
public import LinePackings.Geometry.Topology.OpenPartitionComponents
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Chain
public import LinePackings.Geometry.SuppliedMarkedRegionCharts

/-! # The actual ordered gap family on the original face clock

The private proof records contain actual marked disks and a literal rooted
face-prefix/parent-suffix characterization. Initial and successor fields
are constructed. No state, gap-validity or coverage predicate is a public
source input. The one-old-edge case creates no gap.
-/

public section

namespace LinePackings

open scoped OnePoint

private structure PeelingDisk {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) where
  n : ℕ
  hn : 3 ≤ n
  d : Fin n → ContactDart P
  hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst
  hinj : Function.Injective (fun i => (d i).fst)
  Φ : AddCircle (n : ℝ) → UnitSphere (Space 3)
  hΦ : Topology.IsClosedEmbedding Φ
  hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t
  c : AddCircle (n : ℝ) → ℂ
  hc : Topology.IsClosedEmbedding c
  hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
    segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0))
  hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ)
  U : Set ℂ
  hoU : IsOpen U
  hUconn : IsConnected U
  hUcompact : IsCompact (closure U)
  hUfront : frontier U = Set.range c
  hUint : interior (closure U) = U
  hUchar : ∀ y, y ∉ Set.range c →
    (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ y) ↔ y ∈ U)
  hUoff : U ⊆ (Set.range c)ᶜ
  hUbounded : Bornology.IsBounded U
  hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U
  S : Set (UnitSphere (Space 3))
  hSdef : S = T ⁻¹' ((↑) '' U)
  hoS : IsOpen S
  hS : IsConnected S
  hfS : frontier S = Set.range Φ
  B : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U
  hBopen : B '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U}
  hBsphere : B '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c}
  hBclock : ∀ y, (B (standardDiskBoundaryPoint (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = c y
  H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S
  hHvalue : ∀ z, (H z).val = T.symm ((B z).val : OnePoint ℂ)
  hHopen : H '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S}
  hHsphere : H '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ}
  hHclock : ∀ y, (H (standardDiskBoundaryPoint (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = Φ y
  hpole : T.symm ∞ ∉ closure S


private structure RootedRemainder {N n L : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (d : Fin n → ContactDart P) (f : Fin L → ContactDart P) (R J : ℕ) where
  disk : PeelingDisk P T
  root : Fin disk.n
  hR : R ≤ L
  hJ : J ≤ n
  hsize : disk.n = R+(n-J)
  hprefix : ∀ k, ∀ hk : k < R, disk.d (((finRotate disk.n)^k) root) = f ⟨k,hk.trans_le hR⟩
  hsuffix : ∀ k, ∀ hk : k < n-J,
    disk.d (((finRotate disk.n)^(R+k)) root) = d ⟨J+k,by omega⟩

private structure OrderedGap {N n L : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (d : Fin n → ContactDart P) (f : Fin L → ContactDart P)
    (F : AddCircle (L : ℝ) → UnitSphere (Space 3)) (x : ContactFaceBase P)
    (vRoot : LiftedVertex N) where
  disk : PeelingDisk P T
  left : ℕ × ℕ
  right : ℕ × ℕ
  r : Fin L
  l : ℕ
  hl : 0 < l
  hlL : l < L
  hr : r.val = left.1
  hlen : l = right.1-left.1
  arc : unitInterval → UnitSphere (Space 3)
  harc : Topology.IsClosedEmbedding arc
  hformula : ∀ t, arc t = cyclicPrefixArc F l r t
  hfront : Set.range arc ⊆ frontier (contactFace P x)
  hinter : closure disk.S ∩ closure (contactFace P x) = Set.range arc
  hdisjoint : Disjoint disk.S (closure (contactFace P x))
  hclosedDisjoint : Disjoint (closure disk.S) (contactFace P x)
  hword : List.ofFn (fun i => (disk.d i).fst) = Census.gapBoundaryWord
    (List.ofFn (fun i => (d i).fst)) (List.ofFn (fun i => (f i).fst) ++ [vRoot]) left right


private theorem rooted_remainder_proper_step {N n L R J S K : ℕ}
    (P : LinePacking 3 N) (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hn : 3 ≤ n) (hLength : 3 ≤ L)
    (d : Fin n → ContactDart P) (Φold : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hOldMark : ∀ i t, Φold (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (x : ContactFaceBase P) (hFrange : Set.range Fface = frontier (contactFace P x))
    (hfirst : f ⟨0,by omega⟩ = d ⟨0,by omega⟩)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (Achart : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (Achart z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((Achart z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (D : RootedRemainder P T d f R J) (hx : x.val ∈ D.disk.S)
    (hR0 : 0 < R) (hR : R < L) (_hJ0 : 0 < J) (hJn : J < n)
    (hRS : R < S) (hSL : S ≤ L) (hJK : J < K) (hKn : K ≤ n)
    (hpointR : Fface ((R : ℝ) : AddCircle (L : ℝ)) = Φold ((J : ℝ) : AddCircle (n : ℝ)))
    (hpointS : Fface ((S : ℝ) : AddCircle (L : ℝ)) = Φold ((K : ℝ) : AddCircle (n : ℝ)))
    (hnohitOld : ∀ k, 0 < k → k < S-R →
      Fface (cyclicIntervalPoint (((finRotate L)^k) ⟨R,hR⟩) 0) ∉ Set.range Φold)
    (hnew : ¬ sphereContactArc P (f ⟨R,hR⟩) ⊆ Set.range Φold) :
    ∃ D' : RootedRemainder P T d f S K,
    ∃ G : OrderedGap P T d f Fface x (d ⟨0,by omega⟩).fst,
      x.val ∈ D'.disk.S ∧ G.left = (R,J) ∧ G.right = (S,K) ∧
      (D'.disk.S ⊆ D.disk.S ∧ G.disk.S ⊆ D.disk.S ∧ Disjoint G.disk.S D'.disk.S ∧
        closure G.disk.S ∩ closure D'.disk.S = Set.range G.arc ∧
        closure G.disk.S ∪ closure D'.disk.S = closure D.disk.S ∧
        G.disk.S ∪ D'.disk.S = D.disk.S \ Set.range G.arc) := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  have hnp : 0 < n := by omega
  have hLp : 0 < L := by omega
  let r : Fin L := ⟨R,hR⟩
  let l := S-R
  have hl : 0 < l := by dsimp only [l]; omega
  have hlL : l < L := by dsimp only [l]; omega
  have hsumFace : R+l = S := by dsimp only [l]; omega
  have hnonwrap : r.val+l ≤ L := by change R+l ≤ L; omega
  let jCur : Fin D.disk.n := ((finRotate D.disk.n)^R) D.root
  let kCur : Fin D.disk.n := ((finRotate D.disk.n)^(R+(K-J))) D.root
  have hTailR := rooted_contact_tail_mark P hnp hLp D.root d Φold hOldMark f hfirst D.disk.d D.disk.Φ D.disk.hmark
    hR0 D.hR D.hJ D.hsize D.hprefix D.hsuffix J le_rfl D.hJ
  have hTailS := rooted_contact_tail_mark P hnp hLp D.root d Φold hOldMark f hfirst D.disk.d D.disk.Φ D.disk.hmark
    hR0 D.hR D.hJ D.hsize D.hprefix D.hsuffix K hJK.le hKn
  have hStart : Fface (cyclicIntervalPoint r 0) = D.disk.Φ (cyclicIntervalPoint jCur 0) := by
    rw [cyclicIntervalPoint_zero]
    exact hpointR.trans (by simpa only [Nat.sub_self,Nat.add_zero] using hTailR.symm)
  have hEnd : Fface (cyclicIntervalPoint (((finRotate L)^l) r) 0) = D.disk.Φ (cyclicIntervalPoint kCur 0) := by
    rw [cyclicIntervalPoint_rotate_pow,cyclicIntervalPoint_zero]
    have hclock : ((((r.val : ℝ) : AddCircle (L : ℝ))+((l : ℝ) : AddCircle (L : ℝ)))) =
        (((R+l : ℕ) : ℝ) : AddCircle (L : ℝ)) := by rw [Nat.cast_add,AddCircle.coe_add]
    rw [hclock,hsumFace]
    exact hpointS.trans hTailS.symm
  have hNoHit (k : ℕ) (hk0 : 0 < k) (hkl : k < l) :
      Fface (cyclicIntervalPoint (((finRotate L)^k) r) 0) ∉ Set.range D.disk.Φ := by
    intro hcur
    have hval : (((finRotate L)^k) r).val = R+k := by
      rw [finRotate_pow_val,Nat.mod_eq_of_lt (by omega : r.val+k < L)]
    have hold := rooted_contact_vertex_old_of_outside_prefix P hLp D.root d Φold hOldMark f Fface hFface hFmark
      D.disk.d D.disk.Φ D.disk.hhead D.disk.hmark D.hR D.hJ D.hsize D.hprefix D.hsuffix
      (((finRotate L)^k) r) (by rw [hval]; omega) hcur
    exact hnohitOld k hk0 hkl hold
  have hNewCur := rooted_contact_new_edge P hnp hLength D.root d Φold hOldMark f Fface hFface hFmark
    D.disk.d D.disk.Φ D.disk.hmark hR D.hJ D.hsize D.hprefix D.hsuffix hnew
  have hEdges (k : ℕ) (hkl : k < l) : ¬ sphereContactArc P (f (((finRotate L)^k) r)) ⊆ Set.range D.disk.Φ := by
    by_cases hk0 : k = 0
    · subst k
      simpa only [pow_zero,Equiv.Perm.one_apply] using hNewCur
    · intro he
      apply hNoHit k (Nat.pos_of_ne_zero hk0) hkl
      rw [hFmark]
      exact he (contactArcParam_mem P _ 0)
  have hBefore := rooted_contact_prefix_membership P hLp D.root D.disk.d D.disk.Φ D.disk.hmark f D.hR D.hprefix
  have hFirstCur : f ⟨0,hLp⟩ = D.disk.d D.root := by
    have h := D.hprefix 0 hR0
    rw [pow_zero,Equiv.Perm.one_apply] at h
    exact h.symm
  have heRoot : sphereContactArc P (D.disk.d D.root) ⊆ frontier (contactFace P x) := by
    rw [← hFirstCur,← hFrange,range_contact_marked_curve P hLp f Fface hFmark]
    exact Set.subset_iUnion (fun i => sphereContactArc P (f i)) ⟨0,hLp⟩
  obtain ⟨⟨hfaceS,hclFaceS⟩,j,
    k,
    hjk,
    a,
    ⟨ha, hformula, ha0, ha1, hafront, hacl, hpiece, hproper⟩,
    cface,
    ⟨hcface, hcfaceMem, hTFface, hcfacePiece⟩,
    A,
    ⟨hA, hAformula, hA0, hA1, hArange, hApiece, hAseg, hTA, hoU, hUne, hUconn, hUcompact, hUfront, hUint, hUcomp, hUchar, hAinside, hAcl⟩,
    Bparent,
    ⟨hBopen, hBsphere, hBclock⟩,
    m1,
    m2,
    ⟨hmdist, hsum, hm1, hm2, hm1l, hm2l⟩,
    c1,
    c2,
    ⟨hc1, hc2, hc1old, hc2old, hc1arc, hc2arc, hc1piece, hc2piece, hc1seg, hc2seg, hc1range, hc2range, hcInter, hcUnion, hAinter, hreverse, hwitness⟩,
    U1,
    U2,
    ⟨ho1, ho2, hne1, hne2, hconn1, hconn2, hcompact1, hcompact2, hf1, hf2, hint1, hint2, hcomp1, hcomp2, hchar1, hchar2, hU1U, hU2U, hcl1U, hcl2U, hdisU, hclInterU, hclUnionU, hopenUnionU, hcutComp1, hcutComp2⟩,
    B1,
    ⟨hB1open, hB1sphere, hB1clock, hB1arc⟩,
    B2,
    ⟨hB2open, hB2sphere, hB2clock, hB2arc⟩,
    Phi1,
    Phi2,
    ⟨hPhi1, hPhi2, hPhi1value, hPhi2value, hTPhi1, hTPhi2, hPhi1old, hPhi2old, hPhi1arc, hPhi2arc, hPhi1piece, hPhi2piece, hPhiInter, hPhiUnion⟩,
    D1,
    D2,
    ⟨hD1def, hD2def, hD1open, hD2open, hD1conn, hD2conn, hD1compact, hD2compact, hD1front, hD2front, hD1int, hD2int, hD1S, hD2S, hclD1S, hclD2S, hDdis, hDinter, hDunion, hDopenUnion, hDcomp1, hDcomp2⟩,
    H1,
    ⟨hH1value, hH1open, hH1sphere, hH1clock, hH1arc, hpole1⟩,
    H2,
    ⟨hH2value, hH2open, hH2sphere, hH2clock, hH2arc, hpole2⟩,
    g1,
    g2,
    hg1old',
    hg1close,
    hg2old',
    hg2close,
    hg1mark,
    hg2mark,
    hg1head,
    hg2head,
    hg1inj,
    hg2inj,
    hg1range,
    hg2range,
    hg1vertices,
    hg2vertices,
    hfirstArc,
    hfirstOld,
    ⟨hprogress,⟨hrn,hJr,hprefix,hreturn,habsolute⟩,iRoot,hRootData,hRootParameter,hRootD2,hRight,hGapExclusion⟩⟩ := exists_supplied_contact_face_return_cut P hc0 hstar D.disk.hn D.disk.d D.disk.hhead
    D.disk.Φ D.disk.hmark D.disk.c D.disk.hc D.disk.hseg T D.disk.hTΦ D.disk.U D.disk.hUoff D.disk.hUbounded
    D.disk.hUcomponent D.disk.S D.disk.hSdef D.disk.hoS D.disk.hS D.disk.hfS D.root
    F₀ C hC ψ Achart g0 w0 hheight hbound hJ hTpatch x hx heRoot hLp hl hlL f Fface hFface hFmark hFrange
    hFirstCur r hnonwrap hBefore ⟨cyclicIntervalPoint jCur 0,hStart.symm⟩ ⟨cyclicIntervalPoint kCur 0,hEnd.symm⟩ hNoHit hEdges
  have haStart : a 0 = D.disk.Φ (cyclicIntervalPoint jCur 0) :=
    ((hformula 0).trans (cyclicPrefixArc_zero Fface l r)).trans hStart
  have haEnd : a 1 = D.disk.Φ (cyclicIntervalPoint kCur 0) := by
    have h := (hformula 1).trans (cyclicPrefixArc_one Fface l r)
    have hclock : (((l : ℝ) : AddCircle (L : ℝ))+cyclicIntervalPoint r 0) =
        cyclicIntervalPoint (((finRotate L)^l) r) 0 := by rw [cyclicIntervalPoint_rotate_pow]; exact add_comm _ _
    exact h.trans ((congrArg Fface hclock).trans hEnd)
  have hjEq : j = jCur := cyclicIntervalPoint_zero_injective (D.disk.hΦ.injective (ha0.symm.trans haStart))
  have hkEq : k = kCur := cyclicIntervalPoint_zero_injective (D.disk.hΦ.injective (ha1.symm.trans haEnd))
  have hDelta : 0 < K-J := by omega
  have hBoundCur : R+(K-J) ≤ D.disk.n := by rw [D.hsize]; omega
  have hCoords := rooted_return_cyclic_distances D.root hR0 hDelta hBoundCur
  have hM1 : m1 = K-J := by rw [hmdist,hjEq,hkEq]; exact hCoords.1
  have hM2 : m2 = R+(n-K) := by have := D.hsize; omega
  have hRootValue : iRoot.val = n-K := by
    rw [hRootData.1,hkEq,hCoords.2]
    have := D.hsize
    omega
  have hG1old (i : Fin (m1+l)) (hi : i.val < m1) : g1 i = D.disk.d (((finRotate D.disk.n)^i.val) jCur) :=
    (hg1old' i hi).trans (congrArg (fun j => D.disk.d (((finRotate D.disk.n)^i.val) j)) hjEq)
  have hG2old (i : Fin (m2+l)) (hi : i.val < m2) : g2 i = D.disk.d (((finRotate D.disk.n)^i.val) kCur) :=
    (hg2old' i hi).trans (congrArg (fun k => D.disk.d (((finRotate D.disk.n)^i.val) k)) hkEq)
  have hG2close (i : Fin l) : g2 ⟨m2+i.val,by omega⟩ = f ⟨R+i.val,by have := i.isLt; omega⟩ := by
    have h := hg2close i
    refine h.trans (congrArg f ?_)
    apply Fin.ext
    rw [finCycle_apply,Fin.val_add]
    change (i.val+R)%L = R+i.val
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+R < L)]
    exact Nat.add_comm _ _
  have hSplice := rooted_boundary_splice D.root d f D.disk.d hR0 (by omega : R+l ≤ L) hJK hKn D.hsize hM2
    D.hprefix D.hsuffix g2 hG2old hG2close iRoot hRootValue
  have hWordOld := hM1
  subst hM1
  have hoff1 : U1 ⊆ (Set.range c1)ᶜ := by
    intro y hy hf
    rw [← hf1,ho1.frontier_eq] at hf
    exact hf.2 hy
  have hoff2 : U2 ⊆ (Set.range c2)ᶜ := by
    intro y hy hf
    rw [← hf2,ho2.frontier_eq] at hf
    exact hf.2 hy
  let Q1 : PeelingDisk P T := {
    n := (K-J)+l, hn := hm1l, d := g1, hhead := hg1head, hinj := hg1inj,
    Φ := Phi1, hΦ := hPhi1, hmark := hg1mark,
    c := c1, hc := hc1, hseg := hc1seg, hTΦ := hTPhi1, U := U1,
    hoU := ho1, hUconn := hconn1, hUcompact := hcompact1, hUfront := hf1, hUint := hint1,
    hUchar := hchar1, hUoff := hoff1, hUbounded := hcompact1.isBounded.subset subset_closure,
    hUcomponent := hcomp1, S := D1, hSdef := hD1def, hoS := hD1open, hS := hD1conn,
    hfS := hD1front, B := B1, hBopen := hB1open, hBsphere := hB1sphere, hBclock := hB1clock,
    H := H1, hHvalue := hH1value, hHopen := hH1open, hHsphere := hH1sphere,
    hHclock := hH1clock, hpole := hpole1 }
  let Q2 : PeelingDisk P T := {
    n := m2+l, hn := hm2l, d := g2, hhead := hg2head, hinj := hg2inj,
    Φ := Phi2, hΦ := hPhi2, hmark := hg2mark,
    c := c2, hc := hc2, hseg := hc2seg, hTΦ := hTPhi2, U := U2,
    hoU := ho2, hUconn := hconn2, hUcompact := hcompact2, hUfront := hf2, hUint := hint2,
    hUchar := hchar2, hUoff := hoff2, hUbounded := hcompact2.isBounded.subset subset_closure,
    hUcomponent := hcomp2, S := D2, hSdef := hD2def, hoS := hD2open, hS := hD2conn,
    hfS := hD2front, B := B2, hBopen := hB2open, hBsphere := hB2sphere, hBclock := hB2clock,
    H := H2, hHvalue := hH2value, hHopen := hH2open, hHsphere := hH2sphere,
    hHclock := hH2clock, hpole := hpole2 }
  let Dnext : RootedRemainder P T d f S K := {
    disk := Q2, root := iRoot, hR := hSL, hJ := hKn,
    hsize := by change m2+l = S+(n-K); omega,
    hprefix := by
      intro q hq
      have h := hSplice.2.1 q (by omega : q < R+l)
      exact h,
    hsuffix := by
      intro q hq
      have h := hSplice.2.2 q hq
      have hsum : R+l+q = S+q := by omega
      rw [hsum] at h
      exact h }
  have hGapOld (i : Fin ((K-J)+l)) (hi : i.val < K-J) : g1 i = d ⟨J+i.val,by omega⟩ :=
    cut_gap_original_prefix D.root d D.disk.d hJK.le hKn D.hsuffix g1 hG1old i hi
  have hGapClose (i : Fin l) : g1 ⟨K-J+i.val,by omega⟩ = (f ⟨R+i.rev.val,by have := i.rev.isLt; omega⟩).symm := by
    refine (hg1close i).trans (congrArg (fun j => (f j).symm) ?_)
    apply Fin.ext
    rw [finCycle_apply,Fin.val_add]
    change (i.rev.val+R)%L = R+i.rev.val
    rw [Nat.mod_eq_of_lt (by have := i.rev.isLt; omega : i.rev.val+R < L)]
    exact Nat.add_comm _ _
  have hEndLabels : (f ⟨S%L,Nat.mod_lt S hLp⟩).fst = (d ⟨K%n,Nat.mod_lt K hnp⟩).fst := by
    apply Eq.symm
    apply contact_marked_vertex_eq P d f Φold Fface hOldMark hFmark
    rw [cyclicIntervalPoint_nat_mod hnp K,cyclicIntervalPoint_nat_mod hLp S]
    exact hpointS.symm
  have hGapWord := contact_gap_vertex_word (liftedContactGraph P.val) hnp hLp hRS hSL hJK hKn d f
    ((contact_marked_curve_incidence P hLp f Fface hFface hFmark).1) g1 hGapOld hGapClose hEndLabels
  let G : OrderedGap P T d f Fface x (d ⟨0,hnp⟩).fst := {
    disk := Q1, left := (R,J), right := (S,K), r := r, l := l, hl := hl, hlL := hlL,
    hr := rfl, hlen := rfl, arc := a, harc := ha, hformula := hformula, hfront := hafront,
    hinter := hRight.2.2.2.2.1, hdisjoint := hRight.2.2.2.1, hclosedDisjoint := hRight.2.2.1,
    hword := by simpa only [hfirst] using hGapWord }
  exact ⟨Dnext,G,hRight.1 (contactFace_self_mem P x),rfl,rfl,
    ⟨hD2S,hD1S,hDdis,hDinter,hDunion,hDopenUnion⟩⟩

private theorem peeling_disk_face_subset {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (D : PeelingDisk P T)
    (x : ContactFaceBase P) (hx : x.val ∈ D.S) :
    contactFace P x ⊆ D.S ∧ closure (contactFace P x) ⊆ closure D.S := by
  have htrace : frontier D.S ⊆ sphereContactTrace P := by
    rw [D.hfS]
    exact range_contact_marked_curve_subset_trace P
      (lt_of_lt_of_le (by decide : 0 < 3) D.hn) D.d D.Φ D.hmark
  exact contactFace_subset_open_boundary_region P D.S D.hoS D.hS.isPreconnected htrace x hx

private theorem rooted_remainder_finish {N n L : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (d : Fin n → ContactDart P)
    (f : Fin L → ContactDart P) (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hL : 0 < L) (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (x : ContactFaceBase P) (hFrange : Set.range F = frontier (contactFace P x))
    (D : RootedRemainder P T d f L n) (hx : x.val ∈ D.disk.S) : D.disk.S = contactFace P x := by
  have hm : D.disk.n = L := by simpa only [Nat.sub_self,Nat.add_zero] using D.hsize
  have hfamily : Set.range D.disk.d = Set.range f := by
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      let k := cyclicIndexDistance D.root i
      have hkm : k < D.disk.n := cyclicIndexDistance_lt D.root i
      have hkL : k < L := hm ▸ hkm
      have hclock : ((finRotate D.disk.n)^k) D.root = i := by
        rw [← finCycle_eq_finRotate_pow D.root ⟨k,hkm⟩]
        exact cyclicIndexDistance_spec D.root i
      have h := D.hprefix k hkL
      rw [hclock] at h
      exact ⟨⟨k,hkL⟩,h.symm⟩
    · rintro ⟨j,rfl⟩
      have h := D.hprefix j.val j.isLt
      exact ⟨((finRotate D.disk.n)^j.val) D.root,h⟩
  have hcurve : Set.range D.disk.Φ = Set.range F := by
    rw [range_contact_marked_curve P D.root.pos D.disk.d D.disk.Φ D.disk.hmark,
      range_contact_marked_curve P hL f F hFmark]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      have he : D.disk.d i ∈ Set.range f := hfamily ▸ Set.mem_range_self i
      obtain ⟨j,hj⟩ := he
      rw [← hj] at hi
      exact Set.mem_iUnion.mpr ⟨j,hi⟩
    · intro hz
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      have he : f j ∈ Set.range D.disk.d := hfamily.symm ▸ Set.mem_range_self j
      obtain ⟨i,hi⟩ := he
      rw [← hi] at hj
      exact Set.mem_iUnion.mpr ⟨i,hj⟩
  have hsub := peeling_disk_face_subset P T D.disk x hx
  have hf : frontier (contactFace P x) ⊆ frontier D.disk.S := by
    rw [D.disk.hfS,hcurve,hFrange]
  exact (open_subregion_eq_of_frontier_subset D.disk.S (contactFace P x) D.disk.hoS
    D.disk.hS.isPreconnected (isOpen_contactFace P x) (isConnected_contactFace P x).nonempty hsub.1 hf).symm

private theorem ordered_return_chain {N n L : ℕ}
    (P : LinePacking 3 N) (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hn : 3 ≤ n) (hLength : 3 ≤ L)
    (d : Fin n → ContactDart P) (Φold : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦold : Topology.IsClosedEmbedding Φold)
    (hOldMark : ∀ i t, Φold (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (x : ContactFaceBase P) (hFrange : Set.range Fface = frontier (contactFace P x))
    (hfirst : f ⟨0,by omega⟩ = d ⟨0,by omega⟩)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (Achart : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (Achart z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((Achart z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (left : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (hpoints : ∀ p ∈ left::rest, 0 < p.1 ∧ p.1 ≤ L ∧ 0 < p.2 ∧ p.2 ≤ n ∧
      Fface ((p.1 : ℝ) : AddCircle (L : ℝ)) = Φold ((p.2 : ℝ) : AddCircle (n : ℝ)))
    (hchain : (left::rest).IsChain (fun a b => a.1 < b.1 ∧ a.2 < b.2 ∧
      ∀ k : Fin L, a.1 < k.val → k.val < b.1 → Fface (cyclicIntervalPoint k 0) ∉ Set.range Φold))
    (hlast : (left::rest).getLast (List.cons_ne_nil _ _) = (L,n))
    (D : RootedRemainder P T d f left.1 left.2) (hx : x.val ∈ D.disk.S) :
    ∃ gaps : List (OrderedGap P T d f Fface x (d ⟨0,by omega⟩).fst),
      gaps.map (fun G => (G.left,G.right)) = Census.gapBoundaryEntries
        (List.ofFn (fun i => (d i).fst)) (List.ofFn (fun i => (f i).fst) ++ [(d ⟨0,by omega⟩).fst]) (left::rest) ∧
      (∀ G ∈ gaps, G.disk.S ⊆ D.disk.S ∧ closure G.disk.S ⊆ closure D.disk.S) ∧
      gaps.Pairwise (fun G H => Disjoint G.disk.S H.disk.S) ∧
      (∀ z, (∃ G ∈ gaps, z ∈ G.disk.S) ↔ z ∈ D.disk.S \ closure (contactFace P x)) ∧
      ∀ z, z ∈ closure D.disk.S ↔ z ∈ closure (contactFace P x) ∨ ∃ G ∈ gaps, z ∈ closure G.disk.S := by
  classical
  have hnp : 0 < n := by omega
  have hLp : 0 < L := by omega
  let B := List.ofFn (fun i => (d i).fst)
  let path := List.ofFn (fun i => (f i).fst) ++ [(d ⟨0,hnp⟩).fst]
  have hBlen : B.length = n := List.length_ofFn
  have hPlen : path.length = L+1 := by rw [List.length_append,List.length_ofFn,List.length_singleton]
  induction rest generalizing left with
  | nil =>
    have hleft : left = (L,n) := by simpa only [List.getLast_singleton] using hlast
    subst left
    have hfinish := rooted_remainder_finish P T d f Fface hLp hFmark x hFrange D hx
    refine ⟨[],rfl,?_,List.Pairwise.nil,?_,?_⟩
    · intro G hG
      exact False.elim (List.not_mem_nil hG)
    · intro z
      constructor
      · rintro ⟨G,hG,_⟩
        exact False.elim (List.not_mem_nil hG)
      · intro hz
        rw [hfinish] at hz
        exact False.elim (hz.2 (subset_closure hz.1))
    · intro z
      rw [hfinish]
      constructor
      · exact Or.inl
      · rintro (hz | ⟨G,hG,_⟩)
        · exact hz
        · exact False.elim (List.not_mem_nil hG)
  | cons right rest ih =>
    obtain ⟨hpair,hchainTail⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hRS,hJK,hnoBetween⟩ := hpair
    have hpLeft := hpoints left (List.mem_cons_self)
    have hpRight := hpoints right (List.mem_cons_of_mem _ (List.mem_cons_self))
    have hpointsTail := fun p hp => hpoints p (List.mem_cons_of_mem _ hp)
    have hlastTail : (right::rest).getLast (List.cons_ne_nil _ _) = (L,n) := by
      simpa only [List.getLast_cons_cons] using hlast
    have hR : left.1 < L := hRS.trans_le hpRight.2.1
    have hJn : left.2 < n := hJK.trans_le hpRight.2.2.2.1
    let r : Fin L := ⟨left.1,hR⟩
    let l := right.1-left.1
    have hl : 0 < l := by dsimp only [l]; omega
    have hFaceSum : left.1+l = right.1 := by dsimp only [l]; omega
    have hNoHitOld (k : ℕ) (hk0 : 0 < k) (hkl : k < l) :
        Fface (cyclicIntervalPoint (((finRotate L)^k) r) 0) ∉ Set.range Φold := by
      have hval : (((finRotate L)^k) r).val = left.1+k := by
        rw [finRotate_pow_val,Nat.mod_eq_of_lt (by change left.1+k < L; omega : r.val+k < L)]
      exact hnoBetween _ (by rw [hval]; omega) (by rw [hval]; omega)
    have hwordLength : (Census.gapBoundaryWord B path left right).length =
        (right.2-left.2)+(right.1-left.1) :=
      Census.gapBoundaryWord_length_of_bounds B path left right hJK (by rw [hBlen]; exact hpRight.2.2.2.1)
        hRS (by rw [hPlen]; omega)
    by_cases hOld : sphereContactArc P (f r) ⊆ Set.range Φold
    · have hStart : Fface (cyclicIntervalPoint r 0) = Φold (cyclicIntervalPoint (⟨left.2,hJn⟩ : Fin n) 0) := by
        simpa only [cyclicIntervalPoint_zero] using hpLeft.2.2.2.2
      have hEnd : Fface (cyclicIntervalPoint (((finRotate L)^l) r) 0) = Φold ((right.2 : ℝ) : AddCircle (n : ℝ)) := by
        rw [cyclicIntervalPoint_rotate_pow,cyclicIntervalPoint_zero]
        have hclock : (((r.val : ℝ) : AddCircle (L : ℝ))+((l : ℝ) : AddCircle (L : ℝ))) =
            (((left.1+l : ℕ) : ℝ) : AddCircle (L : ℝ)) := by rw [Nat.cast_add,AddCircle.coe_add]
        rw [hclock,hFaceSum]
        exact hpRight.2.2.2.2
      obtain ⟨hl1,hKnext,hedge⟩ := contact_old_return_forward P hn hLength d Φold hΦold hOldMark f Fface hFface hFmark
        hfirst r ⟨left.2,hJn⟩ hpLeft.2.2.1 right.2 hJK hpRight.2.2.2.1 hl hStart hEnd hNoHitOld hOld
      change right.2 = left.2+1 at hKnext
      have hSnext : right.1 = left.1+1 := by change l = 1 at hl1; omega
      have hAdvance := rooted_boundary_old_edge D.root d f D.disk.d hR hJn D.hsize D.hprefix D.hsuffix hedge
      let Dnext : RootedRemainder P T d f right.1 right.2 := {
        disk := D.disk, root := D.root, hR := hpRight.2.1, hJ := hpRight.2.2.2.1,
        hsize := by rw [hSnext,hKnext]; exact hAdvance.1,
        hprefix := by
          intro k hk
          exact hAdvance.2.1 k (by rw [← hSnext]; exact hk),
        hsuffix := by
          intro k hk
          have h := hAdvance.2.2 k (by rw [← hKnext]; exact hk)
          rw [← hSnext] at h
          exact h.trans (congrArg d (Fin.ext (by change left.2+1+k = right.2+k; omega))) }
      obtain ⟨gaps,hentries,hsub,hdis,hcover,hclosed⟩ := ih right hpointsTail hchainTail hlastTail Dnext hx
      have hlen2 : (Census.gapBoundaryWord B path left right).length = 2 := by rw [hwordLength]; omega
      refine ⟨gaps,?_,hsub,hdis,hcover,hclosed⟩
      change gaps.map (fun G => (G.left,G.right)) = Census.gapBoundaryEntries B path (left::right::rest)
      rw [Census.gapBoundaryEntries_cons_cons,ite_eq_right (by rw [hlen2]; omega)]
      exact hentries
    · obtain ⟨Dnext,G,hxNext,hGleft,hGright,hstep⟩ := rooted_remainder_proper_step P hc0 hstar hn hLength
        d Φold hOldMark f Fface hFface hFmark x hFrange hfirst T F₀ C hC ψ Achart g0 w0 hheight hbound hJ hTpatch
        D hx hpLeft.1 hR hpLeft.2.2.1 hJn hRS hpRight.2.1 hJK hpRight.2.2.2.1
        hpLeft.2.2.2.2 hpRight.2.2.2.2 hNoHitOld hOld
      obtain ⟨hNextSub,hGSub,hGNextDis,hCutInter,hCutClosed,hCutOpen⟩ := hstep
      obtain ⟨gaps,hentries,hsub,hdis,hcover,hclosed⟩ := ih right hpointsTail hchainTail hlastTail Dnext hxNext
      have hGood : 2 < (Census.gapBoundaryWord B path left right).length := by
        have h := congrArg List.length G.hword
        rw [List.length_ofFn,hGleft,hGright] at h
        change G.disk.n = (Census.gapBoundaryWord B path left right).length at h
        have hsize := G.disk.hn
        omega
      refine ⟨G::gaps,?_,?_,?_,?_,?_⟩
      · change (G::gaps).map (fun H => (H.left,H.right)) = Census.gapBoundaryEntries B path (left::right::rest)
        rw [List.map_cons,hGleft,hGright,Census.gapBoundaryEntries_cons_cons,ite_eq_left hGood,hentries]
      · intro H hH
        rcases List.mem_cons.mp hH with hHG | hHtail
        · subst H
          exact ⟨hGSub,closure_mono hGSub⟩
        · exact ⟨(hsub H hHtail).1.trans hNextSub,(hsub H hHtail).2.trans (closure_mono hNextSub)⟩
      · apply List.pairwise_cons.mpr
        exact ⟨fun H hH => hGNextDis.mono_right (hsub H hH).1,hdis⟩
      · intro z
        constructor
        · rintro ⟨H,hH,hz⟩
          rcases List.mem_cons.mp hH with hHG | hHtail
          · subst H
            exact ⟨hGSub hz,fun hzC => Set.disjoint_left.mp G.hdisjoint hz hzC⟩
          · have hzN := (hcover z).mp ⟨H,hHtail,hz⟩
            exact ⟨hNextSub hzN.1,hzN.2⟩
        · rintro ⟨hz,hzC⟩
          have hzA : z ∉ Set.range G.arc := fun h => hzC (frontier_subset_closure (G.hfront h))
          have heither : z ∈ G.disk.S ∪ Dnext.disk.S := hCutOpen.symm ▸ ⟨hz,hzA⟩
          rcases heither with hzG | hzN
          · exact ⟨G,List.mem_cons_self,hzG⟩
          · obtain ⟨H,hH,hzH⟩ := (hcover z).mpr ⟨hzN,hzC⟩
            exact ⟨H,List.mem_cons_of_mem _ hH,hzH⟩
      · intro z
        constructor
        · intro hz
          have heither : z ∈ closure G.disk.S ∪ closure Dnext.disk.S := hCutClosed.symm ▸ hz
          rcases heither with hzG | hzN
          · exact Or.inr ⟨G,List.mem_cons_self,hzG⟩
          · rcases (hclosed z).mp hzN with hzC | ⟨H,hH,hzH⟩
            · exact Or.inl hzC
            · exact Or.inr ⟨H,List.mem_cons_of_mem _ hH,hzH⟩
        · rintro (hzC | ⟨H,hH,hzH⟩)
          · exact (peeling_disk_face_subset P T D.disk x hx).2 hzC
          · rcases List.mem_cons.mp hH with hHG | hHtail
            · subst H
              exact closure_mono hGSub hzH
            · exact closure_mono hNextSub ((hsub H hHtail).2 hzH)

theorem exists_ordered_contact_face_gap_disks {N n : ℕ} (P : LinePacking 3 N)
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
    {L : ℕ} (hLength : 3 ≤ L)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hFrange : Set.range Fface = frontier (contactFace P x))
    (hfirst : f ⟨0,by omega⟩ = d ⟨0,by omega⟩)
    {q : ℕ} (hq : 2 ≤ q) (s : Fin q → Fin L) (v : Fin q → Fin n)
    (hs1 : (s ⟨1,by omega⟩).val = 1) (hv1 : (v ⟨1,by omega⟩).val = 1)
    (hcover : ∀ r : Fin L, Fface (cyclicIntervalPoint r 0) ∈ Set.range Φ → ∃ i, s i = r)
    (hsc : StrictMono (Fin.snoc (fun i => (s i).val) L))
    (hvc : StrictMono (Fin.snoc (fun i => (v i).val) n))
    (hdiagram : ∀ i : Fin (q+1),
      Fface ((((Fin.snoc (fun j : Fin q => (s j).val) L : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (L : ℝ)) =
      Φ ((((Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (n : ℝ))) :
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) L : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i.succ))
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
    ∃ r : Fin k → Fin L, ∃ l : Fin k → ℕ,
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
        0 < l i ∧ l i < L ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => (d j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ S ∧ closure (G i) ⊆ closure S) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ S \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn (S \ closure (contactFace P x)) z = G i) ∧
      ∀ z, z ∈ closure S ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i) := by
  classical
  let : Fact ((0 : ℝ) < (n : ℝ)) := ⟨Nat.cast_pos.mpr (by omega : 0 < n)⟩
  have hΦeq : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦeq]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  have hnp : 0 < n := by omega
  have hLp : 0 < L := by omega
  have hinc := contact_marked_curve_incidence P hnp d Φ hΦ hmark
  have hUne : U.Nonempty := by
    have hxU : x.val ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hx
    obtain ⟨y,hy,_⟩ := hxU
    exact ⟨y,hy⟩
  obtain ⟨⟨hoU,hUconn,hUcompact,hUfront,hUint,hUchar⟩,B,⟨hBopen,hBsphere,hBclock⟩,
    H,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  let Q : PeelingDisk P T := {
    n := n, hn := hn, d := d, hhead := hhead, hinj := hinc.2.1, Φ := Φ, hΦ := hΦ, hmark := hmark,
    c := c, hc := hc, hseg := hseg, hTΦ := hTΦ, U := U, hoU := hoU, hUconn := hUconn,
    hUcompact := hUcompact, hUfront := hUfront, hUint := hUint, hUchar := hUchar,
    hUoff := hUoff, hUbounded := hUbounded, hUcomponent := hUcomponent,
    S := S, hSdef := hSdef, hoS := hoS, hS := hS, hfS := hfS,
    B := B, hBopen := hBopen, hBsphere := hBsphere, hBclock := hBclock,
    H := H, hHvalue := hHvalue, hHopen := hHopen, hHsphere := hHsphere, hHclock := hHclock, hpole := hpole }
  let D : RootedRemainder P T d f 1 1 := {
    disk := Q, root := ⟨0,hnp⟩, hR := by omega, hJ := by omega,
    hsize := by change n = 1+(n-1); omega,
    hprefix := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simpa only [pow_zero,Equiv.Perm.one_apply] using hfirst.symm,
    hsuffix := by
      intro k hk
      apply congrArg d
      apply Fin.ext
      exact finRotate_pow_zero_val hnp (1+k) (by omega : 1+k < n) }
  let positions := List.ofFn (fun i : Fin q =>
    ((Fin.snoc (fun j : Fin q => (s j).val) L : Fin (q+1) → ℕ) i.succ,
     (Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i.succ))
  obtain ⟨hne,hheadPairs,hbounds,hchain,hlast⟩ := closed_visit_pair_chain hq s v hs1 hv1
    (fun t => Fface (cyclicIntervalPoint t 0) ∈ Set.range Φ) hcover hsc hvc
  have hpoints : ∀ p ∈ positions, 0 < p.1 ∧ p.1 ≤ L ∧ 0 < p.2 ∧ p.2 ≤ n ∧
      Fface ((p.1 : ℝ) : AddCircle (L : ℝ)) = Φ ((p.2 : ℝ) : AddCircle (n : ℝ)) := by
    intro p hp
    obtain ⟨hp0,hpL,hq0,hqn⟩ := hbounds p hp
    refine ⟨hp0,hpL,hq0,hqn,?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hdiagram i.succ
  obtain ⟨first,rest,hList⟩ := List.exists_cons_of_ne_nil hne
  have hFirst : first = (1,1) := by simpa only [hList,List.head_cons] using hheadPairs
  subst first
  have hpoints' : ∀ p ∈ (1,1)::rest, 0 < p.1 ∧ p.1 ≤ L ∧ 0 < p.2 ∧ p.2 ≤ n ∧
      Fface ((p.1 : ℝ) : AddCircle (L : ℝ)) = Φ ((p.2 : ℝ) : AddCircle (n : ℝ)) := hList ▸ hpoints
  have hchain' : ((1,1)::rest).IsChain (fun a b => a.1 < b.1 ∧ a.2 < b.2 ∧
      ∀ t : Fin L, a.1 < t.val → t.val < b.1 → Fface (cyclicIntervalPoint t 0) ∉ Set.range Φ) := hList ▸ hchain
  have hlast' : ((1,1)::rest).getLast (List.cons_ne_nil _ _) = (L,n) := by simpa only [hList] using hlast
  obtain ⟨gaps,hentries,hsub,hdis,hcoverGap,hclosed⟩ := ordered_return_chain P hc0 hstar hn hLength
    d Φ hΦ hmark f Fface hFface hFmark x hFrange hfirst T F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
    (1,1) rest hpoints' hchain' hlast' D hx
  rw [← hList] at hentries
  let old := List.ofFn (fun j => (d j).fst)
  let path := List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,hnp⟩).fst]
  have hwords : gaps.map (fun G => List.ofFn (fun j => (G.disk.d j).fst)) =
      Census.gapBoundaryWords old path positions := by
    rw [Census.gapBoundaryWords_eq_entries_map,← hentries,List.map_map]
    exact List.map_congr_left (fun G _ => G.hword)
  have hIndexDis : Pairwise (fun i j : Fin gaps.length => Disjoint (gaps.get i).disk.S (gaps.get j).disk.S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdis.rel_get_of_lt hlt
    · exact (hdis.rel_get_of_lt hgt).symm
  have hUnion : (⋃ i : Fin gaps.length, (gaps.get i).disk.S) = S \ closure (contactFace P x) := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact (hcoverGap z).mp ⟨gaps.get i,List.get_mem gaps i,hi⟩
    · intro hz
      obtain ⟨G,hG,hzG⟩ := (hcoverGap z).mpr hz
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hG
      exact ⟨i,hzG⟩
  refine ⟨gaps.length,(fun i => ((gaps.get i).left,(gaps.get i).right)),
    (fun i => (gaps.get i).disk.n),(fun i => (gaps.get i).disk.hn),
    (fun i => (gaps.get i).disk.d),(fun i => (gaps.get i).disk.Φ),(fun i => (gaps.get i).disk.c),
    (fun i => (gaps.get i).disk.U),(fun i => (gaps.get i).disk.S),
    (fun i => (gaps.get i).disk.B),(fun i => (gaps.get i).disk.H),
    (fun i => (gaps.get i).r),(fun i => (gaps.get i).l),(fun i => (gaps.get i).arc),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    let Q := (gaps.get i).disk
    exact ⟨Q.hhead,Q.hinj,Q.hΦ,Q.hmark,Q.hc,Q.hseg,Q.hTΦ,Q.hoU,Q.hUconn,Q.hUcompact,Q.hUfront,Q.hUint,
      Q.hUchar,Q.hUoff,Q.hUbounded,Q.hUcomponent,Q.hSdef,Q.hoS,Q.hS,Q.hfS,Q.hBopen,Q.hBsphere,Q.hBclock,
      Q.hHvalue,Q.hHopen,Q.hHsphere,Q.hHclock,Q.hpole⟩
  · intro i
    let G := gaps.get i
    exact ⟨G.hl,G.hlL,G.hr,G.hlen,G.harc,G.hformula,G.hfront,G.hinter,G.hdisjoint,G.hclosedDisjoint,G.hword⟩
  · exact (List.ofFn_getElem_eq_map gaps (fun G => (G.left,G.right))).trans hentries
  · exact (List.ofFn_getElem_eq_map gaps (fun G => List.ofFn (fun j => (G.disk.d j).fst))).trans hwords
  · intro η
    have h := (congrArg (List.map (List.map η)) hwords).trans
      (Census.gapBoundaryWords_map_nat η old path positions)
    exact (List.ofFn_getElem_eq_map gaps (fun G => List.ofFn (fun j => η (G.disk.d j).fst))).trans
      (by simpa only [old,path,positions,List.map_map,List.map_ofFn,Function.comp_def] using h)
  · intro i
    exact hsub _ (List.get_mem gaps i)
  · exact hIndexDis
  · intro z
    exact (Set.mem_iUnion).symm.trans (Set.ext_iff.mp hUnion z)
  · intro i z hz
    rw [← hUnion]
    exact connectedComponentIn_iUnion_of_isOpen_pairwise_disjoint (fun j : Fin gaps.length => (gaps.get j).disk.S)
      (fun j => (gaps.get j).disk.hoS) hIndexDis (fun j => (gaps.get j).disk.hS.isPreconnected) i hz
  · intro z
    constructor
    · intro hz
      rcases (hclosed z).mp hz with hzC | ⟨G,hG,hzG⟩
      · exact Or.inl hzC
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hG
        exact Or.inr ⟨i,hzG⟩
    · rintro (hzC | ⟨i,hzG⟩)
      · exact (hclosed z).mpr (Or.inl hzC)
      · exact (hclosed z).mpr (Or.inr ⟨gaps.get i,List.get_mem gaps i,hzG⟩)

end LinePackings
