module

public import LinePackings.Geometry.Contact.ContactFaceVisitIntervals
public import LinePackings.Geometry.Contact.ContactOldBoundaryEdges
public import LinePackings.Geometry.FinitePredicateVisits
public import LinePackings.Geometry.OrderedVisitSequences

/-! # Every original old-boundary visit is strictly ordered

The actual complete face clock starts with the original first boundary
edge. ALL its old visits are constructed once, in chronological face-clock
order. Actual cut geometry excludes another old face vertex between any
consecutive positive pair. Reversal would therefore repeat a visit. Both
full visit sequences, including their original closing seam, are strict.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_contact_face_ordered_boundary_visits {N n : ℕ} (P : LinePacking 3 N)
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
    {L : ℕ} (hLength : 3 ≤ L)
    (f : Fin L → ContactDart P) (Fface : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hFface : Topology.IsClosedEmbedding Fface)
    (hFmark : ∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hFrange : Set.range Fface = frontier (contactFace P x))
    (hfirst : f ⟨0,by omega⟩ = d ⟨0,by omega⟩) :
    ∃ q, ∃ hq : 2 ≤ q, (q ≤ L ∧ q ≤ n) ∧
    ∃ s : Fin q → Fin L, ∃ v : Fin q → Fin n,
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = Φ (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin L, Fface (cyclicIntervalPoint r 0) ∈ Set.range Φ ↔ ∃ i, s i = r) ∧
      (∀ j : Fin n, Φ (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) L) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) n) ∧
      ∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) L : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (L : ℝ)) =
        Φ ((((Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (n : ℝ)) := by
  classical
  let : Fact ((0 : ℝ) < (n : ℝ)) := ⟨Nat.cast_pos.mpr (by omega : 0 < n)⟩
  have hΦvalue : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦvalue]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  have hLp : 0 < L := by omega
  have hnp : 0 < n := by omega
  obtain ⟨hfhead,hfinj,_,_⟩ := contact_marked_curve_incidence P hLp f Fface hFface hFmark
  have hFnext : finRotate L (⟨0,hLp⟩ : Fin L) = ⟨1,by omega⟩ := by
    apply Fin.ext
    have h := finRotate_pow_zero_val hLp 1 (by omega : 1 < L)
    simpa only [pow_one] using h
  have hDnext : finRotate n (⟨0,hnp⟩ : Fin n) = ⟨1,by omega⟩ := by
    apply Fin.ext
    have h := finRotate_pow_zero_val hnp 1 (by omega : 1 < n)
    simpa only [pow_one] using h
  have hfirstParam (t : unitInterval) :
      Fface (cyclicIntervalPoint (⟨0,hLp⟩ : Fin L) t) = Φ (cyclicIntervalPoint (⟨0,hnp⟩ : Fin n) t) := by
    rw [hFmark,hfirst,← hmark]
  have hpoint0 := hfirstParam 0
  have hpoint1 := hfirstParam 1
  rw [cyclicIntervalPoint_seam,cyclicIntervalPoint_seam,hFnext,hDnext] at hpoint1
  let H (r : Fin L) : Prop := Fface (cyclicIntervalPoint r 0) ∈ Set.range Φ
  have hH0 : H ⟨0,hLp⟩ := ⟨cyclicIntervalPoint (⟨0,hnp⟩ : Fin n) 0,hpoint0.symm⟩
  have hH1 : H ⟨1,by omega⟩ := ⟨cyclicIntervalPoint (⟨1,by omega⟩ : Fin n) 0,hpoint1.symm⟩
  obtain ⟨q,hq,hqL,s,hs,hs0,hs1,hvisits,hcover,hnoBetween⟩ :=
    exists_finite_predicate_visits (by omega : 2 ≤ L) H hH0 hH1
  have hlookup (i : Fin q) : ∃ j : Fin n,
      Φ (cyclicIntervalPoint j 0) = Fface (cyclicIntervalPoint (s i) 0) := by
    have hi := hvisits i
    change Fface (cyclicIntervalPoint (s i) 0) ∈ Set.range Φ at hi
    rw [hFmark,contactArcParam_zero] at hi
    obtain ⟨j,hj⟩ := (liftedSpherePoint_mem_marked_curve_iff P hnp d hhead Φ hmark (f (s i)).fst).mp hi
    refine ⟨j,?_⟩
    exact ((hmark j 0).trans (contactArcParam_zero P (d j))).trans
      ((congrArg (liftedSpherePoint P) hj).trans ((hFmark (s i) 0).trans (contactArcParam_zero P (f (s i)))).symm)
  let v (i : Fin q) : Fin n := Classical.choose (hlookup i)
  have hv (i : Fin q) : Φ (cyclicIntervalPoint (v i) 0) = Fface (cyclicIntervalPoint (s i) 0) :=
    Classical.choose_spec (hlookup i)
  have hvinj : Function.Injective v := by
    intro i j hij
    apply hs.injective
    apply cyclicIntervalPoint_zero_injective
    apply hFface.injective
    exact (hv i).symm.trans ((congrArg (fun a => Φ (cyclicIntervalPoint a 0)) hij).trans (hv j))
  have hv0 : v ⟨0,by omega⟩ = (⟨0,hnp⟩ : Fin n) := by
    apply cyclicIntervalPoint_zero_injective
    apply hΦ.injective
    exact (hv ⟨0,by omega⟩).trans ((congrArg (fun r => Fface (cyclicIntervalPoint r 0)) hs0).trans hpoint0)
  have hv1 : v ⟨1,by omega⟩ = (⟨1,by omega⟩ : Fin n) := by
    apply cyclicIntervalPoint_zero_injective
    apply hΦ.injective
    exact (hv ⟨1,by omega⟩).trans ((congrArg (fun r => Fface (cyclicIntervalPoint r 0)) hs1).trans hpoint1)
  have hgap (i : Fin q) (hi : i.val+1 < q)
      (hvi : (v i).val ≠ 0) (hvnext : (v ⟨i.val+1,hi⟩).val ≠ 0)
      (t : Fin q) (hlo : min (v i).val (v ⟨i.val+1,hi⟩).val < (v t).val)
      (hhi : (v t).val < max (v i).val (v ⟨i.val+1,hi⟩).val) : False := by
    let r := s i
    let finish := s ⟨i.val+1,hi⟩
    let l := finish.val-r.val
    have hrf : r.val < finish.val := hs (show i < (⟨i.val+1,hi⟩ : Fin q) from Nat.lt_succ_self _)
    have hl : 0 < l := by dsimp only [l]; omega
    have hlL : l < L := by dsimp only [l]; have := finish.isLt; omega
    have hsum : r.val+l = finish.val := by dsimp only [l]; omega
    have hEndClock : ((finRotate L)^l) r = finish := by
      apply Fin.ext
      rw [finRotate_pow_val,hsum,Nat.mod_eq_of_lt finish.isLt]
    have hStart : Fface (cyclicIntervalPoint r 0) = Φ (cyclicIntervalPoint (v i) 0) := (hv i).symm
    have hEnd : Fface (cyclicIntervalPoint (((finRotate L)^l) r) 0) = Φ (cyclicIntervalPoint (v ⟨i.val+1,hi⟩) 0) :=
      (congrArg (fun a => Fface (cyclicIntervalPoint a 0)) hEndClock).trans (hv ⟨i.val+1,hi⟩).symm
    have hNoHit (k : ℕ) (hk0 : 0 < k) (hkl : k < l) :
        Fface (cyclicIntervalPoint (((finRotate L)^k) r) 0) ∉ Set.range Φ := by
      have hval : (((finRotate L)^k) r).val = r.val+k := by
        rw [finRotate_pow_val,Nat.mod_eq_of_lt (by have := finish.isLt; omega : r.val+k < L)]
      exact hnoBetween i hi (((finRotate L)^k) r) (by rw [hval]; omega) (by rw [hval]; omega)
    by_cases hOld : sphereContactArc P (f r) ⊆ Set.range Φ
    · have hl1 : l = 1 := by
        by_contra hnot
        have hNextOld : Fface (cyclicIntervalPoint (((finRotate L)^1) r) 0) ∈ Set.range Φ := by
          rw [pow_one,← cyclicIntervalPoint_seam,hFmark]
          exact hOld (contactArcParam_mem P (f r) 1)
        exact hNoHit 1 (by decide) (by omega) hNextOld
      have hSource := contact_marked_vertex_eq P d f Φ Fface hmark hFmark (v i) r hStart.symm
      have hEnd1 : Fface (cyclicIntervalPoint (finRotate L r) 0) = Φ (cyclicIntervalPoint (v ⟨i.val+1,hi⟩) 0) := by
        simpa only [hl1,pow_one] using hEnd
      have hTarget := (contact_marked_vertex_eq P d f Φ Fface hmark hFmark
        (v ⟨i.val+1,hi⟩) (finRotate L r) hEnd1.symm).trans (hfhead r).symm
      exact contact_old_edge_no_between P hnp d Φ hΦ hmark (f r) hOld (v i) (v ⟨i.val+1,hi⟩)
        hSource hTarget (Nat.pos_of_ne_zero hvi) (Nat.pos_of_ne_zero hvnext) (v t) hlo hhi
    · have hEdges (k : ℕ) (hkl : k < l) : ¬ sphereContactArc P (f (((finRotate L)^k) r)) ⊆ Set.range Φ := by
        by_cases hk0 : k = 0
        · subst k
          simpa only [pow_zero,Equiv.Perm.one_apply] using hOld
        · intro hEdge
          apply hNoHit k (Nat.pos_of_ne_zero hk0) hkl
          rw [hFmark]
          exact hEdge (contactArcParam_mem P _ 0)
      have hExclude := contact_face_return_no_intermediate_old_mark P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
        U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch x hx he0
        hl hlL f Fface hFface hFmark hFrange r (v i) (v ⟨i.val+1,hi⟩)
        (Nat.pos_of_ne_zero hvi) (Nat.pos_of_ne_zero hvnext) hStart hEnd hNoHit hEdges
      apply hExclude (v t) hlo hhi
      have hpoint : Fface (cyclicIntervalPoint (s t) 0) = liftedSpherePoint P (d (v t)).fst :=
        (hv t).symm.trans ((hmark (v t) 0).trans (contactArcParam_zero P (d (v t))))
      have hboundary : Fface (cyclicIntervalPoint (s t) 0) ∈ frontier (contactFace P x) :=
        hFrange ▸ Set.mem_range_self _
      exact hpoint ▸ frontier_subset_closure hboundary
  have hvmonoVal : StrictMono (fun i => (v i).val) := strictMono_of_old_visit_intervals hq _
    (fun i j h => hvinj (Fin.ext h)) (congrArg Fin.val hv0) (congrArg Fin.val hv1) hgap
  have hvmono : StrictMono v := fun i j hij => hvmonoVal hij
  have hqn : q ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v hvinj
  have hparentCover (j : Fin n) : Φ (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j := by
    constructor
    · intro hj
      rw [hmark,contactArcParam_zero] at hj
      obtain ⟨r,hr⟩ := (liftedSpherePoint_mem_marked_curve_iff P hLp f hfhead Fface hFmark (d j).fst).mp hj
      have hpoint : Fface (cyclicIntervalPoint r 0) = Φ (cyclicIntervalPoint j 0) :=
        ((hFmark r 0).trans (contactArcParam_zero P (f r))).trans
          ((congrArg (liftedSpherePoint P) hr).trans ((hmark j 0).trans (contactArcParam_zero P (d j))).symm)
      obtain ⟨i,hi⟩ := (hcover r).mp ⟨cyclicIntervalPoint j 0,hpoint.symm⟩
      refine ⟨i,?_⟩
      apply cyclicIntervalPoint_zero_injective
      apply hΦ.injective
      exact (hv i).trans ((congrArg (fun r => Fface (cyclicIntervalPoint r 0)) hi).trans hpoint)
    · rintro ⟨i,rfl⟩
      exact ⟨cyclicIntervalPoint (s i) 0,(hv i).symm⟩
  have hcloseS : StrictMono (Fin.snoc (fun i => (s i).val) L) :=
    strictMono_fin_snoc _ L (fun i j hij => hs hij) (fun i => (s i).isLt)
  have hcloseV : StrictMono (Fin.snoc (fun i => (v i).val) n) :=
    strictMono_fin_snoc _ n hvmonoVal (fun i => (v i).isLt)
  refine ⟨q,hq,⟨hqL,hqn⟩,s,v,⟨hs,hvmono,hs0,hs1,hv0,hv1⟩,(fun i => (hv i).symm),hcover,hparentCover,hcloseS,hcloseV,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,AddCircle.coe_period]
    simpa only [cyclicIntervalPoint_zero,Fin.val_mk,Nat.cast_zero,AddCircle.coe_zero] using hpoint0
  · simpa only [Fin.snoc_castSucc,cyclicIntervalPoint_zero] using (hv j).symm

end LinePackings
