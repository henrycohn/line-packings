module

public import LinePackings.Geometry.Topology.SplitArcCircles
public import LinePackings.Geometry.PrefixArcEdges
public import LinePackings.Geometry.Topology.PolygonArcLengths
public import LinePackings.Geometry.Topology.ArcBoundaryWitnesses
public import LinePackings.Geometry.Topology.CyclicCutIndices
import Mathlib.Tactic.NormNum

/-! # Both fully marked polygon boundaries from the same embedded arc

All original boundary values and every original arc piece are retained.
The two closing clocks have opposite directions on the entire supplied arc.
Both child sizes are proved at least three, including adjacent cut marks.
No child curve, filled disk, or size certificate is an input.
-/

public section

namespace LinePackings

theorem exists_marked_arc_split {n l : ℕ} (hn : 3 ≤ n) (hl : 0 < l)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (j k : Fin n) (A : unitInterval → ℂ) (hA : Topology.IsClosedEmbedding A)
    (hA0 : A 0 = c (cyclicIntervalPoint j 0)) (hA1 : A 1 = c (cyclicIntervalPoint k 0))
    (hAseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1)))
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) :
    ∃ m q : ℕ, m = cyclicIndexDistance j k ∧ m+q = n ∧ 0 < m ∧ 0 < q ∧
      3 ≤ m+l ∧ 3 ≤ q+l ∧
    ∃ F : AddCircle ((m+l : ℕ) : ℝ) → ℂ, ∃ G : AddCircle ((q+l : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = A (unitInterval.symm t)) ∧
      (∀ t : unitInterval,
        G (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = A t) ∧
      (∀ i : Fin l, ∀ t, F (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        A (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
      (∀ i : Fin l, ∀ t, G (cyclicIntervalPoint (⟨q+i.val,by omega⟩ : Fin (q+l)) t) =
        A (arcIntervalPoint hl i t)) ∧
      (∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
        segment ℝ (F (cyclicIntervalPoint i 0)) (F (cyclicIntervalPoint (finRotate (m+l) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => G (cyclicIntervalPoint i t)) =
        segment ℝ (G (cyclicIntervalPoint i 0)) (G (cyclicIntervalPoint (finRotate (q+l) i) 0))) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∪ Set.range A ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc (m : ℝ) (n : ℝ) ∪ Set.range A ∧
      Set.range F ∩ Set.range G = Set.range A ∧
      Set.range F ∪ Set.range G = Set.range c ∪ Set.range A ∧
      Set.range A ∩ Set.range c = {c (cyclicIntervalPoint j 0),c (cyclicIntervalPoint k 0)} ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) =
          G (((q : ℝ)+(l : ℝ)*(unitInterval.symm t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ))) ∧
      ∃ x ∈ Set.range F ∩ Set.range c, x ∉ Set.range A := by
  let : NeZero n := ⟨by omega⟩
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hjk : j ≠ k := by
    intro h
    exact h01 (hA.injective (hA0.trans ((congrArg (fun i => c (cyclicIntervalPoint i 0)) h).trans hA1.symm)))
  let m := cyclicIndexDistance j k
  let q := n-m
  have hmn : m < n := cyclicIndexDistance_lt j k
  have hm : 0 < m := by
    by_contra hbad
    have hz : (finCycle j).symm k = (0 : Fin n) := Fin.ext (by change m = 0; omega)
    have h := (finCycle j).apply_symm_apply k
    rw [hz,finCycle_apply,zero_add] at h
    exact hjk h
  have hq : 0 < q := by dsimp [q]; omega
  have hqn : q < n := by dsimp [q]; omega
  have hsum : m+q = n := by dsimp [q]; omega
  have hK : (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) = cyclicIntervalPoint k 0 :=
    (cyclicIntervalPoint_cyclicIndexDistance j k).symm
  have hA1' : A 1 = c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) :=
    hA1.trans (congrArg c hK).symm
  obtain ⟨F,G,hF,hG,hFleft,hFclose,hGleft,hGclose,hFrange,hGrange,hinter,hunion,hAinter,hreverse⟩ :=
    exists_nat_split_arc_circles hm hq hl hsum c hc (cyclicIntervalPoint j 0) A hA hA0 hA1' havoid
  have hsR : (m : ℝ)+(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hdiff : (n : ℝ)-(m : ℝ) = (q : ℝ) := by linarith only [hsR]
  have hJ : (((q : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) = cyclicIntervalPoint j 0 := by
    have h := addCircle_complement_add (p := (n : ℝ)) (m := (m : ℝ)) (cyclicIntervalPoint j 0)
    rw [hdiff,hK] at h
    exact h
  have hGleft' (x : ℝ) (hx : x ∈ Set.Icc 0 (q : ℝ)) :
      G (x : AddCircle ((q+l : ℕ) : ℝ)) = c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) := by
    apply (hGleft x hx).trans
    apply congrArg c
    rw [AddCircle.coe_add]
    calc
      ((m : ℝ) : AddCircle (n : ℝ))+(x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 =
          (x : AddCircle (n : ℝ))+(((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by ac_rfl
      _ = _ := congrArg (fun z : AddCircle (n : ℝ) => (x : AddCircle (n : ℝ))+z) hK
  let B (t : unitInterval) := A (unitInterval.symm t)
  have hBseg := range_reversed_arc_piece hl A hAseg
  have hBavoid (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : B t ∉ Set.range c :=
    havoid (unitInterval.symm t) (fun h => ht1 (unitInterval.symm_eq_zero.mp h))
      (fun h => ht0 (unitInterval.symm_eq_one.mp h))
  have hB0 : B 0 = c (cyclicIntervalPoint k 0) := by
    change A (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,hA1]
  have hB1 : B 1 = c (((q : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) := by
    change A (unitInterval.symm 1) = _
    rw [unitInterval.symm_one,hA0,hJ]
  have hml := three_le_prefix_arc_length hm hl c j hseg A hA0 hA1' hAseg havoid
  have hql := three_le_prefix_arc_length hq hl c k hseg B hB0 hB1 hBseg hBavoid
  have hFseg := prefix_arc_circle_straight_edges hl hmn c j hseg B hBseg F hFleft hFclose
  have hGseg := prefix_arc_circle_straight_edges hl hqn c k hseg A hAseg G hGleft' hGclose
  have hFpiece (i : Fin l) (t : unitInterval) :
      F (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        A (arcIntervalPoint hl i.rev (unitInterval.symm t)) :=
    (prefix_arc_circle_closing_edge hl B F hFclose i t).trans (congrArg A (arcIntervalPoint_symm hl i t))
  have hGpiece := prefix_arc_circle_closing_edge hl A G hGclose
  have hwitness := exists_prefix_boundary_point_off_arc hm hmn c hc j A hAinter F hFleft
  rw [hK] at hAinter
  exact ⟨m,q,rfl,hsum,hm,hq,hml,hql,F,G,hF,hG,hFleft,hGleft',hFclose,hGclose,
    hFpiece,hGpiece,hFseg,hGseg,hFrange,hGrange,hinter,hunion,hAinter,hreverse,hwitness⟩

end LinePackings
