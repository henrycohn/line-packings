module

public import LinePackings.Census.GluedFaceWords
import Mathlib.Data.List.Nodup

/-! # Unique directed keys in the literal glued face words

The original cut alias law reduces any overlap with the reversed antipodal
copy to an initial edge. Its retained direction excludes that overlap.
-/

public section

namespace LinePackings.Census

theorem gluedFaceWords_directed_edges_nodup (cycle : ℕ) (hn : 3 ≤ 2*cycle)
    (faces : List (List ℕ)) (hNodup : (faces.flatMap directedBoundaryEdges).Nodup)
    (hNoLoop : ∀ a b, (a,b) ∈ faces.flatMap directedBoundaryEdges → quotient cycle a ≠ quotient cycle b)
    (hAlias : ∀ a b c d, (a,b) ∈ faces.flatMap directedBoundaryEdges →
      (c,d) ∈ faces.flatMap directedBoundaryEdges →
      orderedPair (quotient cycle a) (quotient cycle b) = orderedPair (quotient cycle c) (quotient cycle d) →
        orderedPair a b = orderedPair c d ∨
          (orderedPair a b ∈ (initial cycle).diskEdges ∧ orderedPair c d ∈ (initial cycle).diskEdges))
    (hInitial : ∀ a b, (a,b) ∈ faces.flatMap directedBoundaryEdges →
      orderedPair a b ∈ (initial cycle).diskEdges → (a,b) ∈ directedBoundaryEdges (List.range (2*cycle))) :
    ((gluedFaceWords cycle faces).flatMap directedBoundaryEdges).Nodup := by
  let decode := fun j : ℕ => (quotient cycle j,sheet cycle j)
  let edgeCode := fun p : ℕ × ℕ => (decode p.1,decode p.2)
  let antiReverse := fun p : (ℕ × Bool) × (ℕ × Bool) => ((p.2.1,!p.2.2),(p.1.1,!p.1.2))
  let E := (faces.flatMap directedBoundaryEdges).map edgeCode
  have hCodeInj : Function.Injective edgeCode := by
    intro p q h
    exact Prod.ext (quotient_sheet_injective cycle (congrArg Prod.fst h))
      (quotient_sheet_injective cycle (congrArg Prod.snd h))
  have hAntiInvolutive : Function.Involutive antiReverse := by
    rintro ⟨⟨a,s⟩,⟨b,t⟩⟩
    cases s <;> cases t <;> rfl
  have hENodup : E.Nodup := hNodup.map hCodeInj
  have hAntiNodup : (E.map antiReverse).Nodup := hENodup.map hAntiInvolutive.injective
  have hDisjoint : List.Disjoint E (E.map antiReverse) := by
    apply List.disjoint_left.mpr
    intro e he hAnti
    obtain ⟨p,hp,hpe⟩ := List.mem_map.mp he
    obtain ⟨q,hq,hqe⟩ := List.mem_map.mp hAnti
    obtain ⟨r,hr,hrq⟩ := List.mem_map.mp hq
    have hEq : edgeCode p = antiReverse (edgeCode r) := hpe.trans (hqe.symm.trans (congrArg antiReverse hrq.symm))
    rcases p with ⟨a,b⟩
    rcases r with ⟨c,d⟩
    have hFirst : decode a = (quotient cycle d,!(sheet cycle d)) := (Prod.mk.inj hEq).1
    have hSecond : decode b = (quotient cycle c,!(sheet cycle c)) := (Prod.mk.inj hEq).2
    have hqa : quotient cycle a = quotient cycle d := congrArg Prod.fst hFirst
    have hqb : quotient cycle b = quotient cycle c := congrArg Prod.fst hSecond
    have hProjective : orderedPair (quotient cycle a) (quotient cycle b) =
        orderedPair (quotient cycle c) (quotient cycle d) :=
      (orderedPair_eq_iff _ _ _ _).mpr (Or.inr ⟨hqa,hqb⟩)
    rcases hAlias a b c d hp hr hProjective with hSame | hBoundary
    · rcases (orderedPair_eq_iff a b c d).mp hSame with ⟨_hac,hbd⟩ | ⟨had,_hbc⟩
      · exact hNoLoop a b hp (hqa.trans (congrArg (quotient cycle) hbd.symm))
      · have hBit : sheet cycle a = !(sheet cycle d) := congrArg Prod.snd hFirst
        rw [← had] at hBit
        exact (Bool.not_eq_self _).mp hBit.symm
    · have hRawA := hInitial a b hp hBoundary.1
      have hRawB := hInitial c d hr hBoundary.2
      have hCodeA : edgeCode (a,b) ∈ directedBoundaryEdges ((List.range (2*cycle)).map decode) := by
        rw [directedBoundaryEdges_map]
        exact List.mem_map.mpr ⟨(a,b),hRawA,rfl⟩
      have hCodeB : edgeCode (c,d) ∈ directedBoundaryEdges ((List.range (2*cycle)).map decode) := by
        rw [directedBoundaryEdges_map]
        exact List.mem_map.mpr ⟨(c,d),hRawB,rfl⟩
      have hCodeAnti : edgeCode (a,b) ∈
          (directedBoundaryEdges ((List.range (2*cycle)).map decode)).map antiReverse :=
        List.mem_map.mpr ⟨edgeCode (c,d),hCodeB,hEq.symm⟩
      exact List.disjoint_left.mp (decoded_initial_edges_antireverse_disjoint cycle hn) hCodeA hCodeAnti
  have hAll : (E++E.map antiReverse).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hENodup,hAntiNodup,?_⟩
    intro a ha b hb hab
    exact List.disjoint_left.mp hDisjoint ha (hab.symm ▸ hb)
  have hPerm := gluedFaceWords_directed_edges_perm cycle faces
  have hNormal : (faces.map (fun word => word.map decode)).flatMap directedBoundaryEdges = E :=
    flatMap_directedBoundaryEdges_map faces decode
  change ((gluedFaceWords cycle faces).flatMap directedBoundaryEdges).Perm
    ((faces.map (fun word => word.map decode)).flatMap directedBoundaryEdges++
      ((faces.map (fun word => word.map decode)).flatMap directedBoundaryEdges).map antiReverse) at hPerm
  rw [hNormal] at hPerm
  exact hPerm.nodup_iff.mpr hAll

end LinePackings.Census
