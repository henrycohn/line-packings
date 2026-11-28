module

public import LinePackings.Certificates.Geometry.RotationFaceOrbitsStars
public import LinePackings.Certificates.Geometry.RotationCatalogueFaces
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.GetD

/-! # The positive-sheet dart determines the oriented start of its star

In the face containing the positive lift of a dart, the outgoing neighbor
is the head of that dart. The incoming neighbor is the next entry of the
packed vertex rotation. Thus the face-orbit certificate already supplies the
side that fixes the orientation of the star.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census PackedDisk

private theorem step_of_closed {t n : ℕ} {D : Fin n → ℕ} (hf : Face t (List.ofFn D)) (i : Fin n) :
    FStep t (D i) (D (finRotate n i)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.neZero.out
  have ne : List.ofFn D ≠ [] := fun h => Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp h)
  have hc := (Cycle.chain_ne_nil _ ne).mp ((closed_iff_chain _ _).mp hf.2.1)
  by_cases he : i = Fin.last m
  · subst i
    rw [finRotate_last]
    have hh : D 0 ∈ (List.ofFn D).head? := by simp [List.ofFn_succ]
    simpa only [List.getLast_ofFn_succ] using hc.rel_head? hh
  · have hi := Fin.val_lt_last he
    exact (finRotate_of_lt hi).symm ▸ List.isChain_ofFn.mp hc.tail i.val (Nat.succ_lt_succ hi)

private theorem outgoing_fields : ∀ a b : Fin 24, liftBetween a b < 288 →
    2 * (liftBetween a b / 24) = a.val ∧ liftBetween a b % 24 = b.val := by decide +kernel

private theorem incoming_field : ∀ a b : Fin 24, b.val % 2 = 0 →
    rev (dartBetween a b) % 24 = a.val := by decide +kernel

/-- The face at a positive-sheet dart contains both neighbors in their
prescribed order around its tail. -/
theorem packed_corner_face {N t a : ℕ} {entry : CatalogueRotation N} (hN : 0 < N) (hwidth : N ≤ 12)
    (ho : FaceOrbits t entry.dartFaces) (had : Dart t a) :
    ∃ word ∈ entry.faces,
      (packedLabel hN (2*(a/24)), packedLabel hN (a%24)) ∈ directedBoundaryEdges word ∧
      packedLabel hN (nxt t a % 24) ∈ word := by
  have hab := (dart_iff.mp had).1
  have haL : LDart t a := ldart_iff.mpr ⟨by omega, by simpa only [Nat.mod_eq_of_lt hab] using had⟩
  obtain ⟨F,hF,hmem⟩ := ho.cover a haL
  obtain ⟨word,hw,rfl⟩ := List.mem_map.mp hF
  let v (i : Fin word.length) := (word.get i).val
  let σ := finRotate word.length
  let D (i : Fin word.length) := liftBetween (v i) (v (σ i))
  have hv (i : Fin word.length) : v i < 24 := by
    have h := (word.get i).isLt; change (word.get i).val < 24; omega
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
  change D i = a at hi
  have hface : Face t (List.ofFn D) := ho.faces _ (List.mem_map_of_mem hw)
  let before := σ.symm i
  let after := σ i
  have hs : FStep t (D before) a := by
    have h := step_of_closed hface before
    change FStep t (D before) (D (σ (σ.symm i))) at h
    rwa [Equiv.apply_symm_apply,hi] at h
  have prev : D before = liftBetween (v before) (v i) := by
    simp only [D,before,Equiv.apply_symm_apply]
  have hzero : D i < 288 := hi.trans_lt hab
  obtain ⟨hcent,hfirst⟩ := outgoing_fields ⟨v i,hv i⟩ ⟨v after,hv after⟩ hzero
  change 2 * (D i / 24) = v i at hcent
  change D i % 24 = v after at hfirst
  rw [hi] at hcent hfirst
  have hsuc := (fstep_iff.mp hs).2.2.2
  rw [ite_eq_left (Nat.div_eq_of_lt hab),Nat.mod_eq_of_lt hab,prev,
    (liftBetween_parts (hv before) (hv i)).2.1] at hsuc
  have hsecond : nxt t a % 24 = v before := by
    rw [hsuc]
    exact incoming_field ⟨v before,hv before⟩ ⟨v i,hv i⟩ (by change v i % 2 = 0; omega)

  have convert (x : ℕ) (j : Fin word.length) (hx : x = v j) : packedLabel hN x = word.get j := by
    apply Fin.ext
    change x % (2*N) = _
    rw [hx,Nat.mod_eq_of_lt (word.get j).isLt]
  refine ⟨word,hw,?_⟩
  rw [convert _ i hcent,convert _ after hfirst,convert _ before hsecond]
  exact ⟨(mem_directedBoundaryEdges_iff ..).mpr ⟨i,rfl,rfl⟩, List.get_mem ..⟩

theorem packedStarStarts_of_faceOrbits {N t : ℕ} {entry : CatalogueRotation N}
    (hN : 0 < N) (hwidth : N ≤ 12) (rows : packedSectorsCheck hN t entry = true)
    (ho : FaceOrbits t entry.dartFaces) : packedStarStarts hN t entry = true := by
  apply List.all_eq_true.mpr
  intro a ha
  by_cases had : Dart t a
  · obtain ⟨word,hw,edge,next⟩ := packed_corner_face hN hwidth ho had
    change dartB t a = true at had
    simp only [had,Bool.not_true,Bool.false_or]
    let row := packedSector hN t a 1
    have hr := List.all_eq_true.mp rows a ha
    simp only [had,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hr
    have len := hr.2.1
    have at_index (j : ℕ) (hj : j < row.neighbors.length) :
        row.neighbors.getD j row.center = packedLabel hN (nxtK t j a % 24) := by
      rw [List.getD_eq_getElem _ _ hj]
      simp only [row,packedSector,List.getElem_map,List.getElem_range]
    change row.orientedStart entry = true
    apply List.any_eq_true.mpr
    refine ⟨word,hw,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ?_,List.contains_iff_mem.mpr ?_⟩⟩
    · rw [at_index 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) len)]
      exact edge
    · rw [at_index 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) len)]
      exact next
  · have hd : dartB t a = false := Bool.eq_false_iff.mpr had
    simp only [hd,Bool.not_false,Bool.true_or]

end LinePackings.Certificates
