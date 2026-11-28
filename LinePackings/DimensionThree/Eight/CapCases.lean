module

public import LinePackings.Certificates.Geometry.GramRealization
public import LinePackings.Certificates.Geometry.RotationEightRows
public import LinePackings.Certificates.Cases.Order8.Gram
public import LinePackings.Certificates.Cases.Order8.GramVectors
public import LinePackings.DimensionThree.Eight.CounterexampleCycles
import LinePackings.DimensionThree.Eight.CoherenceBound
import LinePackings.Certificates.Geometry.IsolatedFaceSelection
import LinePackings.Certificates.Geometry.Perimeter
import Mathlib.Tactic.Linarith

/-! # Packed Gram, perimeter, and isolated-line exclusions for eight lines

Each packed row uses the same signed contacts and cyclic stars as the
corresponding geometric leaf in the eight-line proof.
-/

@[expose] public section
namespace LinePackings.EightCapCases
open Census PackedDisk Certificates LinePackings.Certificates.Map

def gramIndices : List ℕ := gramIdx8 ++ gramvIdx8

def excludedShape (e : EightCatalogueCase) : Bool :=
  (decide (e.order < 8) && e.faces.all (fun f => decide (f.length < 6))) ||
    e.faces.any (fun f => decide (7 < f.length))

def shapeIndices : List ℕ := (List.range eightCatalogue.size).filter
  (fun i => (eightCatalogue[i]?).any excludedShape)

def indices : List ℕ := gramIndices ++ shapeIndices

private noncomputable def sectors (i : ℕ) : Bool :=
  if h : i < ntab8 then
    packedSectorsCheck (by decide : 0 < 8) (PackedDisk.entry tab8 i) (EightPackedRows.rotation ⟨i,h⟩)
  else false

private theorem checked : gramIndices.all sectors = true := by decide +kernel

private theorem gram_impossible {r : ℝ} (s : EightCounterexample r) (hr : IsRoot8 r)
    {w : EightCatalogueWitness} {e : EightCatalogueCase}
    (he : eightCatalogue[w.which]? = some e) (hm : w.Matches e s.walk.length s.leaf.state)
    (hi : w.which ∈ gramIndices) : False := by
  have hb := (Array.getElem?_eq_some_iff.mp he).1
  have heq := Option.some.inj ((Array.getElem?_eq_getElem hb).symm.trans he)
  subst e
  let i : Fin ntab8 := ⟨w.which, hb⟩
  let W := w.rotation
  let X := s.inRotation W
  have match' : W.Matches (EightPackedRows.rotation i) s.walk.length s.leaf.state :=
    eight_matches_iff_rotation.mp hm
  have rows := List.all_eq_true.mp checked _ hi
  rw [sectors, dite_eq_left i.isLt] at rows
  have hX : IsLinePacking X := (s.rotation_facts match').1
  have hcoh : coherence X = coherence s.packing.val := (s.rotation_facts match').2.1
  have low := eight_coherence_gt_121_div_200 X hX.1
  have high := hcoh.trans_le s.competitive
  have l : (121:ℝ) ≤ 200 * coherence X := by linarith only [low]
  have u : (1000000:ℝ) * coherence X ≤ 647589 := by linarith only [high, hr.2.1]
  have real := not_gramVecInfeasible_of_match s match' (EightPackedRows.darts i) rows
    (P := gpar8) ((by norm_num : (0:ℝ) < 121/200).trans low) l u
  rcases List.mem_append.mp hi with h | h
  · exact real (gramVec_of_gram (LinePackings.Certificates.Map.gram8 _ h))
  · exact real (gramv8 _ h)

theorem impossible {r : ℝ} (s : EightCounterexample r) (hr : IsRoot8 r)
    {w : EightCatalogueWitness} {e : EightCatalogueCase}
    (he : eightCatalogue[w.which]? = some e) (hm : w.Matches e s.walk.length s.leaf.state)
    (hi : w.which ∈ indices) : False := by
  rcases List.mem_append.mp hi with hg | hshape
  · exact gram_impossible s hr he hm hg
  have shape := (List.mem_filter.mp hshape).2
  rw [he] at shape
  have hc := eight_coherence_gt_121_div_200 _ s.packing.property.1
  have hhalf : 1/2 < coherence s.packing.val := (by norm_num : (1:ℝ)/2 < 121/200).trans hc
  have hmatch := eight_matches_iff_rotation.mp hm
  simp only [Option.any_some, excludedShape, Bool.or_eq_true_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at shape
  rcases shape with ⟨hsmall, all⟩ | ⟨f, hf, hl⟩
  · obtain ⟨f, hf, h6⟩ := s.leaf.exists_rotation_face_six hhalf s.stars hmatch hsmall
    exact (all f hf).not_ge h6
  · have upper : coherence s.packing.val ≤ Real.sqrt 2 / 2 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hpos := Real.sqrt_nonneg (2:ℝ)
      have hcut : (7/10:ℝ) < Real.sqrt 2 / 2 := by nlinarith only [hsq, hpos]
      linarith only [s.competitive,hr.2.1,hcut]
    exact hl.not_ge (s.leaf.rotation_face_length_le_seven
      ((by norm_num : (0:ℝ) < 1/2).trans hhalf) s.stars upper hmatch hf)

end LinePackings.EightCapCases
