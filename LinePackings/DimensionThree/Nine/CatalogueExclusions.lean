module

public import LinePackings.DimensionThree.Nine.GramExclusions
public import LinePackings.DimensionThree.Nine.GroundedCases
public import LinePackings.DimensionThree.Nine.AngleFrameCases
public import LinePackings.DimensionThree.Nine.MotionCase
public import LinePackings.DimensionThree.Nine.CoreMaps
public import LinePackings.DimensionThree.Nine.CommonCoreExclusion
import LinePackings.Geometry.Peeling.BoundedCatalogueFaces
import LinePackings.Census.PackedRotationPatterns
import LinePackings.Geometry.Contact.ContactPolygonPerimeter
import LinePackings.DimensionThree.Nine.CoherenceBound

/-! # Nine-line catalogue exclusions on the selected packing -/

@[expose] public section

namespace LinePackings
open Census

namespace NineCatalogueExclusions

private theorem agrees : NineGramObstructions.hits.all (fun h =>
    (NineCatalogue.code? h.index).any (fun row => row.edges == h.edges)) = true := by
  decide +kernel

theorem gram_impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (NineCatalogue.entry i) s.walk.length s.leaf.state)
    {hit : PackedGram.Hit} (hh : hit ∈ NineGramObstructions.hits) (hi : hit.index = i.val) : False := by
  have h := List.all_eq_true.mp agrees _ hh
  rw [hi] at h
  obtain ⟨X,hc,he,_⟩ := s.rotation_facts hm
  apply NineGramObstructions.not_realizes hr (s.inRotation w) X (hc ▸ s.competitive) hh
  cases hcode : NineCatalogue.code? i.val with
  | none => simp only [hcode,Option.any_none,Bool.false_eq_true] at h
  | some code =>
    have ha : code.edges = hit.edges := by simpa only [hcode,Option.any_some,beq_iff_eq] using h
    have hp : (NineCatalogue.entry i).pattern = PackedGram.pattern hit.edges := by
      funext a b
      simp only [NineCatalogue.entry,hcode,Option.getD_some,RotationCode.entry_pattern,ha]
    exact hp ▸ he

theorem face_length_le_seven {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {entry : CatalogueRotation 9}
    (hm : w.Matches entry s.walk.length s.leaf.state) {word : List (Fin 18)} (hw : word ∈ entry.faces) :
    word.length ≤ 7 := by
  obtain ⟨x, hx⟩ := s.leaf.exists_rotation_face_length hm hw
  rw [hx]
  exact contactFace_ncard_le_seven s.packing
    (lt_trans (by norm_num) (nine_coherence_gt_63_div_100 _ s.packing.property.1)) s.stars
    (s.competitive.trans_lt hr.lt_sqrt_two_div_two) x

def excluded (i : Fin NineCatalogue.size) : Bool :=
  ((((NineGramObstructions.hits.any (fun h => h.index == i.val) ||
    NineGroundedCases.indices.contains i.val) || NineAngleFrames.indices.contains i.val) || (i.val == 68)) || NineCoreMaps.indices.contains i.val) ||
    (NineCatalogue.entry i).faces.any (fun w => decide (7 < w.length))

theorem impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (NineCatalogue.entry i) s.walk.length s.leaf.state) (h : excluded i = true) : False := by
  simp only [excluded,Bool.or_eq_true_iff,List.any_eq_true,List.contains_iff_mem,
    beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ((((⟨hit,hh,hi⟩ | hi) | hi) | hi) | hi) | ⟨word,hw,hwide⟩
  · exact gram_impossible s hr hm hh hi
  · exact NineGroundedCases.impossible s hr hm hi
  · exact NineAngleFrames.impossible s hr hm hi
  · obtain rfl : i = ⟨68,by decide⟩ := Fin.ext hi
    exact NineMotionCase.impossible s hr hm
  · exact NineHoleCover.common_core_impossible s hr (NineCoreMaps.confined s hr hm hi)
  · exact (face_length_le_seven s hr hm hw).not_gt hwide

theorem excluded_count : ((List.finRange NineCatalogue.size).filter excluded).length = 1047 := by
  decide +kernel

theorem only_remaining_index (i : Fin NineCatalogue.size) (h : excluded i = false) : i.val = 1020 := by
  have all : ∀ i : Fin NineCatalogue.size, excluded i = false → i.val = 1020 := by decide +kernel
  exact all i h

theorem matched_index_eq_1020 {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (NineCatalogue.entry i) s.walk.length s.leaf.state) : i.val = 1020 := by
  cases h : excluded i with
  | false => exact only_remaining_index i h
  | true => exact False.elim (impossible s hr hm h)

end NineCatalogueExclusions
end LinePackings
