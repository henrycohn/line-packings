module

public import LinePackings.DimensionThree.Nine.FrameCertificates
public import LinePackings.Geometry.Gram.RankThreeFrameReplay
import LinePackings.DimensionThree.Nine.CoherenceBound
import LinePackings.DimensionThree.Nine.GramExclusions
public import LinePackings.DimensionThree.Nine.AngleFrames.Block00
public import LinePackings.DimensionThree.Nine.AngleFrames.Block01
public import LinePackings.DimensionThree.Nine.AngleFrames.Block02
public import LinePackings.DimensionThree.Nine.AngleFrames.Block03
public import LinePackings.DimensionThree.Nine.AngleFrames.Block04
public import LinePackings.DimensionThree.Nine.AngleFrames.Block05
public import LinePackings.DimensionThree.Nine.AngleFrames.Block06
public import LinePackings.DimensionThree.Nine.AngleFrames.Block07
public import LinePackings.DimensionThree.Nine.AngleFrames.Block08
public import LinePackings.DimensionThree.Nine.AngleFrames.Block09
public import LinePackings.DimensionThree.Nine.AngleFrames.Block10
public import LinePackings.DimensionThree.Nine.AngleFrames.Block11
public import LinePackings.DimensionThree.Nine.AngleFrames.Block12
public import LinePackings.DimensionThree.Nine.AngleFrames.Block13
public import LinePackings.DimensionThree.Nine.AngleFrames.Block14
public import LinePackings.DimensionThree.Nine.AngleFrames.Block15
public import LinePackings.DimensionThree.Nine.AngleFrames.Block16
public import LinePackings.DimensionThree.Nine.AngleFrames.Block17
public import LinePackings.DimensionThree.Nine.AngleFrames.Block18
public import LinePackings.DimensionThree.Nine.AngleFrames.Block19
public import LinePackings.DimensionThree.Nine.AngleFrames.Block20
public import LinePackings.DimensionThree.Nine.AngleFrames.Block21
public import LinePackings.DimensionThree.Nine.AngleFrames.Block22
public import LinePackings.DimensionThree.Nine.AngleFrames.Block23

/-! # Angular and frame resolutions on the selected nine-line packing -/

@[expose] public section
namespace LinePackings.NineAngleFrames

open Census RankThreeGram

def rows : List (CheckedFrameProof Block00.entry Block00.acceptsFrame Block00.bounds) :=
  List.flatten [
    Block00.rows,
    Block01.rows,
    Block02.rows,
    Block03.rows,
    Block04.rows,
    Block05.rows,
    Block06.rows,
    Block07.rows,
    Block08.rows,
    Block09.rows,
    Block10.rows,
    Block11.rows,
    Block12.rows,
    Block13.rows,
    Block14.rows,
    Block15.rows,
    Block16.rows,
    Block17.rows,
    Block18.rows,
    Block19.rows,
    Block20.rows,
    Block21.rows,
    Block22.rows,
    Block23.rows]

def indices := rows.map (fun row => row.index.val)

theorem impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (NineCatalogue.entry i) s.walk.length s.leaf.state) (hi : i.val ∈ indices) : False := by
  apply impossible_of_mem_frames rows hi s hm
  · exact NineGramObstructions.coherence_mem hr _ s.packing.property.1 s.competitive
  · exact (by norm_num : (0:ℝ) < 63/100).trans (nine_coherence_gt_63_div_100 _ s.packing.property.1)
  · intro f l G hcong hG hcheck
    exact NineFrameCertificate.impossible s hr hcong hG l f hcheck

end LinePackings.NineAngleFrames
