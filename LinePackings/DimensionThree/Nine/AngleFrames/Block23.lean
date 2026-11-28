module

public import LinePackings.Geometry.Gram.RankThreeFrameReplay
public import LinePackings.DimensionThree.Nine.FrameCertificates
public import LinePackings.DimensionThree.Nine.GroundedCases

/-! # Signed angular contractions and candidate-frame checks -/

@[expose] public section
namespace LinePackings.NineAngleFrames.Block23
open RankThreeGram Census

abbrev entry := NineGroundedCases.entry
def bounds : ScaledIntervals.Bounds := (177329235327713,188408934835975)

def acceptsFrame (f : Bool) (p : FrameRelabel 9) := NineFrameCertificate.check p f

def case1047 : FrameProof 9 where
  edges := 0x894048410508405445
  sides := 0x7308d0000000000000000000000000000000000000000000000000000000000001395e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100200000000000
  joins := [⟨0,3,0,2,4⟩,⟨0,9,2,12,0⟩,⟨0,12,12,4,0⟩,⟨0,1,4,0,2⟩,⟨3,2,0,8,2⟩,⟨3,8,8,2,0⟩,⟨9,18,10,12,2⟩,⟨12,10,14,4,3⟩,⟨2,14,6,16,0⟩,⟨2,16,16,8,0⟩,⟨8,13,15,5,2⟩,⟨8,6,5,7,1⟩,⟨8,15,7,10,2⟩,⟨18,17,17,14,9⟩,⟨10,11,3,11,4⟩,⟨10,4,9,3,1⟩,⟨14,19,11,16,6⟩,⟨13,5,13,5,1⟩,⟨6,7,1,7,5⟩]
  tree := .split (182869085081844) (.box (.close 2 0x41505410)) (.box (.close 5 0x10747163637270327381))
  cuts := [
    .sector ⟨0, [2, 4, 6, 8], 2⟩,
    .sector ⟨2, [0, 8, 10, 12], 2⟩,
    .sector ⟨6, [0, 4, 11, 16], 2⟩,
    .sector ⟨8, [0, 16, 15, 2], 2⟩,
    .sector ⟨8, [16, 15, 2, 0], 2⟩,
    .sector ⟨10, [2, 7, 17, 12], 2⟩,
    .sector ⟨10, [7, 17, 12, 2], 2⟩,
    .sector ⟨12, [2, 10, 14, 4], 2⟩,
    .sector ⟨16, [6, 11, 15, 8], 2⟩,
    .sector ⟨16, [11, 15, 8, 6], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case1047_valid : case1047.Valid acceptsFrame (entry ⟨1047,by decide⟩) bounds := by
  decide +kernel

def rows : List (CheckedFrameProof entry acceptsFrame bounds) := [
  ⟨⟨1047,by decide⟩,case1047,case1047_valid⟩]

def indices := rows.map (fun row => row.index.val)

end LinePackings.NineAngleFrames.Block23
