module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 1373

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row1373Pattern : ScaledGramReplay.Pattern 12 := PackedGram.pattern 0x2140010100084029001401404045

def row1373Orientation : OrientationData 12 := .signed 0xa4e29000001652695549a5ac90f00000000000000000000000000018b2896915240000000000000000000000000005d462c0000050fabd33a8b0000000000000000153289000000a30cb48ca240000000000000000000000a288900000000000000000000000000000000000000000000000000000000000000000000000064e2900000044a030000000000005280c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c890c0000044890c0000000000000000000000000000000000000000000082dcc000000838cc00000000000000000645490000000000022462400000000000000004d05b18a8890000000000051030c0000060240c00000000000140c320600c0000000000180043000000000001cc32c000000000000000014f41c5b8cc000000129e7000000000000000017a04700000000000000000000000000000000000000000000000000628890000000000000000000000000000000004cc2080000040660800000184008000000000000000014811c000000000000000000000122841404504508010000003090310600c00000000001009030000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,9,16,18,0⟩,⟨2,14,18,8,0⟩,⟨6,13,15,10,2⟩,⟨8,3,17,19,1⟩,⟨8,15,19,20,4⟩,⟨8,10,20,12,4⟩,⟨11,7,14,11,3⟩,⟨9,5,5,13,1⟩,⟨9,12,13,21,5⟩,⟨9,4,11,5,1⟩]

def row1373Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨2, [0, 8, 10], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16], 1⟩,
    .sector ⟨6, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 12, 14, 16], 3⟩,
    .sector ⟨6, [12, 14, 16, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 0], 2⟩,
    .sector ⟨8, [2, 18, 15], 1⟩,
    .sector ⟨10, [2, 15, 17, 4], 1⟩,
    .sector ⟨10, [2, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 2], 2⟩,
    .sector ⟨10, [17, 4, 2, 15], 1⟩,
    .sector ⟨12, [4, 20, 6], 1⟩,
    .sector ⟨12, [4, 20, 6], 2⟩,
    .sector ⟨14, [6, 20, 9, 11], 1⟩,
    .sector ⟨14, [6, 20, 9, 11], 2⟩,
    .sector ⟨14, [6, 20, 9, 11], 3⟩,
    .sector ⟨14, [20, 9, 11, 6], 2⟩,
    .sector ⟨14, [9, 11, 6, 20], 1⟩,
    .sector ⟨16, [6, 11, 18], 2⟩,
    .sector ⟨16, [11, 18, 6], 1⟩,
    .sector ⟨18, [8, 16, 21], 1⟩,
    .sector ⟨18, [8, 16, 21], 2⟩,
    .sector ⟨18, [16, 21, 8], 1⟩,
    .sector ⟨20, [12, 19, 14], 1⟩]

end LinePackings.DirectSubgraphs.Order12StressFaces
