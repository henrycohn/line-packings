module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 36573

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row36573Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x2840008100094021001401404045

def row36573Orientation : OrientationData 11 := .signed 0x1d3a2c9d18b00000044aaf0d3a2c000000000000000000000165229691525ac10f00000125229000000000005d462c00000000001a19cb0000000000000000000000000000a30cb48ca240000000000000000000000a28890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e4700000033a6b00000013e47000000000000000019b0cb000000000000000015490700000000000000000000000000000000024811c0000000000000000000000000000000000000000000082dcc000000838cc00000000000000000645490000000000022462400000000000000004d05b18a8890000000000051030c0000044880d02203000000140c320600c0000000000180043000000000001cc32c000000000000000010a79c5b8cc000000129e7000000000000000000000000000000000000000000000000000000000000000000000000628890000000000000000000000000000000004cc2080000040660800000184008000000000000000014811c000000000000000000000122841404504508010000000000010600c00000000001009030000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,14,16,8,0⟩,⟨6,12,18,15,2⟩,⟨6,13,15,10,2⟩,⟨8,15,17,20,4⟩,⟨8,10,20,12,4⟩,⟨11,7,14,11,3⟩,⟨11,9,11,16,5⟩,⟨12,5,13,7,1⟩,⟨13,3,7,17,1⟩,⟨7,4,3,11,1⟩]

def row36573Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨2, [0, 8, 10], 2⟩,
    .sector ⟨2, [8, 10, 0], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 12, 14, 16], 3⟩,
    .sector ⟨6, [12, 14, 16, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 0], 2⟩,
    .sector ⟨6, [14, 16, 0, 12], 1⟩,
    .sector ⟨8, [2, 16, 18], 1⟩,
    .sector ⟨10, [2, 15, 17, 4], 1⟩,
    .sector ⟨10, [2, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 2], 2⟩,
    .sector ⟨10, [17, 4, 2, 15], 1⟩,
    .sector ⟨12, [4, 20, 6], 1⟩,
    .sector ⟨12, [4, 20, 6], 2⟩,
    .sector ⟨12, [20, 6, 4], 1⟩,
    .sector ⟨14, [6, 19, 11], 1⟩,
    .sector ⟨14, [19, 11, 6], 1⟩,
    .sector ⟨16, [6, 11, 21, 8], 1⟩,
    .sector ⟨16, [6, 11, 21, 8], 2⟩,
    .sector ⟨16, [6, 11, 21, 8], 3⟩,
    .sector ⟨16, [11, 21, 8, 6], 2⟩,
    .sector ⟨16, [21, 8, 6, 11], 1⟩,
    .sector ⟨18, [8, 21, 15], 2⟩,
    .sector ⟨18, [21, 15, 8], 1⟩,
    .sector ⟨20, [12, 17, 19], 1⟩,
    .sector ⟨20, [17, 19, 12], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
