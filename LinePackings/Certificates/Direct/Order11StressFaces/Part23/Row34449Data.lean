module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 34449

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row34449Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x850028400004008408400444145

def row34449Orientation : OrientationData 11 := .signed 0xa464f0000000000029253c0000000000000000000000000000000006d60d5548bc000006b033400000000000000000000000000000000000000000000000000000016514150dab40000048ca051328140ca04000000000002514128a104051412a643400000000000000000000000000000000000000000000a08012137080000023253c000000d09882426200000004262000001549e864f42134dc266e209149e841370800000000000000000000000000000000142a480000000000044a9200000000000000000248120000000000000000026030800000664008000000000000000000000071a0220e20800000000000000002086b46c0cd0000000000000000000000000000000000000000000051033400000000000000004868080000040680800000204008000000000007258b0000007308b0000000000014f42000000000000789480000000000048e4ad7a04800000133882000001700c200000071002000000000000000000000018a104000000c86b44b08b0000000000000000000000000001111814046046080100000000000148120000000000000000000000122841000000508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,18,1⟩,⟨13,8,7,9,3⟩,⟨10,9,9,14,3⟩,⟨1,15,19,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row34449Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 13, 15], 2⟩,
    .sector ⟨8, [2, 6, 13, 15], 3⟩,
    .sector ⟨8, [6, 13, 15, 2], 1⟩,
    .sector ⟨8, [6, 13, 15, 2], 2⟩,
    .sector ⟨8, [13, 15, 2, 6], 1⟩,
    .sector ⟨10, [2, 18, 20], 1⟩,
    .sector ⟨10, [2, 18, 20], 2⟩,
    .sector ⟨12, [4, 20, 9], 1⟩,
    .sector ⟨12, [20, 9, 4], 1⟩,
    .sector ⟨14, [4, 9, 19], 1⟩,
    .sector ⟨14, [4, 9, 19], 2⟩,
    .sector ⟨14, [9, 19, 4], 1⟩,
    .sector ⟨16, [6, 19, 21], 1⟩,
    .sector ⟨16, [6, 19, 21], 2⟩,
    .sector ⟨16, [19, 21, 6], 1⟩,
    .sector ⟨18, [10, 15, 17], 1⟩,
    .sector ⟨18, [15, 17, 10], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨20, [17, 12, 10], 1⟩,
    .fan ⟨6,8,2,0⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
