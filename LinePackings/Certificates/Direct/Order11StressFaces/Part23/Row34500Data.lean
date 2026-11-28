module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 34500

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row34500Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x850008500404000408400444145

def row34500Orientation : OrientationData 11 := .signed 0x29253c0000000000000000000000000002917bc6d60d5548bc000006b033400000000000000000000017aa8f00000000000000000000000000016514150dab5336ad48ca051328140ca04000000000002514128a1040000000000000000000000000000000000000000000000000680204a080122f93c0000023253c0000000000000000000000000000000007c94f5d34ac0000008e9ac000000000000000066962c0000066c22c00000000001549080000000000044a920000000000000000024812000000000000000000000000000000000000000000000545ef000000341c220e20800000010708000002086b46c0cd0000000000000000000000000000000000000000000051033400000000000000000000000000040680800000204008000000000007258b0000007308b0000000000000000000000000000000000000000000052472c0000000000133882000001700c200000071002000000000000000005118118a104000000c86b44b08b0000000000000000000000000001111814046046080100000000000148120000000000000000000000122841000000508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,18,2⟩,⟨14,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨10,9,9,19,3⟩,⟨10,15,19,14,4⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row34500Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 1⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨8, [13, 18, 2, 6], 1⟩,
    .sector ⟨10, [2, 18, 20], 1⟩,
    .sector ⟨10, [2, 18, 20], 2⟩,
    .sector ⟨10, [18, 20, 2], 1⟩,
    .sector ⟨12, [4, 20, 9], 1⟩,
    .sector ⟨12, [4, 20, 9], 2⟩,
    .sector ⟨12, [20, 9, 4], 1⟩,
    .sector ⟨14, [4, 19, 16], 1⟩,
    .sector ⟨14, [4, 19, 16], 2⟩,
    .sector ⟨14, [19, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .sector ⟨16, [14, 21, 6], 1⟩,
    .sector ⟨18, [8, 15, 10], 1⟩,
    .sector ⟨18, [15, 10, 8], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨20, [17, 12, 10], 1⟩,
    .fan ⟨6,8,2,0⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
