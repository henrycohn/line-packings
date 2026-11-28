module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 35051

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row35051Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0xa10012140004008410400404145

def row35051Orientation : OrientationData 11 := .signed 0x9c68f000000a326f27453c0000000000000000000000000002157080000023453c000000d0a88242a2000000042a2000001551e868f421355c26ae209151e84157096514f000000000000000000000000000142a880000000000044aa20000000000000000028812000000000000000002a0308000006a40080000000000064e2f1538bc000002503340000000000000000000000000001c99ac0000026472c000000000005326f13362c0000066c22c0000000000000000000000000000000000000051231d2266b44891c00000000000918470000000000000000000000000000000000000000000020e208000000000008a98f00000000000000000000000000000000000000000000000000000000000000000000000000000486808000004068080000020400800000000000000000000007308b0000000000014f42000000000000000000000000000048e4ad7a04800000133882000001700c200000071002000000000000000002314118a104031410000004b08b0000000000000000000000000001111814046046080100000000000148120000000000000000000000122841540204508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,20,1⟩,⟨14,13,17,19,7⟩,⟨10,8,19,9,3⟩,⟨10,9,9,14,3⟩,⟨1,15,21,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row35051Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨8, [18, 15, 2], 1⟩,
    .sector ⟨10, [2, 20, 12], 1⟩,
    .sector ⟨10, [2, 20, 12], 2⟩,
    .sector ⟨10, [20, 12, 2], 1⟩,
    .sector ⟨12, [4, 10, 19], 1⟩,
    .sector ⟨12, [4, 10, 19], 2⟩,
    .sector ⟨12, [10, 19, 4], 1⟩,
    .sector ⟨14, [4, 9, 21], 1⟩,
    .sector ⟨14, [4, 9, 21], 2⟩,
    .sector ⟨14, [9, 21, 4], 1⟩,
    .sector ⟨16, [6, 21, 18], 1⟩,
    .sector ⟨16, [21, 18, 6], 1⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 3⟩,
    .sector ⟨18, [16, 13, 8, 6], 1⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .sector ⟨18, [13, 8, 6, 16], 1⟩,
    .sector ⟨20, [10, 15, 17], 1⟩,
    .sector ⟨20, [10, 15, 17], 2⟩,
    .sector ⟨20, [15, 17, 10], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
