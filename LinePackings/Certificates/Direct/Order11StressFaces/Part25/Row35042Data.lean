module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 35042

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row35042Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x2840000140484008410400404145

def row35042Orientation : OrientationData 11 := .signed 0x9560d1d3a2c9d18b0000014ce8b0d2ab400000000000000000000016522f69153c000006b033400000000000000005d462c0000068e4ac0000068472c000000000015328f53462c0000028c22c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002503340000000000000000000000000001c99ac0000026472c00000000000000000000000000066c22c0000000000000000000000000000000000000051231c0000044891c00000000000918470000000000000000000000000000545e822f420341c220e208145e80000006454f000000000000000000000000000042a280000000000004a8a0000000000000000062812000000486808000004068080000000000000000000000000000000007308b0000000000014f42000000000000789480000000000048e4ad7a04800000133882000001700c200000071002000000000000000002314118a104031410000004b08b0000000000000000000000000001111814046040000000000000000148120000000000000000000000122841540204508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,17,1⟩,⟨14,13,17,20,7⟩,⟨10,8,19,9,3⟩,⟨10,9,9,14,3⟩,⟨1,12,16,6,0⟩,⟨11,15,21,13,5⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row35042Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨8, [18, 15, 2], 1⟩,
    .sector ⟨10, [2, 17, 12], 1⟩,
    .sector ⟨10, [2, 17, 12], 2⟩,
    .sector ⟨12, [4, 10, 20], 1⟩,
    .sector ⟨12, [4, 10, 20], 2⟩,
    .sector ⟨14, [4, 9, 16], 1⟩,
    .sector ⟨14, [4, 9, 16], 2⟩,
    .sector ⟨14, [9, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 11, 21], 1⟩,
    .sector ⟨16, [6, 14, 11, 21], 2⟩,
    .sector ⟨16, [6, 14, 11, 21], 3⟩,
    .sector ⟨16, [14, 11, 21, 6], 1⟩,
    .sector ⟨16, [14, 11, 21, 6], 2⟩,
    .sector ⟨16, [11, 21, 6, 14], 1⟩,
    .sector ⟨18, [21, 8, 6], 1⟩,
    .sector ⟨20, [12, 17, 19], 2⟩,
    .sector ⟨20, [17, 19, 12], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
