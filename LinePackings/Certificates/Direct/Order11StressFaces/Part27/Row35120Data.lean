module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 35120

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row35120Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x1084010040484008410400404145

def row35120Orientation : OrientationData 11 := .signed 0x1ace2f0000006566f0000004524729231c0000005491c00000000000000000000000000000000000000000000000001d562c000001c9aac000002a472c00000000000532af13562c000006ac22c00000000000000000000000000000000000000000001226ab448a1c00000000000a1847000000000000000000000000000064e2f27153c0000025033400000000000000000000000000000000000000000000000000000009a98f000000000000000000000000000000000000000000000000000000051231c0000064241c00000000000918470000000000000000000000000000545e822f420341c220e208145e80107086454f000000000000000000000000000042a280000000000004a8a00000000000000000628120000004868080000040680800000000000000000000006392b0000007308b0000000000000000000000000000789480000000000048e4ad7a04800000133882000001700c200000071002000000000000000002314118a10400000000000000000000000000000000000000000001111814046046080100000000000148120000000000000000000000122841000000508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,17,1⟩,⟨14,13,17,19,7⟩,⟨14,8,19,21,3⟩,⟨10,9,9,14,3⟩,⟨1,12,16,6,0⟩,⟨6,15,18,20,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row35120Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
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
    .sector ⟨8, [2, 20, 15], 1⟩,
    .sector ⟨8, [2, 20, 15], 2⟩,
    .sector ⟨8, [20, 15, 2], 1⟩,
    .sector ⟨10, [2, 17, 12], 1⟩,
    .sector ⟨10, [2, 17, 12], 2⟩,
    .sector ⟨10, [17, 12, 2], 1⟩,
    .sector ⟨12, [4, 10, 21], 1⟩,
    .sector ⟨12, [4, 10, 21], 2⟩,
    .sector ⟨12, [10, 21, 4], 1⟩,
    .sector ⟨14, [4, 9, 16], 1⟩,
    .sector ⟨14, [4, 9, 16], 2⟩,
    .sector ⟨14, [9, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 11, 18], 1⟩,
    .sector ⟨16, [6, 14, 11, 18], 2⟩,
    .sector ⟨16, [14, 11, 18, 6], 1⟩,
    .sector ⟨16, [14, 11, 18, 6], 2⟩,
    .sector ⟨18, [6, 16, 20], 2⟩,
    .sector ⟨18, [16, 20, 6], 1⟩,
    .sector ⟨20, [8, 18, 13], 1⟩,
    .sector ⟨20, [8, 18, 13], 2⟩,
    .sector ⟨20, [18, 13, 8], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
