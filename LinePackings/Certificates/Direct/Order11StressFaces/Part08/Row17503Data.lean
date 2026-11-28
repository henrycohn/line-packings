module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 17503

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row17503Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x214012100084041000401004145

def row17503Orientation : OrientationData 11 := .signed 0x2547b4a364d000000a490d000000000000000000000021572c0000020baac000002a682c000000000000000028f6b45d5cb5147b5ab8cb00000000000000000000005a8a340000000000000000000001551014cbaad22a8144aa0502a8100000025101288104051010000000000000000000000680204a080100000064e2927152444a0725031c24e2905281c000001ed934000001f24340000000000000000000000532691b24340000008c9a400000000000000000000019a889000000000004c891c0000044891c000000000009184700000000000000000000000000007416b000000838cb00000000000000000645490000000000022462400000000000000004d05ad8a8890000000000051031c0000060241c0000000000081847000000000000000000000000000043dad0ce60873082000000039820000005b8cb000000000000000000000000000000000000001219c2000001019c20000007100200000000000000000628890000000000000000000000000000000004cc20800000580308000001840080000000000041141148104000000000000000000000111141404504508010000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,20,0⟩,⟨0,11,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨12,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨8,13,19,12,4⟩,⟨10,4,21,11,1⟩,⟨5,3,1,7,3⟩]

def row17503Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨8, [2, 18, 20], 2⟩,
    .sector ⟨8, [18, 20, 2], 1⟩,
    .sector ⟨10, [4, 20, 17], 1⟩,
    .sector ⟨10, [4, 20, 17], 2⟩,
    .sector ⟨10, [20, 17, 4], 1⟩,
    .sector ⟨12, [4, 19, 14], 1⟩,
    .sector ⟨12, [4, 19, 14], 2⟩,
    .sector ⟨12, [19, 14, 4], 1⟩,
    .sector ⟨14, [6, 12, 21], 1⟩,
    .sector ⟨14, [6, 12, 21], 2⟩,
    .sector ⟨14, [12, 21, 6], 1⟩,
    .sector ⟨16, [6, 11, 18], 1⟩,
    .sector ⟨16, [6, 11, 18], 2⟩,
    .sector ⟨16, [11, 18, 6], 1⟩,
    .sector ⟨18, [8, 16, 13], 1⟩,
    .sector ⟨18, [8, 16, 13], 2⟩,
    .sector ⟨18, [16, 13, 8], 1⟩,
    .sector ⟨20, [8, 15, 10], 1⟩,
    .sector ⟨20, [8, 15, 10], 2⟩,
    .sector ⟨20, [15, 10, 8], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
