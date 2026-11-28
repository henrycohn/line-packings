module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 36647

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row36647Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x85000a100014021000401404045

def row36647Orientation : OrientationData 11 := .signed 0x9560d000000936ad000000aa24d00000000000000000000000000006d60d6155adac10d0d0aac0000000000000000000001aadcb000001ab8cb000000000000000016514950dab40000048ca2400000000000000000d55aca2889000000000000000000000000000000000000000000000000000000000000000000000000849ad0000009410d00000000000000000000001d360853e471f241c33a6208e98813e4700e988000005126b534d8266c20800000413609549070000000000064251c000000000000000024811c0000000000000000260308000006640080000000000082dcb000000838cb00000000000000000000001b043400000000000000000000000000056682c000000000000000051030c0000044880d02203000000140c320600c000000000018004300000000000186708730820000000000010a79c5b8cb000000129e7000000000000000017a047000001219c2000001019c20000007100200000000000000000628890000000000000000000000000000000004cc2080000058030800000184008000000000000000014811c000000000000000000000122841404504508010000003090310600c00000000001009030000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,12,16,8,0⟩,⟨6,5,18,15,1⟩,⟨6,11,15,10,2⟩,⟨8,13,20,12,4⟩,⟨1,7,19,14,0⟩,⟨10,9,11,21,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row36647Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 8, 10], 1⟩,
    .sector ⟨2, [8, 10, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16], 1⟩,
    .sector ⟨6, [0, 14, 16], 2⟩,
    .sector ⟨6, [14, 16, 0], 1⟩,
    .sector ⟨8, [2, 16, 18], 1⟩,
    .sector ⟨8, [2, 16, 18], 2⟩,
    .sector ⟨8, [16, 18, 2], 1⟩,
    .sector ⟨10, [2, 15, 20, 4], 1⟩,
    .sector ⟨10, [2, 15, 20, 4], 2⟩,
    .sector ⟨10, [2, 15, 20, 4], 3⟩,
    .sector ⟨10, [15, 20, 4, 2], 1⟩,
    .sector ⟨10, [15, 20, 4, 2], 2⟩,
    .sector ⟨10, [20, 4, 2, 15], 1⟩,
    .sector ⟨12, [4, 20, 19], 2⟩,
    .sector ⟨12, [20, 19, 4], 1⟩,
    .sector ⟨14, [6, 19, 11], 1⟩,
    .sector ⟨14, [6, 19, 11], 2⟩,
    .sector ⟨14, [19, 11, 6], 1⟩,
    .sector ⟨16, [6, 21, 8], 1⟩,
    .sector ⟨16, [6, 21, 8], 2⟩,
    .sector ⟨16, [21, 8, 6], 1⟩,
    .sector ⟨18, [8, 13, 15], 1⟩,
    .sector ⟨18, [8, 13, 15], 2⟩,
    .sector ⟨18, [13, 15, 8], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨20, [17, 12, 10], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
