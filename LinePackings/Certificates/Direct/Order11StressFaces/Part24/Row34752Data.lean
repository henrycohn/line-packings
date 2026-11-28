module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 34752

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row34752Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x85000a100404020400400444145

def row34752Orientation : OrientationData 11 := .signed 0x8224d2503340000000000000000000000000001f24200000008e9ac13e480000000000000000000000000000000000000000000000000000000642520000004c8934000002481200000000000000000000000000000000000000000000000000000000341c220e20800000010708000000000000000000000000000000000000000000000000000000000000510334000000000000000048680800000406808000000000000000000000000000000000000000000000000010a7a000000000000129e8000000000000000017a04800000133882000001700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841540204508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,18,2⟩,⟨7,11,18,15,2⟩,⟨14,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨13,9,9,19,3⟩,⟨1,15,14,16,0⟩,⟨12,4,21,13,1⟩,⟨5,3,1,7,3⟩]

def row34752Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18], 2⟩,
    .sector ⟨8, [6, 18, 2], 1⟩,
    .sector ⟨10, [2, 15, 20], 1⟩,
    .sector ⟨14, [4, 19, 11, 16], 1⟩,
    .sector ⟨14, [4, 19, 11, 16], 2⟩,
    .sector ⟨14, [4, 19, 11, 16], 3⟩,
    .sector ⟨14, [19, 11, 16, 4], 1⟩,
    .sector ⟨14, [19, 11, 16, 4], 2⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨18, [8, 13, 15], 2⟩,
    .fan ⟨6,8,2,0⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
