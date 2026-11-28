module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 27477

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27477Pattern : ScaledGramReplay.Pattern 12 := PackedGram.pattern 0x940000050000140404028408400404145

def row27477Orientation : OrientationData 12 := .signed 0x1b243c000000000000000000000000000000000000000000000000051231c0000044891c0000000000000000000000000000000000000000000000000000000341c220e2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007258b0000007308b0000000000014f42000000000000129e8000000000000000017a04800000133882000001700c200000071002000000000000000005118118a104000000000004b08b0000000000000000000000000001111814046046080100000000000148120000000000000000000000122841540204508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,15,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨16,5,15,17,1⟩,⟨16,13,17,23,7⟩,⟨15,8,19,9,3⟩,⟨10,9,9,14,3⟩,⟨1,17,14,16,0⟩,⟨1,12,16,6,0⟩,⟨6,14,18,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row27477Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 15], 1⟩,
    .sector ⟨8, [2, 18, 13, 15], 2⟩,
    .sector ⟨8, [2, 18, 13, 15], 3⟩,
    .sector ⟨8, [18, 13, 15, 2], 1⟩,
    .sector ⟨8, [18, 13, 15, 2], 2⟩,
    .sector ⟨8, [13, 15, 2, 18], 1⟩,
    .sector ⟨14, [4, 9, 11, 16], 1⟩,
    .sector ⟨14, [4, 9, 11, 16], 2⟩,
    .sector ⟨14, [9, 11, 16, 4], 1⟩,
    .sector ⟨14, [9, 11, 16, 4], 2⟩,
    .sector ⟨16, [6, 14, 22], 1⟩,
    .sector ⟨20, [10, 23, 12], 2⟩]

end LinePackings.DirectSubgraphs.Order12StressFaces
