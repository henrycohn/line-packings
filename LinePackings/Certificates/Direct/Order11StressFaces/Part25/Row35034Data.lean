module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 35034

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row35034Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x850002140404028400400404145

def row35034Orientation : OrientationData 11 := .signed 0x9560d000000936ad000000000002a693400000000000000002917bc6d60d5548bc000006b03340000000000000000000001a3d4f0000000000000000000000000001651410000000000048ca051328140ca04000000000002514128a1040514100000000000000000000000000000000000000000000680204a0801000000849ad0000000000025033400000000000000001d362c000001c99ac0000026472c000000000000000013362d349ad66c22c0000000000000000000000000000000000000051231c0000044891c000000000009184700000000000000000000000000008bd4f000000341c220e20800000010708000000000006c0cd000000000000000000000000000000000000000000000000000000000000000000486808000004068080000020400800000000000000000000007308b0000000000014f42000000000000129e80000000000048e4ad7a04800000133882000001700c2000000710020000000000000000051181000000000000000004b08b0000000000000000000000000001111814046040000000000000000148120000000000000000000000122841540204508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨14,5,15,17,1⟩,⟨13,8,7,19,3⟩,⟨10,9,9,14,3⟩,⟨1,15,14,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row35034Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [18, 15, 2], 1⟩,
    .sector ⟨10, [2, 15, 20], 1⟩,
    .sector ⟨10, [2, 15, 20], 2⟩,
    .sector ⟨12, [4, 20, 19], 1⟩,
    .sector ⟨12, [4, 20, 19], 2⟩,
    .sector ⟨12, [20, 19, 4], 1⟩,
    .sector ⟨14, [4, 9, 11, 16], 1⟩,
    .sector ⟨14, [4, 9, 11, 16], 2⟩,
    .sector ⟨14, [4, 9, 11, 16], 3⟩,
    .sector ⟨14, [9, 11, 16, 4], 1⟩,
    .sector ⟨14, [9, 11, 16, 4], 2⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .sector ⟨16, [14, 21, 6], 1⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .sector ⟨18, [6, 13, 8], 2⟩,
    .sector ⟨18, [13, 8, 6], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨20, [17, 12, 10], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
