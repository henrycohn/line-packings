module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 21513

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21513Pattern : ScaledGramReplay.Pattern 12 := PackedGram.pattern 0x85000005000a100204000400401444145

def row21513Orientation : OrientationData 12 := .signed 0x8224f25033c00000000000000001d363053e481f24200000008e9b013e48000000000005126bc0000066c230000000000015490800000000000642520000004c893c0000024812000000000000000000000000000000000000000000000000000000000000020e20800000000000000000000006c0cf0000000000000000000000000000000000000000000051033c0000000000000000486808000004068080000020400800000000000000000000007308c000000000000000000000000000078948000000000000000017a04800000133882000001700c200000071002000000000000000006288b000000000001a643c000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841404504508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,13,18,15,2⟩,⟨7,5,15,23,1⟩,⟨7,16,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,17,22,16,0⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,8,9,3,7⟩]

def row21513Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18], 2⟩,
    .sector ⟨8, [6, 18, 2], 1⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 3⟩,
    .sector ⟨12, [17, 19, 4, 20], 1⟩,
    .sector ⟨16, [6, 22, 13], 2⟩,
    .sector ⟨18, [8, 13, 15], 1⟩,
    .sector ⟨18, [8, 13, 15], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩]

end LinePackings.DirectSubgraphs.Order12StressFaces
