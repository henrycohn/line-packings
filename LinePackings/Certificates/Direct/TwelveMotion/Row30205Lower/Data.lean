module

public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Census.PackedRotationPatterns
public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Rotation and interval bounds for twelve-line row 30205
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30205Lower
open Census Census.PackedDisk RankThreeGram

def code : RotationCode := ⟨"12 bcd,aef,afg,aghi,bijk,bHlc,cJKd,dKFL,dLe,eLG,eGH,fHIJ", 12, 0x2a1000284002100014021001401404045, [0x228404, 0x330804, 0x2440c05, 0x78a4615, 0x1aca14, 0x2b4e14, 0xa7d1025, 0x9ab9635, 0xc9d9445, 0xbbc9a55, 0x755864, 0x85dc64, 0x6d1e74, 0x7da274, 0x95e084, 0xa36484, 0x8da694, 0x9b2a94, 0x59ea3, 0x3aeb3]⟩

def sides : ℕ := 0x25783c00000193b249d949112bbc00000093b240000000000085dcc000000000006f043c342ec00000000000000000000006cf54c000006ee330000000000000000059652400000000001b118900000000000000000000002ca22400000000000000000000000000000000000000000000000000000000000000000000000000000a3650000000a49100000000000000000000000000000000000000000000000000000000000000000001d562c53e871f441c33aab00000013e87000000000005146c1ab0cb00000000000000001551070000000000068251c000000000000000028811c00000000000000000000000000000000000000000000000000000009410f0000000000000000000000000000000000000000000000000000000000000532691b24400000008c9a400000000000000000000019a88900000000000000000000000000000000000000000000000000000000000000000000000000000000000838cc0000000000000000000000000000000000000000000000000000000000000000000000000000051030c0000044880d02203000000140c320600c0000000000180043000000000001cc32c000000000000000010a79c00000000000129e7000000000000000017a04700000000000000000000000000000000000000000000000000628890000000000000000000000000000000004cc2080000040660800000184008000000000000000014811c000000000000000000000122841404504508010000003090310600c00000000001009030000003100244600c20801

def joins : List (RotationFaceJoin 12) := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,14,16,8,0⟩,⟨6,15,8,20,2⟩,⟨6,12,20,15,2⟩,⟨6,18,15,10,2⟩,⟨8,16,22,19,4⟩,⟨8,17,19,12,4⟩,⟨1,10,12,6,0⟩,⟨11,19,14,23,6⟩,⟨14,9,23,18,5⟩,⟨12,13,7,15,13⟩,⟨12,5,13,7,1⟩,⟨16,3,17,9,1⟩,⟨17,7,9,21,3⟩,⟨9,4,11,5,1⟩]

def cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 2⟩,
  .sector ⟨2, [0, 8, 10], 1⟩,
  .sector ⟨2, [8, 10, 0], 1⟩,
  .sector ⟨4, [0, 10, 12], 1⟩,
  .sector ⟨4, [10, 12, 0], 1⟩,
  .sector ⟨6, [0, 12, 14, 16], 1⟩,
  .sector ⟨6, [0, 12, 14, 16], 2⟩,
  .sector ⟨6, [0, 12, 14, 16], 3⟩,
  .sector ⟨6, [12, 14, 16, 0], 1⟩,
  .sector ⟨6, [12, 14, 16, 0], 2⟩,
  .sector ⟨8, [2, 16, 18, 20], 1⟩,
  .sector ⟨8, [2, 16, 18, 20], 2⟩,
  .sector ⟨8, [2, 16, 18, 20], 3⟩,
  .sector ⟨8, [16, 18, 20, 2], 2⟩,
  .sector ⟨10, [2, 15, 22, 4], 1⟩,
  .sector ⟨10, [2, 15, 22, 4], 2⟩,
  .sector ⟨10, [2, 15, 22, 4], 3⟩,
  .sector ⟨10, [15, 22, 4, 2], 2⟩,
  .sector ⟨10, [22, 4, 2, 15], 1⟩,
  .sector ⟨12, [4, 19, 21, 6], 1⟩,
  .sector ⟨12, [4, 19, 21, 6], 2⟩,
  .sector ⟨12, [4, 19, 21, 6], 3⟩,
  .sector ⟨12, [19, 21, 6, 4], 1⟩,
  .sector ⟨12, [19, 21, 6, 4], 2⟩,
  .sector ⟨14, [6, 21, 11, 23], 1⟩,
  .sector ⟨14, [6, 21, 11, 23], 2⟩,
  .sector ⟨14, [6, 21, 11, 23], 3⟩,
  .sector ⟨14, [21, 11, 23, 6], 1⟩,
  .sector ⟨14, [21, 11, 23, 6], 2⟩,
  .sector ⟨16, [6, 23, 8], 1⟩,
  .sector ⟨16, [6, 23, 8], 2⟩,
  .sector ⟨18, [8, 23, 13], 1⟩,
  .sector ⟨18, [23, 13, 8], 1⟩,
  .sector ⟨20, [8, 13, 15], 1⟩,
  .sector ⟨20, [8, 13, 15], 2⟩,
  .sector ⟨20, [13, 15, 8], 1⟩,
  .sector ⟨22, [10, 15, 17, 19], 2⟩,
  .sector ⟨22, [10, 15, 17, 19], 3⟩,
  .sector ⟨22, [15, 17, 19, 10], 1⟩,
  .sector ⟨22, [15, 17, 19, 10], 2⟩,
  .sector ⟨22, [17, 19, 10, 15], 1⟩]

def motions : List (Motion 12) := []

def finish (_ : ScaledIntervals.Bounds) (g : Grid 12) : Bool :=
  motions.any (fun motion => motion.check (PackedGram.pattern code.edges) g)

def bounds : ScaledIntervals.Bounds := (203787883138514, 208841972787478)

theorem rotation_checked : checkRotation 12 (entry tab12 30205) (code.entry 12) = true := by
  decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30205Lower
