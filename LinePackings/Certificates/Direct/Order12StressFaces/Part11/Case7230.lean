module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 7230

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row7230Code : RotationCode := ⟨"12 bcd,ade,afg,aghib,bjk,ckI,clhd,dglK,dFj,eiL,eLHf,gJKh",12,0xa14000214010100084041001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x39863,0x105d5c65,0x35e73,0xfa2a275,0xa5e484,0x9daa94,0x3acc3,0x5ded3,0x56ce3,0x5e8f3]⟩

def row7230Orientation : OrientationData 12 := .signed 0x44891c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022462400000000000000000000018a88900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000041141000000000000000000000000000000000000000000000000004184700000122041000000408010000000000044600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,20,0⟩,⟨0,13,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,18,2⟩,⟨14,19,23,20,8⟩,⟨13,7,7,17,3⟩,⟨13,12,15,7,10⟩,⟨8,15,19,22,4⟩,⟨8,16,22,12,4⟩,⟨1,10,12,6,0⟩,⟨11,18,14,21,6⟩,⟨11,4,21,11,1⟩,⟨9,5,5,13,1⟩,⟨9,17,13,23,5⟩,⟨7,3,7,3,1⟩]

def row7230Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨10, [4, 20, 17], 1⟩,
    .sector ⟨10, [4, 20, 17], 2⟩,
    .sector ⟨12, [4, 22, 14, 6], 2⟩,
    .sector ⟨20, [8, 23, 15, 10], 1⟩,
    .sector ⟨20, [8, 23, 15, 10], 2⟩,
    .sector ⟨20, [8, 23, 15, 10], 3⟩,
    .sector ⟨22, [19, 21, 14, 12], 2⟩,
    .fan ⟨22,21,14,12⟩]

def tree7230 : CoherenceTree 12 := .box (.close 19 0x64212170724064ba4297b476927464529271427192414270421064a742a76582407140312170)

set_option maxHeartbeats 2000000 in
theorem tree7230_checked : tree7230.withAngles (PackedGram.pattern row7230Code.edges)
    (row7230Orientation : OrientationData 12).signs row7230Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case7230 : FaceCase 12 Order12.bounds tab12 where
  index := 7230
  code := row7230Code
  orientation := row7230Orientation
  cuts := row7230Cuts
  tree := tree7230
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
