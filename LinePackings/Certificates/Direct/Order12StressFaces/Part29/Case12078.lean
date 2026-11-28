module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 12078

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row12078Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cIJl,dlK,dFGj,eiGL,eLHf,gJKh",12,0xa14000214012100284001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105d5c65,0xfa2a275,0xa5e484,0x9daa94,0x4e2c3,0x5a6c3,0x424d3,0x4aed3,0x56ce3,0x5e8f3]⟩

def row12078Orientation : OrientationData 12 := .signed 0x186708730820000000000000000000000000000000000000000000000000000000000001219c2000000000000000000000000000000000000000000000000000000000000000000000000000004cc20800000580308000001840080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,20,0⟩,⟨0,11,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,16,16,18,2⟩,⟨12,17,18,23,8⟩,⟨12,19,23,20,8⟩,⟨11,7,7,17,3⟩,⟨11,5,15,7,1⟩,⟨8,14,17,12,4⟩,⟨1,15,12,22,0⟩,⟨1,18,22,14,0⟩,⟨10,4,21,11,1⟩,⟨10,9,11,16,5⟩,⟨7,13,9,19,3⟩,⟨7,3,7,3,1⟩]

def row12078Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨12, [4, 17, 19, 22], 2⟩,
    .sector ⟨16, [6, 11, 13, 18], 2⟩,
    .sector ⟨18, [8, 16, 13, 23], 2⟩,
    .sector ⟨20, [8, 23, 15, 10], 2⟩,
    .sector ⟨22, [12, 19, 21, 14], 3⟩,
    .sector ⟨22, [19, 21, 14, 12], 2⟩]

def tree12078 : CoherenceTree 12 := .box (.split 1 0x7263 1 9 (146336545161968) (.split 8 0x61302130321060322130321021979174 2 7 (44581315724683) (.close 7 0x7610619761947192706276327291) (.close 2 0x71929721)) (.close 5 0x94719741719491749741))

set_option maxHeartbeats 2000000 in
theorem tree12078_checked : tree12078.withAngles (PackedGram.pattern row12078Code.edges)
    (row12078Orientation : OrientationData 12).signs row12078Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case12078 : FaceCase 12 Order12.bounds tab12 where
  index := 12078
  code := row12078Code
  orientation := row12078Orientation
  cuts := row12078Cuts
  tree := tree12078
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12078_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
