module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30341

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30341Code : RotationCode := ⟨"12 bcd,aef,afg,ahi,bijk,bklc,clJh,dgJK,dLe,eGHk,ejHf,fIg",12,0x8500121400a100014041000401404045,[0x228404,0x6730805,0x2440c05,0x78a4615,0x1aca14,0x56bce15,0x551024,0x4d5634,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0x126de085,0x52483,0x11b32695,0x4ea93,0x3a6c3,0x49ed3,0x566e3,0x4a8f3]⟩

def row30341Orientation : OrientationData 12 := .signed 0x1840080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,12,16,8,0⟩,⟨6,13,8,20,2⟩,⟨6,11,20,10,2⟩,⟨8,14,22,12,4⟩,⟨1,16,12,14,0⟩,⟨10,18,14,21,6⟩,⟨10,7,21,11,3⟩,⟨10,9,11,23,5⟩,⟨12,17,13,18,8⟩,⟨13,19,18,20,8⟩,⟨11,3,7,17,1⟩,⟨11,5,15,7,1⟩,⟨14,15,9,19,12⟩,⟨7,4,3,11,1⟩]

def row30341Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 0], 1⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨10, [2, 20, 22, 4], 3⟩,
    .sector ⟨10, [20, 22, 4, 2], 1⟩,
    .sector ⟨10, [20, 22, 4, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨12, [22, 19, 14, 4], 1⟩,
    .sector ⟨12, [22, 19, 14, 4], 2⟩,
    .sector ⟨18, [8, 13, 15, 20], 1⟩,
    .sector ⟨20, [18, 15, 10, 8], 2⟩,
    .fan ⟨18,13,15,20⟩,
    .fan ⟨20,8,18,15⟩]

def tree30341 : CoherenceTree 12 := .box (.split 8 0xa1b5b2a56194ba6464a964a7b487b9a6 1 2 (146336545161968) (.close 9 0x21ba21b6ba216120219561a4a192b291b921) (.close 6 0x915292519521219591529251))

set_option maxHeartbeats 2000000 in
theorem tree30341_checked : tree30341.withAngles (PackedGram.pattern row30341Code.edges)
    (row30341Orientation : OrientationData 12).signs row30341Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30341 : FaceCase 12 Order12.bounds tab12 where
  index := 30341
  code := row30341Code
  orientation := row30341Orientation
  cuts := row30341Cuts
  tree := tree30341
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
