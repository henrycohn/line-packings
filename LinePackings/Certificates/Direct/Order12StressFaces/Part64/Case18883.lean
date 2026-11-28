module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 18883

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row18883Code : RotationCode := ⟨"12 bcd,adef,afg,ahib,bij,bkc,ckIJ,dJl,dlKGe,eGH,fLIg,hKi",12,0x85000085000a100214001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0x2a977c9027,0x3c5234,0x266eb55637,0x651444,0x5d5a54,0x859c64,0x7de274,0x936084,0x8b2694,0x468c3,0x560d3,0x56d03,0x5e913]⟩

def row18883Orientation : OrientationData 12 := .signed 0x4cc20800000580308000001840080000000000000000000000000000000000000000000122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,5,18,15,1⟩,⟨7,13,15,23,2⟩,⟨7,19,23,20,2⟩,⟨10,16,20,12,4⟩,⟨1,15,12,19,0⟩,⟨1,9,19,14,0⟩,⟨1,12,14,6,0⟩,⟨14,17,16,13,8⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,17,3⟩,⟨9,18,21,22,3⟩]

def row18883Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨16, [6, 22, 21, 13, 8], 3⟩,
    .sector ⟨20, [10, 23, 17, 12], 2⟩]

def tree18883 : CoherenceTree 12 := .box (.split 4 0x5021213032606032 0 5 (146336545161968) (.close 6 0x105220512130321050822150) (.close 5 0x52808250852050828052))

set_option maxHeartbeats 2000000 in
theorem tree18883_checked : tree18883.withAngles (PackedGram.pattern row18883Code.edges)
    (row18883Orientation : OrientationData 12).signs row18883Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case18883 : FaceCase 12 Order12.bounds tab12 where
  index := 18883
  code := row18883Code
  orientation := row18883Orientation
  cuts := row18883Cuts
  tree := tree18883
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18883_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
