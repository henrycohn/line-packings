module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 18884

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row18884Code : RotationCode := ⟨"12 bcd,adef,afg,ahib,bij,bkc,ckIl,dJK,dKGLe,eLH,fHIg,gIJ",12,0x284000a50008100214001000401404145,[0x228404,0x19d3b30807,0x8c03,0x1c613,0x1aca14,0x15b793ce17,0x440c24,0x1547c9026,0x3c5234,0x133755636,0x651444,0x5d5a54,0x855c64,0x7d2274,0x95e084,0x8da694,0x5a2c3,0x468c3,0x560d3,0x42ed3]⟩

def row18884Orientation : OrientationData 12 := .signed 0x4cc20800000580308000001840080000000000000000000000000000000000000000000122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,5,18,15,1⟩,⟨7,13,15,20,2⟩,⟨10,17,20,12,4⟩,⟨1,16,12,22,0⟩,⟨1,15,22,19,0⟩,⟨1,9,19,14,0⟩,⟨1,12,14,6,0⟩,⟨14,19,16,23,8⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,17,3⟩,⟨12,18,21,16,6⟩]

def row18884Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨12, [4, 20, 17, 22], 2⟩,
    .sector ⟨16, [6, 21, 13, 23, 8], 2⟩,
    .sector ⟨20, [10, 15, 17, 12], 2⟩]

def tree18884 : CoherenceTree 12 := .box (.split 4 0x5021213032606032 0 5 (146336545161968) (.close 6 0x105220512130321050822150) (.close 5 0x52808250852050828052))

set_option maxHeartbeats 2000000 in
theorem tree18884_checked : tree18884.withAngles (PackedGram.pattern row18884Code.edges)
    (row18884Orientation : OrientationData 12).signs row18884Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case18884 : FaceCase 12 Order12.bounds tab12 where
  index := 18884
  code := row18884Code
  orientation := row18884Orientation
  cuts := row18884Cuts
  tree := tree18884
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18884_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
