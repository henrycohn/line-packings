module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 14488

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row14488Code : RotationCode := ⟨"12 bcd,ade,afg,ahijb,bjkl,clIg,cfJK,dKL,dFj,diGe,eGH,eHf",12,0x21400284012140084001010401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x448c24,0x3cd234,0x31443,0x2da53,0x105ddc65,0x4a063,0xfb2a275,0x46673,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x64e2a4,0x849ab4]⟩

def row14488Orientation : OrientationData 12 := .signed 0x408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,12,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,18,2⟩,⟨6,14,18,8,2⟩,⟨15,5,20,15,1⟩,⟨12,13,7,17,10⟩,⟨12,18,17,10,7⟩,⟨1,16,12,21,0⟩,⟨1,17,21,14,0⟩,⟨1,10,14,6,0⟩,⟨11,19,16,18,6⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨13,7,7,19,3⟩]

def row14488Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨10, [4, 22, 17, 12], 2⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .sector ⟨22, [8, 15, 10], 2⟩]

def tree14488 : CoherenceTree 12 := .box (.close 10 0x8290928080929082825442814210408121802130)

set_option maxHeartbeats 2000000 in
theorem tree14488_checked : tree14488.withAngles (PackedGram.pattern row14488Code.edges)
    (row14488Orientation : OrientationData 12).signs row14488Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case14488 : FaceCase 12 Order12.bounds tab12 where
  index := 14488
  code := row14488Code
  orientation := row14488Orientation
  cuts := row14488Cuts
  tree := tree14488
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14488_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
