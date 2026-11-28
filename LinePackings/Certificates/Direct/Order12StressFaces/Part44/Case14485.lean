module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 14485

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row14485Code : RotationCode := ⟨"12 bcd,ade,afg,ahijb,bjkl,clIg,cfIK,dKL,dFGj,die,eGH,eHf",12,0x21400284010140284001010401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x448c24,0x3cd234,0x31443,0x2da53,0x105ddc65,0x4a063,0xfb2a275,0x46673,0x146c2485,0xb3e884,0x138b2a95,0xabae94,0x322a3,0x41ab3]⟩

def row14485Orientation : OrientationData 12 := .signed 0x3100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,12,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,18,2⟩,⟨6,14,18,8,2⟩,⟨15,5,20,15,1⟩,⟨12,13,7,17,10⟩,⟨12,18,17,10,7⟩,⟨1,16,12,21,0⟩,⟨1,17,21,14,0⟩,⟨1,10,14,6,0⟩,⟨14,19,16,13,8⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨13,7,7,19,3⟩]

def row14485Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨12, [4, 10, 17, 21], 3⟩,
    .sector ⟨12, [17, 21, 4, 10], 1⟩,
    .sector ⟨16, [11, 13, 18, 6], 2⟩,
    .fan ⟨12,4,10,17⟩]

def tree14485 : CoherenceTree 12 := .box (.close 11 0x983292319230321021a89285a862a281a87121802130)

set_option maxHeartbeats 2000000 in
theorem tree14485_checked : tree14485.withAngles (PackedGram.pattern row14485Code.edges)
    (row14485Orientation : OrientationData 12).signs row14485Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case14485 : FaceCase 12 Order12.bounds tab12 where
  index := 14485
  code := row14485Code
  orientation := row14485Orientation
  cuts := row14485Cuts
  tree := tree14485
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14485_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
