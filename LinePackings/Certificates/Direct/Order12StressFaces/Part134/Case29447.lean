module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29447

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29447Code : RotationCode := ⟨"12 bcd,adef,aghi,ajeb,bdH,bIk,ckJh,cgEi,chFl,dlG,fLg,iKj",12,0x940000050002040481048400400444145,[0x8ca28406,0xd2b40806,0x8c03,0x1c613,0x6bab4a16,0xb1bcce16,0x20c23,0xa8bd025,0x1d233,0x9741635,0x39843,0x41c43,0x35e53,0x3e253,0x87b6465,0x13639275,0xa5e2a4,0x85aab4,0x9de8c4,0xada4d4]⟩

def row29447Orientation : OrientationData 12 := .signed 0x4069080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841540204508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,18,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨7,13,15,17,2⟩,⟨16,5,17,23,1⟩,⟨18,15,19,12,7⟩,⟨10,11,14,4,12⟩,⟨1,17,16,22,0⟩,⟨1,19,22,18,0⟩,⟨14,12,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,9,3⟩,⟨15,9,9,14,3⟩]

def row29447Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨6, [0, 18, 8, 2], 1⟩,
    .sector ⟨6, [18, 8, 2, 0], 1⟩,
    .sector ⟨6, [18, 8, 2, 0], 2⟩,
    .sector ⟨12, [4, 20, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 16], 2⟩,
    .sector ⟨16, [4, 14, 11, 22], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree29447 : CoherenceTree 12 := .split (206743370393976) (.box (.split 1 0x5042 1 2 (96914112117553) (.close 5 0x92309042324194212140) (.close 1 0x5210))) (.box (.split 1 0x2150 1 2 (92942171597226) (.close 7 0x9230904292309042324194212140) (.close 9 0x504254325231423153215021214021303210)))

set_option maxHeartbeats 2000000 in
theorem tree29447_checked : tree29447.withAngles (PackedGram.pattern row29447Code.edges)
    (row29447Orientation : OrientationData 12).signs row29447Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29447 : FaceCase 12 Order12.bounds tab12 where
  index := 29447
  code := row29447Code
  orientation := row29447Orientation
  cuts := row29447Cuts
  tree := tree29447
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
