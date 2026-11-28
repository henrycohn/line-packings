module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 7757

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row7757Code : RotationCode := ⟨"12 bcd,ade,afg,aghib,bjkl,clI,cKhd,dgLi,dhFj,eik,ejG,eHf",12,0x21401084010100484041001401004145,[0x8ab20406,0x330804,0x8c03,0x1c613,0x69baca16,0x2b4e14,0x8940c25,0x78cd235,0x1959c5446,0x170951a56,0x39863,0x41c63,0x35e73,0x3e273,0x52483,0x167b6885,0x4ea93,0x1563ae95,0x8beca4,0xbba0b4]⟩

def row7757Orientation : OrientationData 12 := .signed 0x44600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,18,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,14,18,8,2⟩,⟨15,12,13,15,7⟩,⟨18,13,15,17,7⟩,⟨8,7,17,19,3⟩,⟨8,16,19,21,4⟩,⟨8,17,21,12,4⟩,⟨1,10,12,6,0⟩,⟨11,19,14,16,6⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩]

def row7757Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨12, [4, 21, 14, 6], 1⟩,
    .sector ⟨12, [4, 21, 14, 6], 2⟩,
    .sector ⟨12, [21, 14, 6, 4], 1⟩,
    .sector ⟨18, [16, 20, 8], 1⟩,
    .fan ⟨14,16,6,12⟩]

def tree7757 : CoherenceTree 12 := .box (.close 11 0x7231327071207210321021a6a27172612170a786a861)

set_option maxHeartbeats 2000000 in
theorem tree7757_checked : tree7757.withAngles (PackedGram.pattern row7757Code.edges)
    (row7757Orientation : OrientationData 12).signs row7757Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case7757 : FaceCase 12 Order12.bounds tab12 where
  index := 7757
  code := row7757Code
  orientation := row7757Orientation
  cuts := row7757Cuts
  tree := tree7757
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7757_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
