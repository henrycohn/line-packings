module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 14466

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row14466Code : RotationCode := ⟨"12 bcd,ade,afg,ahijb,bjkl,clI,cJK,dKi,dhFj,diGe,eGHl,ekf",12,0x401400284012140484001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x448c24,0x3cd234,0xc9c5445,0xb849a55,0x41c63,0x4a063,0x3e273,0x46673,0xa36484,0x5a883,0x9b2a94,0x56e93,0x117d2ca5,0x17aba0b5]⟩

def row14466Orientation : OrientationData 12 := .signed 0x4184700000000000000000408010000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,18,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,18,2⟩,⟨6,14,18,8,2⟩,⟨18,5,20,15,1⟩,⟨18,12,15,17,7⟩,⟨8,13,17,19,4⟩,⟨8,16,19,12,4⟩,⟨1,19,21,14,0⟩,⟨1,10,14,6,0⟩,⟨11,9,16,18,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨13,7,7,19,3⟩,⟨16,17,9,21,12⟩]

def row14466Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 3⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .sector ⟨20, [8, 13, 15, 22], 2⟩,
    .fan ⟨16,18,6,14⟩]

def tree14466 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x304143974387)) (.split (208221114021707) (.box (.close 3 0x304143974387)) (.box (.close 5 0x30414397438784904081)))

set_option maxHeartbeats 2000000 in
theorem tree14466_checked : tree14466.withAngles (PackedGram.pattern row14466Code.edges)
    (row14466Orientation : OrientationData 12).signs row14466Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case14466 : FaceCase 12 Order12.bounds tab12 where
  index := 14466
  code := row14466Code
  orientation := row14466Orientation
  cuts := row14466Cuts
  tree := tree14466
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14466_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
