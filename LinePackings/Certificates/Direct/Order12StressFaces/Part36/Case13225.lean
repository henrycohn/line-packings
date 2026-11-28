module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 13225

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row13225Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cIK,dKL,dFGj,eik,ejGHl,ekHf",12,0x421401284010100284001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105ddc65,0xfb2a275,0x52483,0x5a883,0x4ea93,0x56e93,0xace2c4,0x84a8d4,0x5eae3,0x52cf3]⟩

def row13225Orientation : OrientationData 12 := .unsigned

def row13225Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨16, [6, 11, 13, 18], 2⟩,
    .sector ⟨20, [8, 18, 13, 15, 22], 2⟩,
    .sector ⟨20, [18, 13, 15, 22, 8], 2⟩,
    .sector ⟨20, [13, 15, 22, 8, 18], 1⟩,
    .sector ⟨20, [13, 15, 22, 8, 18], 2⟩,
    .fan ⟨20,22,8,18⟩,
    .fan ⟨22,8,20,15⟩]

def tree13225 : CoherenceTree 12 := .box (.close 6 0x61b461a4b194917461746173)

set_option maxHeartbeats 2000000 in
theorem tree13225_checked : tree13225.withAngles (PackedGram.pattern row13225Code.edges)
    (row13225Orientation : OrientationData 12).signs row13225Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case13225 : FaceCase 12 Order12.bounds tab12 where
  index := 13225
  code := row13225Code
  orientation := row13225Orientation
  cuts := row13225Cuts
  tree := tree13225
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
