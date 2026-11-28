module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 11106

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row11106Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGk,ckI,cJEl,dlKi,dhFj,eiG,eLHf,gKh",12,0x814000214012100484001008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa5da84,0x36483,0x4d893,0x65aa94,0x8be8a4,0xaba0b4,0x56ce3,0x5e8f3]⟩

def row11106Orientation : OrientationData 12 := .unsigned

def row11106Cuts : List (AngleCut 12) := [.sector ⟨8, [18, 13, 20, 2], 2⟩,
    .sector ⟨12, [19, 9, 22, 4], 2⟩,
    .sector ⟨16, [14, 11, 18, 6], 2⟩]

def tree11106 : CoherenceTree 12 := .box (.close 2 0xba9797ba)

set_option maxHeartbeats 2000000 in
theorem tree11106_checked : tree11106.withAngles (PackedGram.pattern row11106Code.edges)
    (row11106Orientation : OrientationData 12).signs row11106Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11106 : FaceCase 12 Order12.bounds tab12 where
  index := 11106
  code := row11106Code
  orientation := row11106Orientation
  cuts := row11106Cuts
  tree := tree11106
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
