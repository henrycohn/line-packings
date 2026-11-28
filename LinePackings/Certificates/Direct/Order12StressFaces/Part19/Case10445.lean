module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 10445

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row10445Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,ckHl,clIJ,dJF,dLGe,eGHk,ejf,fIg",12,0x8500101400a100214021000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0x659444,0x5dda54,0x10badc65,0xf55a275,0x936084,0x52483,0x8b2694,0x4ea93,0x7ca8a4,0xacdcb4,0x46cc3,0x5e0d3]⟩

def row10445Orientation : OrientationData 12 := .unsigned

def row10445Cuts : List (AngleCut 12) := [.sector ⟨10, [20, 15, 22, 4], 2⟩,
    .sector ⟨12, [22, 17, 19, 4], 2⟩,
    .sector ⟨16, [23, 13, 8, 6], 2⟩]

def tree10445 : CoherenceTree 12 := .box (.close 2 0x94baba94)

set_option maxHeartbeats 2000000 in
theorem tree10445_checked : tree10445.withAngles (PackedGram.pattern row10445Code.edges)
    (row10445Orientation : OrientationData 12).signs row10445Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10445 : FaceCase 12 Order12.bounds tab12 where
  index := 10445
  code := row10445Code
  orientation := row10445Orientation
  cuts := row10445Cuts
  tree := tree10445
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10445_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
