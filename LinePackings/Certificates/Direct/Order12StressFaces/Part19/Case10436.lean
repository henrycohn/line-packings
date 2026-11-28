module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 10436

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row10436Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,ckHl,cIJ,dJFL,dLGe,eGHk,ejf,fHI",12,0xa100101400a100214021000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x52483,0x8b2694,0x4ea93,0x59ea3,0x7ca8a4,0xacdcb4,0x3aeb3]⟩

def row10436Orientation : OrientationData 12 := .unsigned

def row10436Cuts : List (AngleCut 12) := [.sector ⟨10, [20, 15, 22, 4], 2⟩,
    .sector ⟨14, [19, 11, 23, 6], 2⟩,
    .sector ⟨16, [23, 13, 8, 6], 2⟩]

def tree10436 : CoherenceTree 12 := .box (.close 3 0xa9b4b9a4ba94)

set_option maxHeartbeats 2000000 in
theorem tree10436_checked : tree10436.withAngles (PackedGram.pattern row10436Code.edges)
    (row10436Orientation : OrientationData 12).signs row10436Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10436 : FaceCase 12 Order12.bounds tab12 where
  index := 10436
  code := row10436Code
  orientation := row10436Orientation
  cuts := row10436Cuts
  tree := tree10436
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
