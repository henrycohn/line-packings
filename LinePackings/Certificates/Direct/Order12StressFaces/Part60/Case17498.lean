module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 17498

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row17498Code : RotationCode := ⟨"12 bcd,ade,afgh,aijb,bklf,ceg,cfIJ,cJKL,dLG,dGHk,ejH,eHI",12,0xa040120400a040204000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0x74d844,0x2da53,0x6c9e54,0x936064,0x8b2674,0xb3e884,0xa646c85,0x17835695,0xabae94,0x566e3,0x4a8f3]⟩

def row17498Orientation : OrientationData 12 := .unsigned

def row17498Cuts : List (AngleCut 12) := [.sector ⟨8, [20, 22, 10, 2], 2⟩,
    .sector ⟨14, [4, 19, 21, 23], 2⟩,
    .sector ⟨18, [13, 15, 20, 6], 2⟩]

def tree17498 : CoherenceTree 12 := .box (.close 2 0x62a5a562)

set_option maxHeartbeats 2000000 in
theorem tree17498_checked : tree17498.withAngles (PackedGram.pattern row17498Code.edges)
    (row17498Orientation : OrientationData 12).signs row17498Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case17498 : FaceCase 12 Order12.bounds tab12 where
  index := 17498
  code := row17498Code
  orientation := row17498Orientation
  cuts := row17498Cuts
  tree := tree17498
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17498_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
