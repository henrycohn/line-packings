module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 17476

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row17476Code : RotationCode := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIg,cfJ,cJKL,dLF,dGHk,ejH,eHI",12,0xa040120400a040084000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0x74d844,0x2da53,0x6c9e54,0x126ae065,0x11532675,0xb3e884,0x546c84,0xbc1694,0xabae94,0x566e3,0x4a8f3]⟩

def row17476Orientation : OrientationData 12 := .unsigned

def row17476Cuts : List (AngleCut 12) := [.sector ⟨8, [20, 22, 10, 2], 2⟩,
    .sector ⟨14, [4, 19, 21, 23], 2⟩,
    .sector ⟨18, [13, 15, 20, 6], 2⟩]

def tree17476 : CoherenceTree 12 := .box (.close 2 0x62a5a562)

set_option maxHeartbeats 2000000 in
theorem tree17476_checked : tree17476.withAngles (PackedGram.pattern row17476Code.edges)
    (row17476Orientation : OrientationData 12).signs row17476Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case17476 : FaceCase 12 Order12.bounds tab12 where
  index := 17476
  code := row17476Code
  orientation := row17476Orientation
  cuts := row17476Cuts
  tree := tree17476
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
