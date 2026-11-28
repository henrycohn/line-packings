module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23794

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23794Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfIJK,cKL,dLG,dGk,ejGH,eHI",12,0xa0401284002040204000410401404145,[0x228404,0xd0bb8806,0x8c03,0x1c613,0x1aca14,0xafb44e16,0x8a48c25,0x14c8d9026,0x79d5235,0x137835636,0x31443,0x755844,0x2da53,0x6d1e54,0x936064,0x8b2674,0xb3e884,0xabae94,0x566c3,0x4a8d3]⟩

def row23794Orientation : OrientationData 12 := .unsigned

def row23794Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 21], 3⟩,
    .sector ⟨12, [10, 17, 19, 21, 4], 2⟩,
    .sector ⟨12, [10, 17, 19, 21, 4], 3⟩,
    .sector ⟨20, [18, 13, 15, 8], 2⟩]

def tree23794 : CoherenceTree 12 := .box (.split 7 0x9072509797a57095759297a57592 0 5 (146004588852839) (.close 4 0x5093509290529520) (.close 4 0x5290509290529520))

set_option maxHeartbeats 2000000 in
theorem tree23794_checked : tree23794.withAngles (PackedGram.pattern row23794Code.edges)
    (row23794Orientation : OrientationData 12).signs row23794Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23794 : FaceCase 12 Order12.bounds tab12 where
  index := 23794
  code := row23794Code
  orientation := row23794Orientation
  cuts := row23794Cuts
  tree := tree23794
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23794_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
