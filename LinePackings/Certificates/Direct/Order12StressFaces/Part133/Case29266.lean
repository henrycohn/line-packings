module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29266

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29266Code : RotationCode := ⟨"12 bcd,adef,aghi,aijeb,bdkf,belg,cfJ,cKL,cLd,dGk,ejH,fHI",12,0xa1001204002040005000410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0xeacd845,0x85dc44,0xd951e55,0x7da254,0x24d5de066,0x452464,0x9d5274,0x236532676,0xab3e885,0x1575d695]⟩

def row29266Orientation : OrientationData 12 := .unsigned

def row29266Cuts : List (AngleCut 12) := [.sector ⟨4, [12, 14, 16, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 8, 22, 12], 3⟩,
    .sector ⟨10, [8, 22, 12, 2], 2⟩,
    .sector ⟨18, [6, 13, 20], 1⟩]

def tree29266 : CoherenceTree 12 := .box (.close 2 0x81646183)

set_option maxHeartbeats 2000000 in
theorem tree29266_checked : tree29266.withAngles (PackedGram.pattern row29266Code.edges)
    (row29266Orientation : OrientationData 12).signs row29266Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29266 : FaceCase 12 Order12.bounds tab12 where
  index := 29266
  code := row29266Code
  orientation := row29266Orientation
  cuts := row29266Cuts
  tree := tree29266
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
