module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 12429

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row12429Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,cIK,dKFL,dLGj,eik,ejGH,fHI",12,0xa1001284010100204021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x52483,0x53e884,0xab9694,0x4ea93,0x59ea3,0x3aeb3,0xace2c4,0x84a8d4]⟩

def row12429Orientation : OrientationData 12 := .unsigned

def row12429Cuts : List (AngleCut 12) := [.sector ⟨10, [8, 15, 22, 4], 2⟩,
    .sector ⟨14, [21, 11, 23, 6], 2⟩,
    .sector ⟨16, [23, 13, 18, 6], 2⟩]

def tree12429 : CoherenceTree 12 := .box (.close 2 0xa4b9b9a4)

set_option maxHeartbeats 2000000 in
theorem tree12429_checked : tree12429.withAngles (PackedGram.pattern row12429Code.edges)
    (row12429Orientation : OrientationData 12).signs row12429Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case12429 : FaceCase 12 Order12.bounds tab12 where
  index := 12429
  code := row12429Code
  orientation := row12429Orientation
  cuts := row12429Cuts
  tree := tree12429
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
