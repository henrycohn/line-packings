module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 12439

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row12439Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,clIK,dKF,dLGj,eik,ejGH,fIg",12,0x85001284010100204021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x659444,0x5dda54,0x10badc65,0xf55a275,0x52483,0x53e884,0xab9694,0x4ea93,0xace2c4,0x46cc3,0x5e0d3,0x84a8d4]⟩

def row12439Orientation : OrientationData 12 := .unsigned

def row12439Cuts : List (AngleCut 12) := [.sector ⟨10, [8, 15, 22, 4], 2⟩,
    .sector ⟨12, [22, 17, 21, 4], 2⟩,
    .sector ⟨16, [23, 13, 18, 6], 2⟩]

def tree12439 : CoherenceTree 12 := .box (.close 3 0xa9b4b9a4ba94)

set_option maxHeartbeats 2000000 in
theorem tree12439_checked : tree12439.withAngles (PackedGram.pattern row12439Code.edges)
    (row12439Orientation : OrientationData 12).signs row12439Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case12439 : FaceCase 12 Order12.bounds tab12 where
  index := 12439
  code := row12439Code
  orientation := row12439Orientation
  cuts := row12439Cuts
  tree := tree12439
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
