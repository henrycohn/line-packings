module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 14813

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row14813Code : RotationCode := ⟨"12 bcd,ade,afg,ahijb,bkl,cIJK,cKLh,dgL,dLF,dFk,ejFG,eGHI",12,0xa84010a4000840084041000401004145,[0x1151b20407,0x6730805,0x8c03,0x1c613,0xd3782ca17,0x56bce15,0x8a48c25,0x79d5235,0x655444,0x5d1a54,0x85dc64,0x92e064,0x7da274,0x8aa674,0xb36884,0xab2e94,0x566a3,0x4a8b3,0x3aec3,0x59ed3]⟩

def row14813Orientation : OrientationData 12 := .unsigned

def row14813Cuts : List (AngleCut 12) := [.sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨10, [4, 17, 19, 21], 2⟩,
    .sector ⟨10, [17, 19, 21, 4], 1⟩,
    .sector ⟨20, [18, 11, 13, 8], 2⟩,
    .sector ⟨22, [13, 15, 17, 8], 2⟩]

def tree14813 : CoherenceTree 12 := .box (.split 0 0x0 0 6 (146336545161968) (.close 2 0x80966092) (.close 5 0x62909260962060929062))

set_option maxHeartbeats 2000000 in
theorem tree14813_checked : tree14813.withAngles (PackedGram.pattern row14813Code.edges)
    (row14813Orientation : OrientationData 12).signs row14813Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case14813 : FaceCase 12 Order12.bounds tab12 where
  index := 14813
  code := row14813Code
  orientation := row14813Orientation
  cuts := row14813Cuts
  tree := tree14813
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14813_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
