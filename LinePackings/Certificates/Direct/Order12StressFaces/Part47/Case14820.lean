module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 14820

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row14820Code : RotationCode := ⟨"12 bcd,ade,afg,ahijb,bkl,cIJK,cKLh,dgi,dhLF,dFk,ejFG,eGI",12,0x884010a4000840484041000401004145,[0x1151b20407,0x6730805,0x8c03,0x1c613,0xd3782ca17,0x56bce15,0x8a48c25,0x79d5235,0x655444,0x5d1a54,0x41c63,0x92e064,0x3e273,0x8aa674,0xb36884,0xab2e94,0x566a3,0x4a8b3,0x742ec4,0xb45ed4]⟩

def row14820Orientation : OrientationData 12 := .unsigned

def row14820Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨12, [21, 23, 14, 4], 2⟩,
    .sector ⟨16, [14, 23, 11, 6], 2⟩]

def tree14820 : CoherenceTree 12 := .box (.close 2 0x95a7a795)

set_option maxHeartbeats 2000000 in
theorem tree14820_checked : tree14820.withAngles (PackedGram.pattern row14820Code.edges)
    (row14820Orientation : OrientationData 12).signs row14820Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case14820 : FaceCase 12 Order12.bounds tab12 where
  index := 14820
  code := row14820Code
  orientation := row14820Orientation
  cuts := row14820Cuts
  tree := tree14820
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14820_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
