module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22845

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22845Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJh,cgEi,dhK,dGe,eIl,fkg",12,0x405000804002140404048400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0x39843,0x5dda54,0x35e53,0x24dbd6066,0x234b32676,0xa45e84,0x7b6484,0x9b1c94,0x742a94]⟩

def row22845Orientation : OrientationData 12 := .unsigned

def row22845Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 16], 2⟩]

def tree22845 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x42909240)) (.box (.close 4 0x4092904242909240))

set_option maxHeartbeats 2000000 in
theorem tree22845_checked : tree22845.withAngles (PackedGram.pattern row22845Code.edges)
    (row22845Orientation : OrientationData 12).signs row22845Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22845 : FaceCase 12 Order12.bounds tab12 where
  index := 22845
  code := row22845Code
  orientation := row22845Orientation
  cuts := row22845Cuts
  tree := tree22845
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22845_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
