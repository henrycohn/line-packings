module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22843

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22843Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJh,cgEK,dKL,dGe,eHI,fIg",12,0x85000a04002140004048400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x39843,0x5dda54,0x35e53,0x126de065,0x11b32675,0x51e83,0x7b6484,0x9b1c94,0x3aa93]⟩

def row22843Orientation : OrientationData 12 := .unsigned

def row22843Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 21], 2⟩]

def tree22843 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x42909240)) (.box (.close 4 0x4092904242909240))

set_option maxHeartbeats 2000000 in
theorem tree22843_checked : tree22843.withAngles (PackedGram.pattern row22843Code.edges)
    (row22843Orientation : OrientationData 12).signs row22843Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22843 : FaceCase 12 Order12.bounds tab12 where
  index := 22843
  code := row22843Code
  orientation := row22843Orientation
  cuts := row22843Cuts
  tree := tree22843
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22843_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
