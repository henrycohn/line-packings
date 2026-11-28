module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22822

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22822Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,cJh,cgEK,dKL,dLGe,eHI,fIJ",12,0x281000a04002140004048400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x95e064,0x8da674,0x51e83,0x7b6484,0x9b1c94,0x3aa93]⟩

def row22822Orientation : OrientationData 12 := .signed 0x1ed948000000000000000000000000000000000000001b24480000008c9ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043db2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,17,1⟩,⟨7,15,17,22,2⟩,⟨10,18,19,12,4⟩,⟨10,11,12,4,10⟩,⟨1,19,14,21,0⟩,⟨1,9,21,16,0⟩,⟨1,14,16,6,0⟩,⟨6,17,18,8,2⟩,⟨5,3,1,7,3⟩,⟨5,13,15,5,1⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨9,12,11,23,3⟩]

def row22822Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨8, [18, 15, 20, 2], 2⟩,
    .sector ⟨12, [4, 19, 14], 1⟩,
    .sector ⟨14, [4, 12, 9, 21], 2⟩,
    .sector ⟨14, [4, 12, 9, 21], 3⟩,
    .sector ⟨14, [12, 9, 21, 4], 1⟩,
    .sector ⟨14, [12, 9, 21, 4], 2⟩,
    .sector ⟨16, [6, 21, 23], 1⟩]

def tree22822 : CoherenceTree 12 := .box (.split 1 0xa093 0 10 (869903929989) (.split 0 0x0 4 6 (-145480673884387) (.close 6 0xa640a0964096609490646490) (.close 3 0x729697646490)) (.close 14 0x4290924092a640964076706264a0a26060a990a670a6a096a690a960))

set_option maxHeartbeats 2000000 in
theorem tree22822_checked : tree22822.withAngles (PackedGram.pattern row22822Code.edges)
    (row22822Orientation : OrientationData 12).signs row22822Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22822 : FaceCase 12 Order12.bounds tab12 where
  index := 22822
  code := row22822Code
  orientation := row22822Orientation
  cuts := row22822Cuts
  tree := tree22822
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22822_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
