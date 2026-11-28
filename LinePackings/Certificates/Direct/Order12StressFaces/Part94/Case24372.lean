module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 24372

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row24372Code : RotationCode := ⟨"12 bcd,adef,afgh,aijeb,bdjk,blc,cJK,cKi,dhL,dLGe,eGH,fIJ",12,0x281000284002140404000400401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x2ad17d1027,0x1d233,0x26ae85d637,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x95e064,0x22463,0x4d273,0x8da674,0xa36484,0x9b2a94]⟩

def row24372Orientation : OrientationData 12 := .unsigned

def row24372Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨10, [2, 22, 4], 1⟩,
    .sector ⟨18, [23, 13, 8, 6], 1⟩,
    .sector ⟨18, [23, 13, 8, 6], 2⟩,
    .sector ⟨18, [13, 8, 6, 23], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩]

def tree24372 : CoherenceTree 12 := .box (.split 5 0x609464b0b0849043b091 4 6 (-140916854553250) (.close 2 0x90646490) (.close 3 0xb0646490b640))

set_option maxHeartbeats 2000000 in
theorem tree24372_checked : tree24372.withAngles (PackedGram.pattern row24372Code.edges)
    (row24372Orientation : OrientationData 12).signs row24372Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case24372 : FaceCase 12 Order12.bounds tab12 where
  index := 24372
  code := row24372Code
  orientation := row24372Orientation
  cuts := row24372Cuts
  tree := tree24372
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
