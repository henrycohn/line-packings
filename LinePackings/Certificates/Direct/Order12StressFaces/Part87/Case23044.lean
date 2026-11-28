module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23044

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23044Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,cJK,cKi,dhLj,diLGe,eGH,fIJ",12,0x281000284012140404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2ad17d1027,0x3cd234,0x26ae85d637,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x4a063,0x46673,0xa36484,0x9b2a94,0x4af03,0x5a713]⟩

def row23044Orientation : OrientationData 12 := .unsigned

def row23044Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨18, [6, 16, 23, 13, 8], 3⟩,
    .sector ⟨18, [16, 23, 13, 8, 6], 2⟩,
    .sector ⟨18, [16, 23, 13, 8, 6], 3⟩,
    .sector ⟨18, [13, 8, 6, 16, 23], 1⟩]

def tree23044 : CoherenceTree 12 := .box (.close 6 0x613063106094618490646490)

set_option maxHeartbeats 2000000 in
theorem tree23044_checked : tree23044.withAngles (PackedGram.pattern row23044Code.edges)
    (row23044Orientation : OrientationData 12).signs row23044Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23044 : FaceCase 12 Order12.bounds tab12 where
  index := 23044
  code := row23044Code
  orientation := row23044Orientation
  cuts := row23044Cuts
  tree := tree23044
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23044_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
