module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22937

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22937Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cfIJl,clK,dKG,dGLe,eHI,gJh",12,0x214000a04002140204000410401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x14c8d1026,0x3cd234,0x135835636,0x31443,0x759844,0x2da53,0x6dde54,0x936064,0x8b2674,0x147de485,0x13b3aa95,0x5a6c3,0x4aed3]⟩

def row22937Orientation : OrientationData 12 := .unsigned

def row22937Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 22], 3⟩,
    .sector ⟨12, [10, 17, 19, 22, 4], 2⟩,
    .sector ⟨12, [10, 17, 19, 22, 4], 3⟩,
    .sector ⟨22, [19, 14, 12], 1⟩]

def tree22937 : CoherenceTree 12 := .box (.split 8 0x9072509797b57095759297b5759297b5 0 5 (146004588852839) (.close 4 0x5093509290529520) (.close 4 0x5290509290529520))

set_option maxHeartbeats 2000000 in
theorem tree22937_checked : tree22937.withAngles (PackedGram.pattern row22937Code.edges)
    (row22937Orientation : OrientationData 12).signs row22937Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22937 : FaceCase 12 Order12.bounds tab12 where
  index := 22937
  code := row22937Code
  orientation := row22937Orientation
  cuts := row22937Cuts
  tree := tree22937
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22937_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
