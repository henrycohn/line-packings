module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23105

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23105Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blgc,cfJ,cJK,dLj,diGHe,eHl,fkI",12,0x48100020401a140004000410401404145,[0x228404,0x1a17ab8807,0x8c03,0x1c613,0x1aca14,0x15f4b44e17,0x448c24,0xab51025,0x3cd234,0x9add635,0x31443,0x74d844,0x2da53,0x6c9e54,0x4a063,0x46673,0xa3e484,0x9baa94,0xc9c6ca5,0x17849ab5]⟩

def row23105Orientation : OrientationData 12 := .unsigned

def row23105Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨18, [6, 16, 13, 15, 8], 2⟩]

def tree23105 : CoherenceTree 12 := .box (.close 2 0x10636310)

set_option maxHeartbeats 2000000 in
theorem tree23105_checked : tree23105.withAngles (PackedGram.pattern row23105Code.edges)
    (row23105Orientation : OrientationData 12).signs row23105Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23105 : FaceCase 12 Order12.bounds tab12 where
  index := 23105
  code := row23105Code
  orientation := row23105Orientation
  cuts := row23105Cuts
  tree := tree23105
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
