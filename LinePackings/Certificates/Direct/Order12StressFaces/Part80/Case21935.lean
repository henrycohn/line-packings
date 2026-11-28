module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 21935

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21935Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bGHk,blc,cJE,cEi,dhKj,diLG,eIl,fkJ",12,0x601000804012040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x4a063,0x46673,0xa45e84,0x742a94,0x95eb04,0xa5a714]⟩

def row21935Orientation : OrientationData 12 := .unsigned

def row21935Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨8, [2, 13, 15, 20], 2⟩,
    .sector ⟨16, [6, 14, 21, 18], 1⟩,
    .sector ⟨16, [6, 14, 21, 18], 2⟩,
    .sector ⟨16, [14, 21, 18, 6], 1⟩,
    .sector ⟨18, [6, 16, 23, 13], 2⟩]

def tree21935 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0xa375a5b37351)) (.box (.split 1 0x7351 5 10 (147195385662714) (.close 13 0x73ba73a5a375a5b375a3a573b75353717351b7a375a3a753a5b3) (.close 3 0x53baa3b5a5b3)))

set_option maxHeartbeats 2000000 in
theorem tree21935_checked : tree21935.withAngles (PackedGram.pattern row21935Code.edges)
    (row21935Orientation : OrientationData 12).signs row21935Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21935 : FaceCase 12 Order12.bounds tab12 where
  index := 21935
  code := row21935Code
  orientation := row21935Orientation
  cuts := row21935Cuts
  tree := tree21935
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21935_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
