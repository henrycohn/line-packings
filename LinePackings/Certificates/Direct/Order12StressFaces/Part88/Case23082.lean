module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23082

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23082Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJh,cgJK,dKL,dGHe,eHI,fIg",12,0x85000a0400a140004040400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x39843,0x5dda54,0x35e53,0x126de065,0x11b32675,0xa3e484,0x9baa94,0x3a6c3,0x49ed3]⟩

def row23082Orientation : OrientationData 12 := .signed 0x133882000001700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,17,1⟩,⟨7,15,17,22,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,21,0⟩,⟨1,9,21,16,0⟩,⟨1,14,16,6,0⟩,⟨16,19,18,15,8⟩,⟨5,3,1,7,3⟩,⟨5,13,15,5,1⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨15,18,19,12,7⟩,⟨9,12,11,23,3⟩]

def row23082Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨18, [6, 13, 15, 8], 2⟩,
    .fan ⟨14,4,12,19⟩]

def tree23082 : CoherenceTree 12 := .split (206743370393976) (.box (.close 20 0x90212190213032102193907291327032327091302130917390727032327071307320709270327096)) (.split (208221114021707) (.box (.close 18 0x321032972193913232709170713021307320215370929072703232707096609270323270)) (.box (.close 15 0x312032977320329721939173327071307320709270323270709660927032)))

set_option maxHeartbeats 2000000 in
theorem tree23082_checked : tree23082.withAngles (PackedGram.pattern row23082Code.edges)
    (row23082Orientation : OrientationData 12).signs row23082Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23082 : FaceCase 12 Order12.bounds tab12 where
  index := 23082
  code := row23082Code
  orientation := row23082Orientation
  cuts := row23082Cuts
  tree := tree23082
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23082_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
