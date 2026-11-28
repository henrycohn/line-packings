module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26077

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26077Code : RotationCode := ⟨"12 bcd,adef,agh,ahijb,bjk,bkl,clJ,cKid,dhL,dLGe,eHf,fIJg",12,0x285000214002140404001400400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d54cd846,0x1b2451e56,0x41c63,0x95e064,0x3e273,0x8da674,0x168be8a5,0x15742eb5,0x4ecc3,0x5e4d3]⟩

def row26077Orientation : OrientationData 12 := .signed 0x13362c00000000000000000000000000000000000000000000000000000000000044891c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,18,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,20,2⟩,⟨16,14,15,17,7⟩,⟨16,15,17,22,7⟩,⟨10,8,19,9,3⟩,⟨10,9,9,21,3⟩,⟨10,17,21,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,18,2⟩,⟨11,5,5,15,1⟩,⟨11,19,18,13,5⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩]

def row26077Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨14, [4, 21, 16, 6], 2⟩,
    .sector ⟨18, [13, 8, 6, 23], 1⟩,
    .sector ⟨20, [8, 15, 10], 1⟩,
    .sector ⟨22, [10, 17, 19, 12], 2⟩,
    .sector ⟨22, [17, 19, 12, 10], 2⟩]

def tree26077 : CoherenceTree 12 := .split (206743370393976) (.box (.close 6 0x649064806082827184902180)) (.box (.close 15 0x109591646182649064802180619484906480608260728471827184902180))

set_option maxHeartbeats 2000000 in
theorem tree26077_checked : tree26077.withAngles (PackedGram.pattern row26077Code.edges)
    (row26077Orientation : OrientationData 12).signs row26077Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26077 : FaceCase 12 Order12.bounds tab12 where
  index := 26077
  code := row26077Code
  orientation := row26077Orientation
  cuts := row26077Cuts
  tree := tree26077
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26077_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
