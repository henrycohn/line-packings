module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22964

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22964Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cflJ,cJK,dKL,dLGHe,eHI,gIJ",12,0x284000a0400a140004000410401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x29968d1027,0x3cd234,0x26b0bb5637,0x31443,0x74d844,0x2da53,0x6c9e54,0x95e064,0x8da674,0xa3e484,0x9baa94,0x4ecc3,0x5e4d3]⟩

def row22964Orientation : OrientationData 12 := .signed 0x6288b44a62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,17,1⟩,⟨7,15,17,22,2⟩,⟨7,18,22,12,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,21,0⟩,⟨1,9,21,16,0⟩,⟨1,14,16,6,0⟩,⟨16,13,18,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨9,12,11,13,3⟩,⟨9,19,13,23,3⟩]

def row22964Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨10, [2, 12, 4], 1⟩,
    .sector ⟨18, [6, 23, 13, 15, 8], 2⟩,
    .sector ⟨18, [13, 15, 8, 6, 23], 2⟩]

def tree22964 : CoherenceTree 12 := .box (.close 9 0x312032655362321032652165216061406130)

set_option maxHeartbeats 2000000 in
theorem tree22964_checked : tree22964.withAngles (PackedGram.pattern row22964Code.edges)
    (row22964Orientation : OrientationData 12).signs row22964Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22964 : FaceCase 12 Order12.bounds tab12 where
  index := 22964
  code := row22964Code
  orientation := row22964Orientation
  cuts := row22964Cuts
  tree := tree22964
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22964_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
