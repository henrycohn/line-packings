module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26288

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26288Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGH,bjk,clE,cEJ,dJKL,fHIk,fjIl,gkI",12,0x484001810028400004008408400444145,[0x1196a28407,0xd09b8806,0x8c03,0x1c613,0xd75bb4a17,0xaf944e16,0x20c23,0xa93d025,0x1d233,0x974d635,0x725844,0x6a1e54,0x86de065,0x11b31275,0x524a3,0x4eab3,0x56703,0x5eb03,0x4a913,0x52d13]⟩

def row26288Orientation : OrientationData 12 := .signed 0x21370800000000000000000d098800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,19,20,22,0⟩,⟨0,13,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,18,1⟩,⟨14,18,18,20,10⟩,⟨13,8,7,9,3⟩,⟨10,9,9,14,3⟩,⟨1,16,19,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨9,15,11,19,3⟩,⟨16,17,21,16,19⟩]

def row26288Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 13, 15, 2], 2⟩,
    .sector ⟨16, [6, 19, 21, 23], 1⟩,
    .sector ⟨16, [6, 19, 21, 23], 2⟩,
    .sector ⟨18, [10, 15, 17, 20], 1⟩,
    .sector ⟨18, [15, 17, 20, 10], 1⟩,
    .sector ⟨18, [15, 17, 20, 10], 2⟩,
    .sector ⟨20, [10, 18, 17, 22], 3⟩,
    .fan ⟨20,10,18,17⟩,
    .fan ⟨20,18,17,22⟩]

def tree26288 : CoherenceTree 12 := .split (206743370393976) (.box (.close 7 0x87958753739887a593a575a38753)) (.box (.close 6 0x739893b5b3858753b59875a3))

set_option maxHeartbeats 2000000 in
theorem tree26288_checked : tree26288.withAngles (PackedGram.pattern row26288Code.edges)
    (row26288Orientation : OrientationData 12).signs row26288Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26288 : FaceCase 12 Order12.bounds tab12 where
  index := 26288
  code := row26288Code
  orientation := row26288Orientation
  cuts := row26288Cuts
  tree := tree26288
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
