module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30382

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30382Code : RotationCode := ⟨"12 bcd,aef,afg,ahij,bjk,bkHIc,cJl,dlFi,dhFj,diGe,eLf,gKh",12,0x814000014012140484021000401404045,[0x228404,0xceb30806,0x2448c05,0x79a4615,0x1aca14,0xadbbce16,0x551024,0x4d5634,0xc9c5445,0xb849a55,0x41c63,0x4a063,0x3e273,0x46673,0x14bb6485,0x1365aa95,0x45ea3,0x7de8a4,0xad9cb4,0x3a0b3]⟩

def row30382Orientation : OrientationData 12 := .signed 0xa490f0000000000000000000000000000000000000000000000000000000000000000000000007d1520000000000000000000000000000000000000000000000000000000000000000000000000000044aa1c000000000000000028811c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186708730820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,18,0⟩,⟨2,14,18,8,0⟩,⟨6,17,20,10,2⟩,⟨8,16,10,17,4⟩,⟨8,13,17,19,4⟩,⟨8,15,19,12,4⟩,⟨1,18,22,14,0⟩,⟨1,10,14,6,0⟩,⟨11,9,16,18,5⟩,⟨14,5,13,23,1⟩,⟨16,12,15,17,7⟩,⟨13,3,7,19,1⟩,⟨15,7,9,21,3⟩,⟨18,19,11,14,16⟩,⟨9,4,11,5,1⟩]

def row30382Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨8, [18, 20, 2], 1⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 1⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 2⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 3⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 4⟩,
    .sector ⟨10, [20, 15, 17, 4, 2], 1⟩,
    .sector ⟨10, [20, 15, 17, 4, 2], 2⟩,
    .sector ⟨10, [20, 15, 17, 4, 2], 3⟩,
    .sector ⟨10, [15, 17, 4, 2, 20], 2⟩,
    .sector ⟨10, [17, 4, 2, 20, 15], 1⟩,
    .sector ⟨12, [4, 19, 22], 1⟩,
    .sector ⟨16, [11, 18, 6, 14], 1⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .sector ⟨22, [12, 21, 14], 2⟩,
    .fan ⟨16,6,14,11⟩,
    .fan ⟨16,18,6,14⟩]

def tree30382 : CoherenceTree 12 := .split (206743370393976) (.box (.close 10 0xa321213031203210a38531852185a37581a4a184)) (.box (.close 15 0x952192767695219591a492539172327671a5a975a1849583957365739273))

set_option maxHeartbeats 2000000 in
theorem tree30382_checked : tree30382.withAngles (PackedGram.pattern row30382Code.edges)
    (row30382Orientation : OrientationData 12).signs row30382Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30382 : FaceCase 12 Order12.bounds tab12 where
  index := 30382
  code := row30382Code
  orientation := row30382Orientation
  cuts := row30382Cuts
  tree := tree30382
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
