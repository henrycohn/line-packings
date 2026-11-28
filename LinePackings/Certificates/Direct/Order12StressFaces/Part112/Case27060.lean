module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27060

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27060Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdjGk,bkl,cJEh,cgKi,dhL,eLG,eHf,fIJ",12,0x281000214002100404040408400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x39843,0x35e53,0x895e065,0x11b4d275,0xa3da84,0x36483,0x4d893,0x63aa94,0x168be8a5,0x15742eb5]⟩

def row27060Orientation : OrientationData 12 := .signed 0x7308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,13,22,19,0⟩,⟨0,16,19,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,20,2⟩,⟨18,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨16,17,9,12,14⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,15,8,13,15⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]

def row27060Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 13, 20], 2⟩,
    .sector ⟨8, [2, 6, 18, 13, 20], 3⟩,
    .sector ⟨8, [6, 18, 13, 20, 2], 1⟩,
    .sector ⟨8, [6, 18, 13, 20, 2], 2⟩,
    .sector ⟨8, [6, 18, 13, 20, 2], 3⟩,
    .sector ⟨8, [18, 13, 20, 2, 6], 2⟩,
    .sector ⟨12, [4, 19, 9, 14], 2⟩,
    .sector ⟨12, [19, 9, 14, 4], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree27060 : CoherenceTree 12 := .box (.close 11 0xa04242a0a097a0727062a04390436072706290416031)

set_option maxHeartbeats 2000000 in
theorem tree27060_checked : tree27060.withAngles (PackedGram.pattern row27060Code.edges)
    (row27060Orientation : OrientationData 12).signs row27060Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27060 : FaceCase 12 Order12.bounds tab12 where
  index := 27060
  code := row27060Code
  orientation := row27060Orientation
  cuts := row27060Cuts
  tree := tree27060
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27060_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
