module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27062

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27062Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdjGk,bkl,clEh,cgKi,dhj,eiL,eHf,fJg",12,0x205000214010100404040408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x39843,0x35e53,0x44a064,0x8cd274,0xa3da84,0x6de484,0x9d9894,0x63aa94,0x2d38be8a6,0x2ae84aeb6]⟩

def row27062Orientation : OrientationData 12 := .signed 0x4046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,16,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,20,2⟩,⟨18,5,15,17,1⟩,⟨18,13,17,19,7⟩,⟨16,17,9,12,14⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,15,8,13,15⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨13,8,7,9,3⟩,⟨17,9,9,21,3⟩]

def row27062Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨8, [2, 6, 18, 13, 20], 3⟩,
    .sector ⟨8, [2, 6, 18, 13, 20], 4⟩,
    .sector ⟨8, [6, 18, 13, 20, 2], 2⟩,
    .sector ⟨12, [4, 22, 9, 14], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 2⟩]

def tree27062 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x612021a46031)) (.box (.close 3 0x612021a46031))

set_option maxHeartbeats 2000000 in
theorem tree27062_checked : tree27062.withAngles (PackedGram.pattern row27062Code.edges)
    (row27062Orientation : OrientationData 12).signs row27062Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27062 : FaceCase 12 Order12.bounds tab12 where
  index := 27062
  code := row27062Code
  orientation := row27062Orientation
  cuts := row27062Cuts
  tree := tree27062
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27062_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
