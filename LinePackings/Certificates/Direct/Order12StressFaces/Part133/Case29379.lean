module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29379

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29379Code : RotationCode := ⟨"12 bcd,adef,aghi,aijkb,bkl,blg,cfJ,cJK,cLd,dGH,dHe,eIf",12,0x8140020500a040005000410400404145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x450c24,0x559024,0x3d5234,0x4dd634,0x74d844,0x2174d5c46,0x6c9e54,0x1f445a256,0x24d5de066,0xa3e464,0x236532676,0x9baa74]⟩

def row29379Orientation : OrientationData 12 := .signed 0x849af0000000000025033c000000000000000000000000000000000000000000000000000000000000000001349af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0cf00000000000000000000000000000000000000000000000000000000000000000000000000000406808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,22,2⟩,⟨16,17,7,19,10⟩,⟨16,5,17,7,1⟩,⟨10,11,14,4,9⟩,⟨1,14,16,6,0⟩,⟨6,15,6,20,2⟩,⟨13,12,15,5,8⟩,⟨17,8,7,21,3⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,9,9,23,3⟩]

def row29379Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨4, [12, 14, 16, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [16, 18, 20, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 20, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 20, 2, 0], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨6, [20, 2, 0, 16, 18], 1⟩,
    .sector ⟨10, [2, 22, 12], 2⟩,
    .sector ⟨18, [6, 13, 15], 1⟩]

def tree29379 : CoherenceTree 12 := .box (.close 16 0xa09890a7a981a890a970a0979083986380916398869381939183908398636381)

set_option maxHeartbeats 2000000 in
theorem tree29379_checked : tree29379.withAngles (PackedGram.pattern row29379Code.edges)
    (row29379Orientation : OrientationData 12).signs row29379Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29379 : FaceCase 12 Order12.bounds tab12 where
  index := 29379
  code := row29379Code
  orientation := row29379Orientation
  cuts := row29379Cuts
  tree := tree29379
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
