module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27926

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27926Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfIJK,cEL,dLGj,diGk,ejG,fHI",12,0xa1001084012040204008410400404145,[0x4628405,0xd0bb8806,0x8c03,0x1c613,0x35b4a15,0xafb44e16,0x8a48c25,0xab3d025,0x79d5235,0x975d635,0xe4d5845,0xda21e55,0x4a063,0x46673,0x646ca4,0xbc1ab4,0x4e2c3,0x566c3,0x424d3,0x4a8d3]⟩

def row27926Orientation : OrientationData 12 := .signed 0x48680800000406808000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,22,1⟩,⟨14,16,17,12,10⟩,⟨10,17,12,21,4⟩,⟨10,8,21,9,3⟩,⟨10,9,9,14,3⟩,⟨1,15,23,16,0⟩,⟨1,12,16,6,0⟩,⟨6,19,18,20,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨15,18,13,16,11⟩]

def row27926Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 21], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 21], 3⟩,
    .sector ⟨12, [4, 10, 17, 19, 21], 4⟩,
    .sector ⟨18, [6, 16, 13, 20], 3⟩,
    .fan ⟨18,6,16,13⟩,
    .fan ⟨18,16,13,20⟩]

def tree27926 : CoherenceTree 12 := .box (.close 17 0x809290828032823032108092823021308092823080923280823032a6a396a3868092)

set_option maxHeartbeats 2000000 in
theorem tree27926_checked : tree27926.withAngles (PackedGram.pattern row27926Code.edges)
    (row27926Orientation : OrientationData 12).signs row27926Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27926 : FaceCase 12 Order12.bounds tab12 where
  index := 27926
  code := row27926Code
  orientation := row27926Orientation
  cuts := row27926Cuts
  tree := tree27926
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27926_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
