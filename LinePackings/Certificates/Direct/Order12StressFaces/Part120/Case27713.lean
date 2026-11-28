module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27713

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27713Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJh,cgEK,dKL,dGe,fHI,fIg",12,0x85000a10002140004048400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x39843,0x35e53,0x126de065,0x11b32675,0x7b6484,0x9b1c94,0xb468a4,0xac2eb4]⟩

def row27713Orientation : OrientationData 12 := .signed 0x1f243c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007308b000000000000000000000000000000000000000000000000017a048000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,13,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨7,5,15,20,1⟩,⟨13,8,7,19,3⟩,⟨13,15,19,12,7⟩,⟨1,9,14,21,0⟩,⟨1,17,21,16,0⟩,⟨1,12,16,6,0⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row27713Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 21], 2⟩]

def tree27713 : CoherenceTree 12 := .box (.split 0 0x0 2 9 (-24986409127244) (.split 1 0x9042 2 4 (-34890886227188) (.close 4 0x4092904242909240) (.close 8 0x91409174409297427142904242909240)) (.close 12 0x609260729042704242909240709240929762706290424290))

set_option maxHeartbeats 2000000 in
theorem tree27713_checked : tree27713.withAngles (PackedGram.pattern row27713Code.edges)
    (row27713Orientation : OrientationData 12).signs row27713Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27713 : FaceCase 12 Order12.bounds tab12 where
  index := 27713
  code := row27713Code
  orientation := row27713Orientation
  cuts := row27713Cuts
  tree := tree27713
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27713_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
