module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29449

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29449Code : RotationCode := ⟨"12 bcd,adef,aghi,ajeb,bdH,bkg,cfl,clEK,cKj,diL,fHI,gJh",12,0x214000a10010040001008410400444145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x20c23,0xaa3d025,0x1d233,0x9755635,0x759844,0x855c44,0x6dde54,0x7d2254,0x87de465,0x13b39275,0x1969c68a6,0x2b095dab6]⟩

def row29449Orientation : OrientationData 12 := .signed 0x3100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨7,13,15,20,2⟩,⟨16,5,17,19,1⟩,⟨16,15,19,22,7⟩,⟨10,11,14,4,12⟩,⟨1,17,16,18,0⟩,⟨14,12,23,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,9,3⟩,⟨15,9,9,14,3⟩]

def row29449Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨14, [4, 22, 9, 21], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree29449 : CoherenceTree 12 := .split (206743370393976) (.box (.split 1 0x3210 2 3 (96914112117553) (.close 6 0x214021303210214332402130) (.close 3 0x321032402130))) (.box (.split 0 0x0 2 3 (92942171597226) (.close 13 0x3120214042102143324021304210214332404210213021433240) (.close 2 0x31203240)))

set_option maxHeartbeats 2000000 in
theorem tree29449_checked : tree29449.withAngles (PackedGram.pattern row29449Code.edges)
    (row29449Orientation : OrientationData 12).signs row29449Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29449 : FaceCase 12 Order12.bounds tab12 where
  index := 29449
  code := row29449Code
  orientation := row29449Orientation
  cuts := row29449Cuts
  tree := tree29449
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
