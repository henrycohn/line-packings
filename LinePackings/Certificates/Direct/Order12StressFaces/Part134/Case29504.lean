module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29504

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29504Code : RotationCode := ⟨"12 bcd,adef,aghi,ajeb,bdHf,bekg,cfl,clEK,cKj,diL,fHI,gJh",12,0x214000a10010040001008410410444145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x855c44,0x6dde54,0x7d2254,0x87de465,0x13b39275,0x551e84,0x755694,0x1969c68a6,0x2b095dab6]⟩

def row29504Orientation : OrientationData 12 := .signed 0x540204000000000000000000000000000000000000000000003100200000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,10,2⟩,⟨18,13,20,17,5⟩,⟨18,5,17,19,1⟩,⟨18,15,19,22,7⟩,⟨10,11,14,4,12⟩,⟨1,19,16,18,0⟩,⟨1,14,18,6,0⟩,⟨13,12,15,5,13⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,9,3⟩,⟨15,17,9,14,7⟩,⟨4,9,11,3,1⟩]

def row29504Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨12, [4, 10, 22], 1⟩,
    .sector ⟨14, [4, 22, 9, 21], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]

def tree29504 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x532032545043)) (.box (.close 3 0x532032545043))

set_option maxHeartbeats 2000000 in
theorem tree29504_checked : tree29504.withAngles (PackedGram.pattern row29504Code.edges)
    (row29504Orientation : OrientationData 12).signs row29504Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29504 : FaceCase 12 Order12.bounds tab12 where
  index := 29504
  code := row29504Code
  orientation := row29504Orientation
  cuts := row29504Cuts
  tree := tree29504
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29504_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
