module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27770

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27770Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjHf,bekg,cfl,cEKi,dhK,dLe,fHIl,gkJ",12,0x604000a10000140404008410410404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x29023,0x3cd234,0x25633,0x1c99d9846,0x1b7921e56,0x12bd6065,0x11a5a675,0x551e84,0x755694,0x65a8a4,0xaddab4,0x42ae3,0x522f3]⟩

def row27770Orientation : OrientationData 12 := .unsigned

def row27770Cuts : List (AngleCut 12) := [.sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨14, [9, 21, 16, 4], 2⟩,
    .sector ⟨20, [10, 15, 17, 22], 2⟩]

def tree27770 : CoherenceTree 12 := .box (.close 3 0x548184518541)

set_option maxHeartbeats 2000000 in
theorem tree27770_checked : tree27770.withAngles (PackedGram.pattern row27770Code.edges)
    (row27770Orientation : OrientationData 12).signs row27770Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27770 : FaceCase 12 Order12.bounds tab12 where
  index := 27770
  code := row27770Code
  orientation := row27770Orientation
  cuts := row27770Cuts
  tree := tree27770
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27770_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
