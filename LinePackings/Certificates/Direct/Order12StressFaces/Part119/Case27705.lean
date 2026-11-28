module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27705

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27705Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJ,cEK,dKLj,diGe,fHIl,fkIg",12,0x485000a10012140004008400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x4a063,0x46673,0x5a8a3,0x56eb3,0x9c6cc4,0xbc24d4,0x5eb03,0x52d13]⟩

def row27705Orientation : OrientationData 12 := .signed 0x44891c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,22,0⟩,⟨0,16,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,20,1⟩,⟨14,19,20,22,10⟩,⟨16,13,17,19,7⟩,⟨10,8,19,9,3⟩,⟨10,9,9,14,3⟩,⟨1,18,21,16,0⟩,⟨1,12,16,6,0⟩,⟨11,17,18,13,5⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨9,15,11,21,3⟩]

def row27705Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨16, [21, 23, 18, 6], 2⟩,
    .sector ⟨16, [23, 18, 6, 21], 1⟩,
    .sector ⟨18, [6, 16, 13, 8], 3⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .fan ⟨22,10,20,17⟩]

def tree27705 : CoherenceTree 12 := .box (.split 1 0x95a8 5 9 (-10111767795055) (.close 4 0x98b5b9a5a9859583) (.split 1 0x9583 4 5 (146336545161968) (.close 8 0x54934395438553945493954143855481) (.close 3 0x418554818451)))

set_option maxHeartbeats 2000000 in
theorem tree27705_checked : tree27705.withAngles (PackedGram.pattern row27705Code.edges)
    (row27705Orientation : OrientationData 12).signs row27705Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27705 : FaceCase 12 Order12.bounds tab12 where
  index := 27705
  code := row27705Code
  orientation := row27705Orientation
  cuts := row27705Cuts
  tree := tree27705
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27705_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
