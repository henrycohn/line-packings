module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27487

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27487Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjGH,bHk,clE,cEFKi,dhK,dLe,fHIl,gkJ",12,0x604000a10000140404028408400404145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x12bd6065,0x11a5a675,0x6de484,0x9d9894,0x51ea3,0x3aab3,0x42ae3,0x522f3]⟩

def row27487Orientation : OrientationData 12 := .signed 0x148120000000000000000000000122841000000000000000000000000000000000000000000000000000000044600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,13,20,22,0⟩,⟨0,15,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨16,19,15,20,10⟩,⟨13,8,7,19,3⟩,⟨13,5,17,7,1⟩,⟨10,9,9,14,3⟩,⟨1,18,14,16,0⟩,⟨1,12,16,6,0⟩,⟨6,14,18,8,2⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩,⟨9,17,11,14,3⟩]

def row27487Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨10, [2, 15, 20], 2⟩,
    .sector ⟨14, [4, 9, 11, 21, 16], 1⟩,
    .sector ⟨14, [4, 9, 11, 21, 16], 2⟩,
    .sector ⟨14, [4, 9, 11, 21, 16], 3⟩,
    .sector ⟨14, [4, 9, 11, 21, 16], 4⟩,
    .sector ⟨14, [9, 11, 21, 16, 4], 1⟩,
    .sector ⟨14, [9, 11, 21, 16, 4], 2⟩,
    .sector ⟨14, [9, 11, 21, 16, 4], 3⟩,
    .fan ⟨20,10,15,17⟩]

def tree27487 : CoherenceTree 12 := .split (206743370393976) (.box (.close 5 0x218552a4815421545481)) (.box (.close 12 0x854284518251425152414231542132104285218521a45481))

set_option maxHeartbeats 2000000 in
theorem tree27487_checked : tree27487.withAngles (PackedGram.pattern row27487Code.edges)
    (row27487Orientation : OrientationData 12).signs row27487Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27487 : FaceCase 12 Order12.bounds tab12 where
  index := 27487
  code := row27487Code
  orientation := row27487Orientation
  cuts := row27487Cuts
  tree := tree27487
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
