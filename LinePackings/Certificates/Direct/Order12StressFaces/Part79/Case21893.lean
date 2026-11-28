module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 21893

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21893Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bGHk,bkc,cJE,cEli,dhl,dlG,eLf,hKji",12,0x950000014002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0x193bd1446,0x725844,0x175b49a56,0x6a1e54,0x95a064,0x8de674,0xa5de84,0x75aa94,0x42ce3,0x5e2f3]⟩

def row21893Orientation : OrientationData 12 := .signed 0x44aa20000000000000000028812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨10,15,23,19,4⟩,⟨10,8,19,12,3⟩,⟨10,11,12,4,9⟩,⟨1,18,14,16,0⟩,⟨1,14,16,6,0⟩,⟨6,12,18,13,2⟩,⟨6,13,13,8,2⟩,⟨16,19,15,23,8⟩,⟨15,5,17,7,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨11,17,9,14,4⟩,⟨12,4,11,5,1⟩]

def row21893Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨14, [4, 9, 22, 16], 1⟩,
    .sector ⟨14, [9, 22, 16, 4], 2⟩,
    .sector ⟨22, [21, 18, 16, 14], 2⟩]

def tree21893 : CoherenceTree 12 := .box (.split 1 0x8531 1 10 (146336545161968) (.close 6 0x5042548185a4857454a1a184) (.close 5 0xa481a84181a4a184a841))

set_option maxHeartbeats 2000000 in
theorem tree21893_checked : tree21893.withAngles (PackedGram.pattern row21893Code.edges)
    (row21893Orientation : OrientationData 12).signs row21893Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21893 : FaceCase 12 Order12.bounds tab12 where
  index := 21893
  code := row21893Code
  orientation := row21893Orientation
  cuts := row21893Cuts
  tree := tree21893
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21893_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
