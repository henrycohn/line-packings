module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 18839

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row18839Code : RotationCode := ⟨"12 bcd,adef,afg,ahib,bij,bkc,cIJ,dlKi,dhKGe,eGL,fLHI,hJK",12,0xa10000a10002100614001000401404145,[0x228404,0x19d69b0807,0x8c03,0x1c613,0x1aca14,0x15b2bbce17,0x440c24,0x154bc9026,0x3c5234,0x133b55636,0xc8d1445,0xbac1a55,0x41c63,0x3e273,0x936084,0x8b2694,0x42ae3,0x56ce3,0x522f3,0x5e8f3]⟩

def row18839Orientation : OrientationData 12 := .signed 0x44aa20000000000000000028812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288b0000000000000000000000000000000004cc20800000580308000001840080000000000000000000000000000000000000000000000000404504000000000000000000000000000000000000000000003100200000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,19,23,20,2⟩,⟨10,18,20,17,4⟩,⟨10,15,17,12,4⟩,⟨1,9,19,22,0⟩,⟨1,17,22,14,0⟩,⟨1,12,14,6,0⟩,⟨14,11,16,13,5⟩,⟨5,3,1,7,3⟩,⟨5,13,7,15,1⟩,⟨5,4,5,1,3⟩,⟨15,8,17,9,3⟩,⟨17,16,21,14,16⟩]

def row18839Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨10, [2, 20, 4], 1⟩,
    .sector ⟨16, [6, 14, 21, 13, 8], 3⟩,
    .sector ⟨16, [6, 14, 21, 13, 8], 4⟩,
    .sector ⟨16, [14, 21, 13, 8, 6], 2⟩,
    .sector ⟨16, [14, 21, 13, 8, 6], 3⟩,
    .sector ⟨16, [21, 13, 8, 6, 14], 2⟩,
    .sector ⟨16, [13, 8, 6, 14, 21], 1⟩,
    .sector ⟨20, [10, 23, 15, 17], 2⟩,
    .fan ⟨16,6,14,21⟩]

def tree18839 : CoherenceTree 12 := .box (.close 17 0x50625071607450747063605250747054706360525471507454a365737063603254a1)

set_option maxHeartbeats 2000000 in
theorem tree18839_checked : tree18839.withAngles (PackedGram.pattern row18839Code.edges)
    (row18839Orientation : OrientationData 12).signs row18839Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case18839 : FaceCase 12 Order12.bounds tab12 where
  index := 18839
  code := row18839Code
  orientation := row18839Orientation
  cuts := row18839Cuts
  tree := tree18839
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18839_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
