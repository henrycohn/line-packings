module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 24278

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row24278Code : RotationCode := ⟨"12 bcd,adef,afgh,aijeb,bdjH,bkc,ckJ,cEl,dlj,diGe,fLg,hKi",12,0x850000050012140004008400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x4a063,0x22463,0x4d273,0x46673,0x138de8c5,0x15b424d5]⟩

def row24278Orientation : OrientationData 12 := .signed 0x78948000000000000000017a04800000000000000001700c200000071002000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c00000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨6,15,6,8,2⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,17,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,16,19,9,4⟩,⟨9,8,9,3,7⟩]

def row24278Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨8, [2, 6, 18, 15], 3⟩,
    .sector ⟨8, [6, 18, 15, 2], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩,
    .sector ⟨18, [16, 13, 8, 6], 1⟩,
    .sector ⟨18, [13, 8, 6, 16], 1⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨2,0,6,8⟩,
    .fan ⟨8,2,6,18⟩,
    .fan ⟨18,8,6,16⟩]

def tree24278 : CoherenceTree 12 := .split (206743370393976) (.box (.close 8 0x61522160613021306193657360436490)) (.box (.close 23 0x60515041543161985376768454637653604361525471869064902160863061302130619365738143904380433270))

set_option maxHeartbeats 2000000 in
theorem tree24278_checked : tree24278.withAngles (PackedGram.pattern row24278Code.edges)
    (row24278Orientation : OrientationData 12).signs row24278Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case24278 : FaceCase 12 Order12.bounds tab12 where
  index := 24278
  code := row24278Code
  orientation := row24278Orientation
  cuts := row24278Cuts
  tree := tree24278
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
