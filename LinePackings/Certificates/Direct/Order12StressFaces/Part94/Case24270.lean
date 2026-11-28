module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 24270

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row24270Code : RotationCode := ⟨"12 bcd,adef,afgh,aijeb,bdjH,bkc,ckIJ,cEl,dlG,dGe,fLg,hKi",12,0x850000050002140204008400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x936064,0x22463,0x4d273,0x8b2674,0x8de8c4,0xada0d4]⟩

def row24270Orientation : OrientationData 12 := .signed 0x71a0220e2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004868080000040680800000204008000000000006392c000000000000000000000014f4200000000000078948000000000000000017a048000001338820000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨6,15,6,8,2⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,17,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,16,19,9,4⟩,⟨9,8,9,3,7⟩]

def row24270Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨8, [2, 6, 18, 15], 3⟩,
    .sector ⟨8, [6, 18, 15, 2], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 3⟩,
    .sector ⟨14, [4, 9, 22], 1⟩,
    .sector ⟨18, [13, 8, 6], 1⟩,
    .sector ⟨20, [10, 23, 12], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩]

def tree24270 : CoherenceTree 12 := .split (206743370393976) (.box (.close 28 0x6152216021306510321021966152928150216190216065406140213032106184218461747154428350727032547190316490823021303210)) (.box (.close 44 0x60515041602150212196548692862165658261528532619032802180984081302130851065103210618421846573768263826182843280329281428154715021649021303287218471544283856287328531903132808230))

set_option maxHeartbeats 2000000 in
theorem tree24270_checked : tree24270.withAngles (PackedGram.pattern row24270Code.edges)
    (row24270Orientation : OrientationData 12).signs row24270Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case24270 : FaceCase 12 Order12.bounds tab12 where
  index := 24270
  code := row24270Code
  orientation := row24270Orientation
  cuts := row24270Cuts
  tree := tree24270
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
