module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27490

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27490Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjGH,bHk,clEh,cgEFi,dhK,dLe,fIl,gkJ",12,0x604000810000140404068408400404145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x39843,0x35e53,0x12bd6065,0x11a5a675,0x3da83,0x6de484,0x9d9894,0x31c93,0xa45ea4,0x742ab4]⟩

def row27490Orientation : OrientationData 12 := .signed 0x8bd530000000000020e208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000005118118a10400000000000000000000000000000000000000000000000004046040000000000000000000000000000000000000000000122841540204508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,20,0⟩,⟨0,13,20,22,0⟩,⟨0,16,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨18,5,15,17,1⟩,⟨13,8,7,19,3⟩,⟨16,17,9,12,14⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨6,15,18,8,2⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]

def row27490Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 15], 2⟩,
    .sector ⟨8, [18, 13, 15, 2], 2⟩,
    .sector ⟨14, [4, 12, 9, 11, 16], 3⟩,
    .sector ⟨14, [4, 12, 9, 11, 16], 4⟩,
    .sector ⟨14, [12, 9, 11, 16, 4], 2⟩,
    .sector ⟨14, [12, 9, 11, 16, 4], 3⟩,
    .sector ⟨14, [9, 11, 16, 4, 12], 1⟩,
    .sector ⟨14, [9, 11, 16, 4, 12], 2⟩,
    .sector ⟨14, [11, 16, 4, 12, 9], 1⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .fan ⟨14,4,12,9⟩]

def tree27490 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x521021845042)) (.split (208221114021707) (.box (.close 9 0x704343924352924092303210216521849274)) (.box (.close 21 0x843184214321213032103265657363524352215063203210528763752165218460725042856150212150)))

set_option maxHeartbeats 2000000 in
theorem tree27490_checked : tree27490.withAngles (PackedGram.pattern row27490Code.edges)
    (row27490Orientation : OrientationData 12).signs row27490Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27490 : FaceCase 12 Order12.bounds tab12 where
  index := 27490
  code := row27490Code
  orientation := row27490Orientation
  cuts := row27490Cuts
  tree := tree27490
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27490_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
