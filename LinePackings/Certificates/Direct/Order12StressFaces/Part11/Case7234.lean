module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 7234

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row7234Code : RotationCode := ⟨"12 bcd,ade,afg,aghib,bjk,ckIl,cJhd,dgJK,dFL,eLGH,eHf,fIJ",12,0x28100021400a100084041001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x39863,0x105d5c65,0x35e73,0xfa2a275,0xa3e484,0x9baa94,0x5a2a3,0x42eb3,0x3a6c3,0x49ed3]⟩

def row7234Orientation : OrientationData 12 := .signed 0x44891c0000000000091847000000000000000000000000000000000000000838cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060241c00000000000818470000000000000000000000000000000001cc32c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000000000000000000000000044600c00000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,20,0⟩,⟨0,13,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,17,16,23,2⟩,⟨6,9,23,18,2⟩,⟨14,19,18,15,8⟩,⟨13,7,7,17,3⟩,⟨13,16,17,10,7⟩,⟨13,12,15,7,10⟩,⟨8,18,19,12,4⟩,⟨1,10,12,6,0⟩,⟨11,15,14,21,6⟩,⟨11,4,21,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]

def row7234Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨10, [4, 20, 17, 22], 2⟩,
    .sector ⟨10, [20, 17, 22, 4], 1⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .sector ⟨14, [12, 19, 21, 6], 2⟩,
    .sector ⟨18, [8, 23, 13, 15], 2⟩,
    .sector ⟨20, [8, 15, 10], 1⟩,
    .sector ⟨22, [17, 19, 10], 1⟩,
    .fan ⟨14,6,12,19⟩]

def tree7234 : CoherenceTree 12 := .split (206743370393976) (.box (.close 11 0x64104097907690839073706361826082746140312170)) (.box (.close 19 0x98418490846098309130813084a6408680938673906384314031879360939083907360824391))

set_option maxHeartbeats 2000000 in
theorem tree7234_checked : tree7234.withAngles (PackedGram.pattern row7234Code.edges)
    (row7234Orientation : OrientationData 12).signs row7234Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case7234 : FaceCase 12 Order12.bounds tab12 where
  index := 7234
  code := row7234Code
  orientation := row7234Orientation
  cuts := row7234Cuts
  tree := tree7234
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
