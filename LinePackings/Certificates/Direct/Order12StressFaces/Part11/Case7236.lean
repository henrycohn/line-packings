module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 7236

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row7236Code : RotationCode := ⟨"12 bcd,ade,afg,aghib,bjk,ckIl,cJhd,dgK,dFL,eLG,eHf,fIJ",12,0x281000214002100084041001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x39863,0x105d5c65,0x35e73,0xfa2a275,0x147b6485,0x1363aa95,0x5a2a3,0x42eb3]⟩

def row7236Orientation : OrientationData 12 := .signed 0x1cc32c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc20800000406608000001840080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,20,0⟩,⟨0,13,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,17,16,23,2⟩,⟨6,9,23,18,2⟩,⟨14,12,13,15,7⟩,⟨13,7,7,17,3⟩,⟨13,16,17,10,7⟩,⟨8,15,19,12,4⟩,⟨1,10,12,6,0⟩,⟨11,4,21,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]

def row7236Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨10, [4, 20, 17, 22], 2⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩]

def tree7236 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x6120608282612170)) (.split (208221114021707) (.box (.close 11 0x81328261326121706120321070636082816272612170)) (.box (.close 24 0x218381323280813032108273806260323270217087203210706380626032726132702170612032107063608272612170)))

set_option maxHeartbeats 2000000 in
theorem tree7236_checked : tree7236.withAngles (PackedGram.pattern row7236Code.edges)
    (row7236Orientation : OrientationData 12).signs row7236Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case7236 : FaceCase 12 Order12.bounds tab12 where
  index := 7236
  code := row7236Code
  orientation := row7236Orientation
  cuts := row7236Cuts
  tree := tree7236
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
