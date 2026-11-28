module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 7756

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row7756Code : RotationCode := ⟨"12 bcd,ade,afg,aghib,bjkl,clI,cKhd,dgL,dFj,eik,ejGl,ekHf",12,0x421401084010100084041001401004145,[0x8ab20406,0x330804,0x8c03,0x1c613,0x69baca16,0x2b4e14,0x8940c25,0x78cd235,0x1959c5446,0x170951a56,0x39863,0x105ddc65,0x35e73,0xfb2a275,0x52483,0x5a883,0x4ea93,0x56e93,0x75eac4,0xa59ed4]⟩

def row7756Orientation : OrientationData 12 := .signed 0x8caa40000000000000000000001aa889000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000041141000000000000000000000000000000000000000000000000004184700000000000000000408010000000000044600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,13,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,14,18,8,2⟩,⟨15,19,20,22,8⟩,⟨13,7,7,17,3⟩,⟨13,12,15,7,10⟩,⟨8,16,19,21,4⟩,⟨8,18,21,12,4⟩,⟨1,10,12,6,0⟩,⟨11,4,23,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩,⟨16,17,9,21,19⟩]

def row7756Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨10, [4, 22, 17], 1⟩,
    .sector ⟨12, [4, 21, 14, 6], 1⟩,
    .sector ⟨12, [4, 21, 14, 6], 2⟩,
    .sector ⟨20, [8, 18, 13, 22], 2⟩,
    .sector ⟨22, [8, 20, 15, 10], 2⟩,
    .sector ⟨22, [8, 20, 15, 10], 3⟩,
    .sector ⟨22, [20, 15, 10, 8], 1⟩,
    .sector ⟨22, [20, 15, 10, 8], 2⟩]

def tree7756 : CoherenceTree 12 := .box (.close 13 0x71a66174716474b264524271a7214270421065a2407140312170)

set_option maxHeartbeats 2000000 in
theorem tree7756_checked : tree7756.withAngles (PackedGram.pattern row7756Code.edges)
    (row7756Orientation : OrientationData 12).signs row7756Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case7756 : FaceCase 12 Order12.bounds tab12 where
  index := 7756
  code := row7756Code
  orientation := row7756Orientation
  cuts := row7756Cuts
  tree := tree7756
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7756_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
