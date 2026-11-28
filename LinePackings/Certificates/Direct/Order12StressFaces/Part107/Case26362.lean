module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26362

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26362Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckEh,cgJl,dlK,eHLf,fIg,hJi",12,0x250000850008500004040408400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0x549024,0x1d233,0x4cd634,0x39843,0x35e53,0x86d6065,0x11a31275,0x93da84,0x63a694,0x148de4a5,0x13b42ab5,0x5a6e3,0x4aef3]⟩

def row26362Orientation : OrientationData 12 := .signed 0x7308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨16,19,18,23,10⟩,⟨16,5,23,17,1⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨1,18,14,22,0⟩,⟨1,17,22,16,0⟩,⟨1,12,16,6,0⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]

def row26362Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨10, [2, 18, 20], 1⟩,
    .sector ⟨12, [4, 20, 9, 14], 2⟩,
    .sector ⟨14, [4, 12, 19, 22], 2⟩,
    .sector ⟨14, [12, 19, 22, 4], 2⟩,
    .sector ⟨18, [8, 15, 23, 10], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26362 : CoherenceTree 12 := .split (206743370393976) (.box (.split 9 0x2160607270626072b0947092706290429043 0 11 (3038083682825) (.close 4 0xb094b064b490b460) (.split 0 0x0 1 2 (96914112117553) (.close 6 0x419291429132423121403210) (.close 3 0x214021303210)))) (.box (.split 0 0x0 1 2 (92942171597226) (.close 6 0x321021949132324121403210) (.close 2 0x31202140)))

set_option maxHeartbeats 2000000 in
theorem tree26362_checked : tree26362.withAngles (PackedGram.pattern row26362Code.edges)
    (row26362Orientation : OrientationData 12).signs row26362Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26362 : FaceCase 12 Order12.bounds tab12 where
  index := 26362
  code := row26362Code
  orientation := row26362Orientation
  cuts := row26362Cuts
  tree := tree26362
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
