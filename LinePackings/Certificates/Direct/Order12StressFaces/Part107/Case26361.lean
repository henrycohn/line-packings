module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26361

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26361Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckEh,cgJi,dhl,eHLf,fLg,iJK",12,0xa40000050008500404040408400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0x39843,0x35e53,0x10dada066,0x237a31276,0x93da84,0x63a694,0xa5e4a4,0x9daab4,0x85a6e4,0x95e2f4]⟩

def row26361Orientation : OrientationData 12 := .signed 0x4046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨16,19,18,23,10⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨13,5,17,7,1⟩,⟨1,18,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,11,13,15,5⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨5,4,5,1,3⟩,⟨18,17,19,22,11⟩]

def row26361Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 3⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨12, [4, 20, 9, 14], 2⟩,
    .sector ⟨14, [4, 12, 19, 16], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26361 : CoherenceTree 12 := .split (206743370393976) (.box (.split 1 0x2160 1 2 (96914112117553) (.close 6 0x419291429132423121403210) (.close 3 0x214021303210))) (.box (.split 0 0x0 1 2 (92942171597226) (.close 6 0x321021949132324121403210) (.close 2 0x31202140)))

set_option maxHeartbeats 2000000 in
theorem tree26361_checked : tree26361.withAngles (PackedGram.pattern row26361Code.edges)
    (row26361Orientation : OrientationData 12).signs row26361Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26361 : FaceCase 12 Order12.bounds tab12 where
  index := 26361
  code := row26361Code
  orientation := row26361Orientation
  cuts := row26361Cuts
  tree := tree26361
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
