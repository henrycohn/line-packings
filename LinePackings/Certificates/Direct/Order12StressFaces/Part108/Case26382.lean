module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26382

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26382Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjkl,clEh,cgJK,dKL,eHf,fHI,fIg",12,0x85000a10008500004040408400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x549024,0x1d233,0x4cd634,0x39843,0x35e53,0x86de065,0x11b31275,0x93da84,0x63a694,0xa3e4a4,0xb468a4,0x9baab4,0xac2eb4]⟩

def row26382Orientation : OrientationData 12 := .signed 0x18a10400000000000000000000000000000000000000000001111814046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,17,10,22,0⟩,⟨0,13,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,16,18,10,2⟩,⟨17,5,20,17,1⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨1,18,14,21,0⟩,⟨1,19,21,16,0⟩,⟨1,12,16,6,0⟩,⟨14,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]

def row26382Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 3⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 9, 14], 2⟩,
    .sector ⟨14, [4, 12, 19, 21], 2⟩,
    .sector ⟨22, [10, 17, 12], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26382 : CoherenceTree 12 := .split (206743370393976) (.box (.split 3 0x321052612160 2 5 (-24782437536978) (.close 1 0x9352) (.split 0 0x0 1 2 (96914112117553) (.close 6 0x419291429132423121403210) (.close 3 0x214021303210)))) (.box (.split 0 0x0 1 2 (92942171597226) (.close 6 0x321021949132324121403210) (.close 2 0x31202140)))

set_option maxHeartbeats 2000000 in
theorem tree26382_checked : tree26382.withAngles (PackedGram.pattern row26382Code.edges)
    (row26382Orientation : OrientationData 12).signs row26382Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26382 : FaceCase 12 Order12.bounds tab12 where
  index := 26382
  code := row26382Code
  orientation := row26382Orientation
  cuts := row26382Cuts
  tree := tree26382
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
