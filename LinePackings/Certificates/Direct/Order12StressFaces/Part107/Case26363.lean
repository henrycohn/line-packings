module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26363

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26363Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckEl,cli,dhK,eLf,fIg,gJh",12,0x214000850000500404000408400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0x759844,0x6dde54,0x86d6065,0x11a31275,0x95da84,0x65a694,0x2917de4a6,0x276742ab6]⟩

def row26363Orientation : OrientationData 12 := .signed 0x4046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,13,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨16,11,23,15,5⟩,⟨16,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨10,17,22,14,4⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]

def row26363Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨12, [4, 20, 9, 22], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26363 : CoherenceTree 12 := .split (206743370393976) (.box (.split 1 0x2160 1 2 (96914112117553) (.close 6 0x403232404230321032412140) (.close 3 0x214021303210))) (.box (.split 0 0x0 1 2 (92942171597226) (.close 12 0x312032403241214042303210324121404230321032412140) (.close 2 0x31202140)))

set_option maxHeartbeats 2000000 in
theorem tree26363_checked : tree26363.withAngles (PackedGram.pattern row26363Code.edges)
    (row26363Orientation : OrientationData 12).signs row26363Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26363 : FaceCase 12 Order12.bounds tab12 where
  index := 26363
  code := row26363Code
  orientation := row26363Orientation
  cuts := row26363Cuts
  tree := tree26363
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
