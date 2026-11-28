module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26870

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26870Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdij,bkl,clJh,cgJK,dKLe,eGH,fHI,fIg",12,0x85000a1000a100014040400400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0x39843,0x35e53,0x22063,0x45273,0x126de085,0x11b32695,0xb468a4,0xac2eb4,0x3a6c3,0x49ed3]⟩

def row26870Orientation : OrientationData 12 := .signed 0x406808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,15,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,19,18,15,2⟩,⟨7,5,15,20,1⟩,⟨15,9,9,19,3⟩,⟨15,18,19,12,9⟩,⟨15,13,17,9,7⟩,⟨1,17,21,16,0⟩,⟨1,12,16,6,0⟩,⟨14,4,23,13,1⟩,⟨19,11,13,15,5⟩,⟨5,3,1,7,3⟩,⟨9,8,9,3,7⟩]

def row26870Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18], 3⟩,
    .sector ⟨8, [6, 16, 18, 2], 2⟩,
    .sector ⟨8, [16, 18, 2, 6], 1⟩,
    .sector ⟨12, [4, 22, 19, 14], 1⟩,
    .sector ⟨12, [22, 19, 14, 4], 1⟩,
    .sector ⟨12, [22, 19, 14, 4], 2⟩,
    .sector ⟨16, [6, 21, 23, 8], 2⟩,
    .sector ⟨20, [15, 17, 10], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨14,4,12,19⟩]

def tree26870 : CoherenceTree 12 := .split (206743370393976) (.box (.split 70 0x32b982979084b9729132908121309820321032b982979084b293b972913290819831823021309820321032b98297b293b972913290819041983121309820321032b9b293b9729132908190412180823032b9b293b972913232b9b293b972b293b972b293b9723210b293b972218082303210b293218082303210218082303210829790438043804121303210 0 7 (80441665862640) (.close 6 0x932121902180823091203210) (.close 6 0x932121902180823091203210))) (.split (208221114021707) (.box (.close 22 0x9082987282919081218082309820912032108297908491329821218082303210829790438043804121303210)) (.box (.close 20 0x10929182908298728231218082303210829790849821218082303210829790438043804121303210)))

set_option maxHeartbeats 2000000 in
theorem tree26870_checked : tree26870.withAngles (PackedGram.pattern row26870Code.edges)
    (row26870Orientation : OrientationData 12).signs row26870Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26870 : FaceCase 12 Order12.bounds tab12 where
  index := 26870
  code := row26870Code
  orientation := row26870Orientation
  cuts := row26870Cuts
  tree := tree26870
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26870_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
