module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 11419

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row11419Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjf,ceHk,ckIl,dlF,dKGj,eiL,fIg,gJh",12,0x214000850010100204021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x10aadc65,0xf552275,0xa7de485,0x13b39695,0xb4e2c4,0x468c3,0x560d3,0x84aed4]⟩

def row11419Orientation : OrientationData 12 := .signed 0x186708730820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,17,16,18,2⟩,⟨12,5,23,15,1⟩,⟨12,11,15,10,7⟩,⟨8,15,20,12,4⟩,⟨1,14,12,22,0⟩,⟨1,13,22,14,0⟩,⟨10,9,11,21,5⟩,⟨10,16,21,16,6⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,17,3⟩]

def row11419Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨10, [4, 8, 15, 20], 2⟩,
    .sector ⟨12, [4, 20, 17, 22], 2⟩,
    .sector ⟨16, [6, 21, 13, 18], 2⟩,
    .sector ⟨22, [12, 19, 14], 2⟩]

def tree11419 : CoherenceTree 12 := .split (206743370393976) (.box (.close 19 0x3182813282312130321021832130321021833210218332108172213032102187876221303210)) (.split (208221114021707) (.box (.close 16 0x1032328121303210218381322130321021832130321021878172876221303210)) (.box (.close 17 0x31828132823121303210218321303210218321303276768281728762873221303210)))

set_option maxHeartbeats 2000000 in
theorem tree11419_checked : tree11419.withAngles (PackedGram.pattern row11419Code.edges)
    (row11419Orientation : OrientationData 12).signs row11419Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11419 : FaceCase 12 Order12.bounds tab12 where
  index := 11419
  code := row11419Code
  orientation := row11419Orientation
  cuts := row11419Cuts
  tree := tree11419
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11419_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
