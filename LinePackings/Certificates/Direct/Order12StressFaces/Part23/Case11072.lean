module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 11072

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row11072Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGk,ckHI,cJEl,dlKF,dFj,eiG,eLHf,gKh",12,0x814000214012100084021008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa5da84,0x36483,0x4d893,0x65aa94,0x3e8a3,0x55cb3,0x56ce3,0x5e8f3]⟩

def row11072Orientation : OrientationData 12 := .signed 0x4d05ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b8cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,20,0⟩,⟨0,16,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,13,18,8,2⟩,⟨12,5,13,23,1⟩,⟨12,19,23,20,8⟩,⟨16,11,15,10,7⟩,⟨8,7,17,19,3⟩,⟨8,14,19,12,4⟩,⟨1,15,12,22,0⟩,⟨1,18,22,14,0⟩,⟨10,17,14,11,6⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]

def row11072Cuts : List (AngleCut 12) := [.sector ⟨8, [18, 13, 20, 2], 2⟩,
    .sector ⟨10, [20, 15, 17, 4], 2⟩,
    .sector ⟨12, [19, 9, 22, 4], 2⟩,
    .sector ⟨14, [6, 22, 21, 11], 1⟩,
    .sector ⟨14, [6, 22, 21, 11], 2⟩,
    .sector ⟨16, [6, 11, 18], 1⟩,
    .sector ⟨16, [6, 11, 18], 2⟩,
    .sector ⟨16, [11, 18, 6], 1⟩,
    .fan ⟨20,23,15,10⟩]

def tree11072 : CoherenceTree 12 := .split (206743370393976) (.box (.close 8 0xb98595b3b8a353bab8a9b3a993a8b8a5)) (.box (.split 1 0xb8a5 3 9 (147957077777592) (.close 14 0x53a995b895bab985b87595a3b853875353b853b7b8a353bab3a993a8) (.close 4 0x83a993a8a398a983)))

set_option maxHeartbeats 2000000 in
theorem tree11072_checked : tree11072.withAngles (PackedGram.pattern row11072Code.edges)
    (row11072Orientation : OrientationData 12).signs row11072Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11072 : FaceCase 12 Order12.bounds tab12 where
  index := 11072
  code := row11072Code
  orientation := row11072Orientation
  cuts := row11072Cuts
  tree := tree11072
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
