module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29629

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29629Code : RotationCode := ⟨"12 bcd,adef,aghi,ajeb,bdjk,bHl,clK,cKFi,chj,diLe,eGH,fJg",12,0x205000284010140401020400400444145,[0x8cb28406,0x6940805,0x8c03,0x1c613,0x6bbb4a16,0x58cce15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0x755844,0x41c43,0x6d1e54,0x3e253,0x22463,0x4d273,0x146de485,0x13b32a95,0x169c5ea5,0xe84aeb5]⟩

def row29629Orientation : OrientationData 12 := .signed 0x24400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540204508010000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,17,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,12,20,15,2⟩,⟨18,13,15,17,5⟩,⟨18,5,17,19,1⟩,⟨17,9,9,21,3⟩,⟨17,15,19,9,7⟩,⟨10,11,14,4,12⟩,⟨1,19,16,18,0⟩,⟨1,14,18,6,0⟩,⟨16,4,23,13,1⟩,⟨5,3,1,7,3⟩,⟨9,8,9,3,7⟩]

def row29629Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨14, [4, 21, 11, 16], 2⟩,
    .sector ⟨16, [4, 14, 18], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩]

def tree29629 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x912090412150)) (.box (.close 3 0x912090412150))

set_option maxHeartbeats 2000000 in
theorem tree29629_checked : tree29629.withAngles (PackedGram.pattern row29629Code.edges)
    (row29629Orientation : OrientationData 12).signs row29629Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29629 : FaceCase 12 Order12.bounds tab12 where
  index := 29629
  code := row29629Code
  orientation := row29629Orientation
  cuts := row29629Cuts
  tree := tree29629
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29629_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
