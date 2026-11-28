module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 17393

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row17393Code : RotationCode := ⟨"12 bcd,ade,afgh,aijb,bkGHl,clJ,cKEh,cgEi,dhL,dFk,ejG,eIf",12,0x81401084000840404048408401004145,[0x8ab20406,0x6838805,0x8c03,0x1c613,0x69baca16,0x57c4e15,0x8a48c25,0x79d5235,0xcacd445,0x39843,0xb951a55,0x35e53,0x125de065,0x11b2a675,0x3da83,0xb45e84,0x36883,0x55893,0x31c93,0x742e94]⟩

def row17393Orientation : OrientationData 12 := .signed 0x7308a0000000000000000000000000000000000000000000000000000000000001338820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,22,0⟩,⟨0,13,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,18,2⟩,⟨6,10,18,20,2⟩,⟨6,16,20,8,2⟩,⟨15,14,8,15,13⟩,⟨15,5,15,17,1⟩,⟨13,7,7,19,3⟩,⟨8,17,21,12,4⟩,⟨8,9,12,4,10⟩,⟨1,19,14,16,0⟩,⟨12,4,23,11,1⟩,⟨10,11,5,13,11⟩,⟨5,3,1,7,3⟩,⟨17,18,9,12,14⟩]

def row17393Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 20, 13, 15, 22], 1⟩,
    .sector ⟨8, [2, 20, 13, 15, 22], 2⟩,
    .sector ⟨8, [2, 20, 13, 15, 22], 3⟩,
    .sector ⟨12, [4, 21, 9, 14], 1⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨18, [6, 11, 20], 2⟩,
    .fan ⟨12,21,9,14⟩,
    .fan ⟨14,4,12,9⟩]

def tree17393 : CoherenceTree 12 := .box (.split 14 0x32104361214063106372732140212140321021a440212140a276a274 3 4 (120891857790167) (.close 6 0x312032a421a4a24343a2a342) (.close 1 0x3041))

set_option maxHeartbeats 2000000 in
theorem tree17393_checked : tree17393.withAngles (PackedGram.pattern row17393Code.edges)
    (row17393Orientation : OrientationData 12).signs row17393Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case17393 : FaceCase 12 Order12.bounds tab12 where
  index := 17393
  code := row17393Code
  orientation := row17393Orientation
  cuts := row17393Cuts
  tree := tree17393
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17393_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
