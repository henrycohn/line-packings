module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23100

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23100Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blgc,cfIJh,cgK,dLG,dGe,eHl,fkI",12,0x481000204002140204040410401404145,[0x228404,0x1a17ab8807,0x8c03,0x1c613,0x1aca14,0x15f4b44e17,0x448c24,0xab51025,0x3cd234,0x9add635,0x31443,0x39843,0x2da53,0x35e53,0x936064,0x8b2674,0x147b6485,0x1363aa95,0x646ca4,0xbc1ab4]⟩

def row23100Orientation : OrientationData 12 := .signed 0x406808000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,22,1⟩,⟨7,18,22,10,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,21,0⟩,⟨1,9,21,23,0⟩,⟨1,19,23,16,0⟩,⟨1,14,16,6,0⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨17,8,19,9,3⟩,⟨19,12,11,13,5⟩]

def row23100Cuts : List (AngleCut 12) := [.sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 3⟩,
    .sector ⟨12, [4, 10, 17, 19, 14], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 14], 3⟩,
    .sector ⟨12, [10, 17, 19, 14, 4], 2⟩,
    .sector ⟨12, [17, 19, 14, 4, 10], 1⟩]

def tree23100 : CoherenceTree 12 := .box (.split 4 0x5021213032808092 0 5 (146004588852839) (.close 7 0x5021215021303210509250212150) (.close 4 0x5290952050929052))

set_option maxHeartbeats 2000000 in
theorem tree23100_checked : tree23100.withAngles (PackedGram.pattern row23100Code.edges)
    (row23100Orientation : OrientationData 12).signs row23100Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23100 : FaceCase 12 Order12.bounds tab12 where
  index := 23100
  code := row23100Code
  orientation := row23100Orientation
  cuts := row23100Cuts
  tree := tree23100
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
