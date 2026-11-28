module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27933

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27933Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfJK,cKEi,dhL,dLGk,ejGH,fIJ",12,0x281001284002040404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0x1568bd026,0x79d5235,0x12e85d636,0x755844,0x6d1e54,0x95e064,0x8da674,0x3e883,0x55c93,0x64eca4,0xbc9ab4,0x566c3,0x4a8d3]⟩

def row27933Orientation : OrientationData 12 := .unsigned

def row27933Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .sector ⟨14, [4, 21, 9, 16], 2⟩,
    .sector ⟨20, [8, 18, 13, 15], 1⟩,
    .sector ⟨20, [8, 18, 13, 15], 2⟩]

def tree27933 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x9042429092409420)) (.split (208221114021707) (.box (.close 5 0x40929042429092409420)) (.box (.split 0 0x0 0 6 (148786064570707) (.close 13 0x9042429092409420409290424290924094204092904294606042) (.close 2 0x90626042))))

set_option maxHeartbeats 2000000 in
theorem tree27933_checked : tree27933.withAngles (PackedGram.pattern row27933Code.edges)
    (row27933Orientation : OrientationData 12).signs row27933Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27933 : FaceCase 12 Order12.bounds tab12 where
  index := 27933
  code := row27933Code
  orientation := row27933Orientation
  cuts := row27933Cuts
  tree := tree27933
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27933_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
