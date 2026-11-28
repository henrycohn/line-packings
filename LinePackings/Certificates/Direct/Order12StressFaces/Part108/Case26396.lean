module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26396

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26396Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bkl,clE,cJKi,dhL,eHk,fjHl,fkIg",12,0x485001210008100404000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0x5a8a3,0x56eb3,0x566e3,0x85eae4,0xa5a2f4,0x4a8f3]⟩

def row26396Orientation : OrientationData 12 := .unsigned

def row26396Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨14, [19, 21, 16, 4], 2⟩,
    .sector ⟨16, [6, 14, 23], 2⟩,
    .sector ⟨20, [10, 18, 15, 22], 1⟩,
    .sector ⟨20, [18, 15, 22, 10], 2⟩,
    .sector ⟨22, [10, 20, 17, 12], 2⟩]

def tree26396 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x9385859395839853)) (.split (208221114021707) (.box (.close 5 0x98535398938585939583)) (.box (.split 0 0x0 3 11 (-148786064570707) (.close 2 0x53b8b398) (.close 13 0x5398938585939583985353989385859395839853539895b3b398))))

set_option maxHeartbeats 2000000 in
theorem tree26396_checked : tree26396.withAngles (PackedGram.pattern row26396Code.edges)
    (row26396Orientation : OrientationData 12).signs row26396Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26396 : FaceCase 12 Order12.bounds tab12 where
  index := 26396
  code := row26396Code
  orientation := row26396Orientation
  cuts := row26396Cuts
  tree := tree26396
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
