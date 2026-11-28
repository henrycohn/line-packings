module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 21107

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21107Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdGj,bkc,ckIEh,cgJ,dlG,eHL,fLg,iJK",12,0xa40000050008100204040408401444145,[0x228404,0x1a169b8807,0x8c03,0x1c613,0x1aca14,0x15f2bc4e17,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x39843,0x5d5a54,0x35e53,0x436064,0x8b1274,0x93da84,0x63a694,0x8de8c4,0xada0d4]⟩

def row21107Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,19,0⟩,⟨1,9,19,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,12,11,21,3⟩,⟨9,8,9,3,7⟩]

def row21107Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 14], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 14], 3⟩,
    .sector ⟨12, [17, 9, 14, 4, 20], 1⟩,
    .sector ⟨12, [17, 9, 14, 4, 20], 2⟩,
    .sector ⟨12, [9, 14, 4, 20, 17], 1⟩,
    .fan ⟨6,8,2,0⟩]

def tree21107 : CoherenceTree 12 := .split (206743370393976) (.box (.close 5 0x87207064804380428041)) (.box (.close 11 0x84308420804380424280846082408420804380428041))

set_option maxHeartbeats 2000000 in
theorem tree21107_checked : tree21107.withAngles (PackedGram.pattern row21107Code.edges)
    (row21107Orientation : OrientationData 12).signs row21107Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21107 : FaceCase 12 Order12.bounds tab12 where
  index := 21107
  code := row21107Code
  orientation := row21107Orientation
  cuts := row21107Cuts
  tree := tree21107
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
