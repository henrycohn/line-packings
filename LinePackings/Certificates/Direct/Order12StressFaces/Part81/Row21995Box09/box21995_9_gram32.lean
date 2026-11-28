module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051))).map Grid.toRows)
private def box21995_9_gram32_run0 : Option (Grid 12) := box21995_9_gram32_run0Rows.map Grid.ofRows
private theorem box21995_9_gram32_run0_eq : (box21995_9_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051)) = box21995_9_gram32_run0 := by decide +kernel

private theorem box21995_9_gram32_run : box21995_9_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051) = box21995_9_gram32_run0 :=
  box21995_9_gram32_run0_eq

private def box21995_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram32_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram32_left : Option (Grid 12) := box21995_9_gram32_leftRows.map Grid.ofRows
private theorem box21995_9_gram32_left_eq : splitChild? row21995Orientation.signs box21995_9_gram32_run0 0 0 0 5 (175242808594945) false = box21995_9_gram32_left := by decide +kernel

private def box21995_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram32_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram32_right : Option (Grid 12) := box21995_9_gram32_rightRows.map Grid.ofRows
private theorem box21995_9_gram32_right_eq : splitChild? row21995Orientation.signs box21995_9_gram32_run0 0 0 0 5 (175242808594945) true = box21995_9_gram32_right := by decide +kernel

private def box21995_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram32_left.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132a5b1b781b251a6b021303210a1b8a8b7a08773857132b781213071203210a8b7a0b275327132b781b251b6902130712032107385715380537053b05121505310))).map Grid.toRows)
private def box21995_9_gram33_run0 : Option (Grid 12) := box21995_9_gram33_run0Rows.map Grid.ofRows
private theorem box21995_9_gram33_run0_eq : (box21995_9_gram32_left.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132a5b1b781b251a6b021303210a1b8a8b7a08773857132b781213071203210a8b7a0b275327132b781b251b6902130712032107385715380537053b05121505310)) = box21995_9_gram33_run0 := by decide +kernel

private def box21995_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram33_run0.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132))).map Grid.toRows)
private def box21995_9_gram33_run32 : Option (Grid 12) := box21995_9_gram33_run32Rows.map Grid.ofRows
private theorem box21995_9_gram33_run32_eq : (box21995_9_gram33_run0.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132)) = box21995_9_gram33_run32 := by decide +kernel

private def box21995_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram33_run32.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b286727532))).map Grid.toRows)
private def box21995_9_gram33_run64 : Option (Grid 12) := box21995_9_gram33_run64Rows.map Grid.ofRows
private theorem box21995_9_gram33_run64_eq : (box21995_9_gram33_run32.bind (run row21995Orientation.signs 32 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b286727532)) = box21995_9_gram33_run64 := by decide +kernel

private def box21995_9_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram33_run64.bind (run row21995Orientation.signs 6 0x84ba54b1a0b1b4a1a051a587))).map Grid.toRows)
private def box21995_9_gram33_run96 : Option (Grid 12) := box21995_9_gram33_run96Rows.map Grid.ofRows
private theorem box21995_9_gram33_run96_eq : (box21995_9_gram33_run64.bind (run row21995Orientation.signs 6 0x84ba54b1a0b1b4a1a051a587)) = box21995_9_gram33_run96 := by decide +kernel

private theorem box21995_9_gram33_run : box21995_9_gram32_left.bind (run row21995Orientation.signs 102 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132a5b1b781b251a6b021303210a1b8a8b7a08773857132b781213071203210a8b7a0b275327132b781b251b6902130712032107385715380537053b05121505310) = box21995_9_gram33_run96 :=
  run_from_eq row21995Orientation.signs 32 70 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132a5b1b781b251a6b021303210a1b8a8b7a08773857132b781213071203210a8b7a0b275327132b781b251b6902130712032107385715380537053b05121505310 box21995_9_gram33_run0_eq (run_from_eq row21995Orientation.signs 32 38 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132 box21995_9_gram33_run32_eq (run_from_eq row21995Orientation.signs 32 6 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b286727532 box21995_9_gram33_run64_eq (box21995_9_gram33_run96_eq)))

private def box21995_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram33_run96 0 0 1 11 (74817066523810) false).map Grid.toRows)
private def box21995_9_gram33_left : Option (Grid 12) := box21995_9_gram33_leftRows.map Grid.ofRows
private theorem box21995_9_gram33_left_eq : splitChild? row21995Orientation.signs box21995_9_gram33_run96 0 0 1 11 (74817066523810) false = box21995_9_gram33_left := by decide +kernel

private def box21995_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram33_run96 0 0 1 11 (74817066523810) true).map Grid.toRows)
private def box21995_9_gram33_right : Option (Grid 12) := box21995_9_gram33_rightRows.map Grid.ofRows
private theorem box21995_9_gram33_right_eq : splitChild? row21995Orientation.signs box21995_9_gram33_run96 0 0 1 11 (74817066523810) true = box21995_9_gram33_right := by decide +kernel

private def box21995_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram33_left.bind (run row21995Orientation.signs 30 0x8621861081baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b142b1b4a1b690b21081baa1b8867561a4a16465b261b276b1b251b051a6b0))).map Grid.toRows)
private def box21995_9_gram34_run0 : Option (Grid 12) := box21995_9_gram34_run0Rows.map Grid.ofRows
private theorem box21995_9_gram34_run0_eq : (box21995_9_gram33_left.bind (run row21995Orientation.signs 30 0x8621861081baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b142b1b4a1b690b21081baa1b8867561a4a16465b261b276b1b251b051a6b0)) = box21995_9_gram34_run0 := by decide +kernel

private theorem box21995_9_gram34_run : box21995_9_gram33_left.bind (run row21995Orientation.signs 30 0x8621861081baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b142b1b4a1b690b21081baa1b8867561a4a16465b261b276b1b251b051a6b0) = box21995_9_gram34_run0 :=
  box21995_9_gram34_run0_eq

def box21995_9_gram34 : Tree 12 := .close 30 0x8621861081baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b142b1b4a1b690b21081baa1b8867561a4a16465b261b276b1b251b051a6b0
private theorem box21995_9_gram34_checked : box21995_9_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram34_run (by decide +kernel)

private def box21995_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram33_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164a8b1a6b186b184b142b140b1b4a1b690b46081baa1b8867561a4a1648253815365b261b276b185b18451b251b0514051a6b0))).map Grid.toRows)
private def box21995_9_gram35_run0 : Option (Grid 12) := box21995_9_gram35_run0Rows.map Grid.ofRows
private theorem box21995_9_gram35_run0_eq : (box21995_9_gram33_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164a8b1a6b186b184b142b140b1b4a1b690b46081baa1b8867561a4a1648253815365b261b276b185b18451b251b0514051a6b0)) = box21995_9_gram35_run0 := by decide +kernel

private def box21995_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram35_run0.bind (run row21995Orientation.signs 3 0x8621864084ba))).map Grid.toRows)
private def box21995_9_gram35_run32 : Option (Grid 12) := box21995_9_gram35_run32Rows.map Grid.ofRows
private theorem box21995_9_gram35_run32_eq : (box21995_9_gram35_run0.bind (run row21995Orientation.signs 3 0x8621864084ba)) = box21995_9_gram35_run32 := by decide +kernel

private theorem box21995_9_gram35_run : box21995_9_gram33_right.bind (run row21995Orientation.signs 35 0x8621864084ba81baa1b882a7a28761a4a264a164a8b1a6b186b184b142b140b1b4a1b690b46081baa1b8867561a4a1648253815365b261b276b185b18451b251b0514051a6b0) = box21995_9_gram35_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x8621864084ba81baa1b882a7a28761a4a264a164a8b1a6b186b184b142b140b1b4a1b690b46081baa1b8867561a4a1648253815365b261b276b185b18451b251b0514051a6b0 box21995_9_gram35_run0_eq (box21995_9_gram35_run32_eq)

def box21995_9_gram35 : Tree 12 := .close 35 0x8621864084ba81baa1b882a7a28761a4a264a164a8b1a6b186b184b142b140b1b4a1b690b46081baa1b8867561a4a1648253815365b261b276b185b18451b251b0514051a6b0
private theorem box21995_9_gram35_checked : box21995_9_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram35_run (by decide +kernel)

def box21995_9_gram33 : Tree 12 := .split 102 0x84ba54b1a0b1b4a1a051a58761a4a1647532a8b1a6b0b4607385a1647532a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a5b1a0b1a051a6b07385a16461b28672753276b1a5b1a0b1b251a051a6b02130a1648253a5b1a0b1a051a6b03210a1b8a8b77385a164b781a051a6b021303210a1b8a8b7a087a164705361b2a0b275327132a5b1b781b251a6b021303210a1b8a8b7a08773857132b781213071203210a8b7a0b275327132b781b251b6902130712032107385715380537053b05121505310 1 11 (74817066523810) box21995_9_gram34 box21995_9_gram35
private theorem box21995_9_gram33_checked : box21995_9_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram33_run box21995_9_gram33_left_eq box21995_9_gram33_right_eq box21995_9_gram34_checked box21995_9_gram35_checked

private def box21995_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram32_right.bind (run row21995Orientation.signs 9 0x7132b4607120321073857053b05121505310))).map Grid.toRows)
private def box21995_9_gram36_run0 : Option (Grid 12) := box21995_9_gram36_run0Rows.map Grid.ofRows
private theorem box21995_9_gram36_run0_eq : (box21995_9_gram32_right.bind (run row21995Orientation.signs 9 0x7132b4607120321073857053b05121505310)) = box21995_9_gram36_run0 := by decide +kernel

private theorem box21995_9_gram36_run : box21995_9_gram32_right.bind (run row21995Orientation.signs 9 0x7132b4607120321073857053b05121505310) = box21995_9_gram36_run0 :=
  box21995_9_gram36_run0_eq

private def box21995_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram36_run0 0 0 1 11 (74817066523810) false).map Grid.toRows)
private def box21995_9_gram36_left : Option (Grid 12) := box21995_9_gram36_leftRows.map Grid.ofRows
private theorem box21995_9_gram36_left_eq : splitChild? row21995Orientation.signs box21995_9_gram36_run0 0 0 1 11 (74817066523810) false = box21995_9_gram36_left := by decide +kernel

private def box21995_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram36_run0 0 0 1 11 (74817066523810) true).map Grid.toRows)
private def box21995_9_gram36_right : Option (Grid 12) := box21995_9_gram36_rightRows.map Grid.ofRows
private theorem box21995_9_gram36_right_eq : splitChild? row21995Orientation.signs box21995_9_gram36_run0 0 0 1 11 (74817066523810) true = box21995_9_gram36_right := by decide +kernel

private def box21995_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram36_left.bind (run row21995Orientation.signs 32 0xb094b0649083805340b1b481984194b0b4a0b460946084baa8b1a0b140b1b4a18451b4608475a16474b154b140b1a6b0b4a0b460a0b1405191b061b0b690a1b8a8b7a1b498b3a0b254b1b781b351b251b051b310))).map Grid.toRows)
private def box21995_9_gram37_run0 : Option (Grid 12) := box21995_9_gram37_run0Rows.map Grid.ofRows
private theorem box21995_9_gram37_run0_eq : (box21995_9_gram36_left.bind (run row21995Orientation.signs 32 0xb094b0649083805340b1b481984194b0b4a0b460946084baa8b1a0b140b1b4a18451b4608475a16474b154b140b1a6b0b4a0b460a0b1405191b061b0b690a1b8a8b7a1b498b3a0b254b1b781b351b251b051b310)) = box21995_9_gram37_run0 := by decide +kernel

private def box21995_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram37_run0.bind (run row21995Orientation.signs 10 0xb094b0649083805340b1b481984194b0b4a0b460))).map Grid.toRows)
private def box21995_9_gram37_run32 : Option (Grid 12) := box21995_9_gram37_run32Rows.map Grid.ofRows
private theorem box21995_9_gram37_run32_eq : (box21995_9_gram37_run0.bind (run row21995Orientation.signs 10 0xb094b0649083805340b1b481984194b0b4a0b460)) = box21995_9_gram37_run32 := by decide +kernel

private theorem box21995_9_gram37_run : box21995_9_gram36_left.bind (run row21995Orientation.signs 42 0xb094b0649083805340b1b481984194b0b4a0b460946084baa8b1a0b140b1b4a18451b4608475a16474b154b140b1a6b0b4a0b460a0b1405191b061b0b690a1b8a8b7a1b498b3a0b254b1b781b351b251b051b310) = box21995_9_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb094b0649083805340b1b481984194b0b4a0b460946084baa8b1a0b140b1b4a18451b4608475a16474b154b140b1a6b0b4a0b460a0b1405191b061b0b690a1b8a8b7a1b498b3a0b254b1b781b351b251b051b310 box21995_9_gram37_run0_eq (box21995_9_gram37_run32_eq)

def box21995_9_gram37 : Tree 12 := .close 42 0xb094b0649083805340b1b481984194b0b4a0b460946084baa8b1a0b140b1b4a18451b4608475a16474b154b140b1a6b0b4a0b460a0b1405191b061b0b690a1b8a8b7a1b498b3a0b254b1b781b351b251b051b310
private theorem box21995_9_gram37_checked : box21995_9_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram37_run (by decide +kernel)

private def box21995_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram36_right.bind (run row21995Orientation.signs 17 0xa3b8405154b1b690b460908398b3a3b2b690b310a8b78253805385b1b781b251b051))).map Grid.toRows)
private def box21995_9_gram38_run0 : Option (Grid 12) := box21995_9_gram38_run0Rows.map Grid.ofRows
private theorem box21995_9_gram38_run0_eq : (box21995_9_gram36_right.bind (run row21995Orientation.signs 17 0xa3b8405154b1b690b460908398b3a3b2b690b310a8b78253805385b1b781b251b051)) = box21995_9_gram38_run0 := by decide +kernel

private theorem box21995_9_gram38_run : box21995_9_gram36_right.bind (run row21995Orientation.signs 17 0xa3b8405154b1b690b460908398b3a3b2b690b310a8b78253805385b1b781b251b051) = box21995_9_gram38_run0 :=
  box21995_9_gram38_run0_eq

private def box21995_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram38_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram38_left : Option (Grid 12) := box21995_9_gram38_leftRows.map Grid.ofRows
private theorem box21995_9_gram38_left_eq : splitChild? row21995Orientation.signs box21995_9_gram38_run0 0 0 0 5 (180616047530427) false = box21995_9_gram38_left := by decide +kernel

private def box21995_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram38_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram38_right : Option (Grid 12) := box21995_9_gram38_rightRows.map Grid.ofRows
private theorem box21995_9_gram38_right_eq : splitChild? row21995Orientation.signs box21995_9_gram38_run0 0 0 0 5 (180616047530427) true = box21995_9_gram38_right := by decide +kernel

private def box21995_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram38_left.bind (run row21995Orientation.signs 27 0xb62161b061a4a6b0b690a1b8a8b790838153b732a0b1b781a1b8a1877385a1b498b3a8b2a0b27132b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_9_gram39_run0 : Option (Grid 12) := box21995_9_gram39_run0Rows.map Grid.ofRows
private theorem box21995_9_gram39_run0_eq : (box21995_9_gram38_left.bind (run row21995Orientation.signs 27 0xb62161b061a4a6b0b690a1b8a8b790838153b732a0b1b781a1b8a1877385a1b498b3a8b2a0b27132b351b251b051b460325021505310)) = box21995_9_gram39_run0 := by decide +kernel

private theorem box21995_9_gram39_run : box21995_9_gram38_left.bind (run row21995Orientation.signs 27 0xb62161b061a4a6b0b690a1b8a8b790838153b732a0b1b781a1b8a1877385a1b498b3a8b2a0b27132b351b251b051b460325021505310) = box21995_9_gram39_run0 :=
  box21995_9_gram39_run0_eq

def box21995_9_gram39 : Tree 12 := .close 27 0xb62161b061a4a6b0b690a1b8a8b790838153b732a0b1b781a1b8a1877385a1b498b3a8b2a0b27132b351b251b051b460325021505310
private theorem box21995_9_gram39_checked : box21995_9_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram39_run (by decide +kernel)

private def box21995_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram38_right.bind (run row21995Orientation.signs 31 0xb62161b0b69061a49083a6b0b690a1b8a8b798b39083a0b1b7817120b310a1b8a1b498b38053a8b2a0b2a1327132a2b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_9_gram40_run0 : Option (Grid 12) := box21995_9_gram40_run0Rows.map Grid.ofRows
private theorem box21995_9_gram40_run0_eq : (box21995_9_gram38_right.bind (run row21995Orientation.signs 31 0xb62161b0b69061a49083a6b0b690a1b8a8b798b39083a0b1b7817120b310a1b8a1b498b38053a8b2a0b2a1327132a2b1b351b251b051b460325021505310)) = box21995_9_gram40_run0 := by decide +kernel

private theorem box21995_9_gram40_run : box21995_9_gram38_right.bind (run row21995Orientation.signs 31 0xb62161b0b69061a49083a6b0b690a1b8a8b798b39083a0b1b7817120b310a1b8a1b498b38053a8b2a0b2a1327132a2b1b351b251b051b460325021505310) = box21995_9_gram40_run0 :=
  box21995_9_gram40_run0_eq

def box21995_9_gram40 : Tree 12 := .close 31 0xb62161b0b69061a49083a6b0b690a1b8a8b798b39083a0b1b7817120b310a1b8a1b498b38053a8b2a0b2a1327132a2b1b351b251b051b460325021505310
private theorem box21995_9_gram40_checked : box21995_9_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram40_run (by decide +kernel)

def box21995_9_gram38 : Tree 12 := .split 17 0xa3b8405154b1b690b460908398b3a3b2b690b310a8b78253805385b1b781b251b051 0 5 (180616047530427) box21995_9_gram39 box21995_9_gram40
private theorem box21995_9_gram38_checked : box21995_9_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram38_run box21995_9_gram38_left_eq box21995_9_gram38_right_eq box21995_9_gram39_checked box21995_9_gram40_checked

def box21995_9_gram36 : Tree 12 := .split 9 0x7132b4607120321073857053b05121505310 1 11 (74817066523810) box21995_9_gram37 box21995_9_gram38
private theorem box21995_9_gram36_checked : box21995_9_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram36_run box21995_9_gram36_left_eq box21995_9_gram36_right_eq box21995_9_gram37_checked box21995_9_gram38_checked

def box21995_9_gram32 : Tree 12 := .split 4 0xb690b720b251b051 0 5 (175242808594945) box21995_9_gram33 box21995_9_gram36
theorem box21995_9_gram32_checked : box21995_9_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram32_run box21995_9_gram32_left_eq box21995_9_gram32_right_eq box21995_9_gram33_checked box21995_9_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
