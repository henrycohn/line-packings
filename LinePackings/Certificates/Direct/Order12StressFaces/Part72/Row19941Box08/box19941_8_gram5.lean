module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_8_gram5_run0 : Option (Grid 12) := box19941_8_gram5_run0Rows.map Grid.ofRows
private theorem box19941_8_gram5_run0_eq : (box19941_8_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_8_gram5_run0 := by decide +kernel

private theorem box19941_8_gram5_run : box19941_8_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_8_gram5_run0 :=
  box19941_8_gram5_run0_eq

private def box19941_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram5_run0 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram5_left : Option (Grid 12) := box19941_8_gram5_leftRows.map Grid.ofRows
private theorem box19941_8_gram5_left_eq : splitChild? row19941Orientation.signs box19941_8_gram5_run0 0 0 4 11 (64791291125860) false = box19941_8_gram5_left := by decide +kernel

private def box19941_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram5_run0 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram5_right : Option (Grid 12) := box19941_8_gram5_rightRows.map Grid.ofRows
private theorem box19941_8_gram5_right_eq : splitChild? row19941Orientation.signs box19941_8_gram5_run0 0 0 4 11 (64791291125860) true = box19941_8_gram5_right := by decide +kernel

private theorem box19941_8_gram6_run : box19941_8_gram5_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram5_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram5_left

private def box19941_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram5_left 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram6_left : Option (Grid 12) := box19941_8_gram6_leftRows.map Grid.ofRows
private theorem box19941_8_gram6_left_eq : splitChild? row19941Orientation.signs box19941_8_gram5_left 0 0 1 11 (41348115526885) false = box19941_8_gram6_left := by decide +kernel

private def box19941_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram5_left 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram6_right : Option (Grid 12) := box19941_8_gram6_rightRows.map Grid.ofRows
private theorem box19941_8_gram6_right_eq : splitChild? row19941Orientation.signs box19941_8_gram5_left 0 0 1 11 (41348115526885) true = box19941_8_gram6_right := by decide +kernel

private def box19941_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram6_left.bind (run row19941Orientation.signs 4 0x74bab652b731b031))).map Grid.toRows)
private def box19941_8_gram7_run0 : Option (Grid 12) := box19941_8_gram7_run0Rows.map Grid.ofRows
private theorem box19941_8_gram7_run0_eq : (box19941_8_gram6_left.bind (run row19941Orientation.signs 4 0x74bab652b731b031)) = box19941_8_gram7_run0 := by decide +kernel

private theorem box19941_8_gram7_run : box19941_8_gram6_left.bind (run row19941Orientation.signs 4 0x74bab652b731b031) = box19941_8_gram7_run0 :=
  box19941_8_gram7_run0_eq

private def box19941_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram7_run0 0 0 3 11 (-182007169120736) false).map Grid.toRows)
private def box19941_8_gram7_left : Option (Grid 12) := box19941_8_gram7_leftRows.map Grid.ofRows
private theorem box19941_8_gram7_left_eq : splitChild? row19941Orientation.signs box19941_8_gram7_run0 0 0 3 11 (-182007169120736) false = box19941_8_gram7_left := by decide +kernel

private def box19941_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram7_run0 0 0 3 11 (-182007169120736) true).map Grid.toRows)
private def box19941_8_gram7_right : Option (Grid 12) := box19941_8_gram7_rightRows.map Grid.ofRows
private theorem box19941_8_gram7_right_eq : splitChild? row19941Orientation.signs box19941_8_gram7_run0 0 0 3 11 (-182007169120736) true = box19941_8_gram7_right := by decide +kernel

private def box19941_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram7_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram8_run0 : Option (Grid 12) := box19941_8_gram8_run0Rows.map Grid.ofRows
private theorem box19941_8_gram8_run0_eq : (box19941_8_gram7_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram8_run0 := by decide +kernel

private theorem box19941_8_gram8_run : box19941_8_gram7_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram8_run0 :=
  box19941_8_gram8_run0_eq

def box19941_8_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram8_checked : box19941_8_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram8_run (by decide +kernel)

private def box19941_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram7_right.bind (run row19941Orientation.signs 13 0xb07370b1b07370b1b07370b1b07370b1b0737083817387b381b3))).map Grid.toRows)
private def box19941_8_gram9_run0 : Option (Grid 12) := box19941_8_gram9_run0Rows.map Grid.ofRows
private theorem box19941_8_gram9_run0_eq : (box19941_8_gram7_right.bind (run row19941Orientation.signs 13 0xb07370b1b07370b1b07370b1b07370b1b0737083817387b381b3)) = box19941_8_gram9_run0 := by decide +kernel

private theorem box19941_8_gram9_run : box19941_8_gram7_right.bind (run row19941Orientation.signs 13 0xb07370b1b07370b1b07370b1b07370b1b0737083817387b381b3) = box19941_8_gram9_run0 :=
  box19941_8_gram9_run0_eq

private def box19941_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram9_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram9_left : Option (Grid 12) := box19941_8_gram9_leftRows.map Grid.ofRows
private theorem box19941_8_gram9_left_eq : splitChild? row19941Orientation.signs box19941_8_gram9_run0 0 0 4 11 (41348115526885) false = box19941_8_gram9_left := by decide +kernel

private def box19941_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram9_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram9_right : Option (Grid 12) := box19941_8_gram9_rightRows.map Grid.ofRows
private theorem box19941_8_gram9_right_eq : splitChild? row19941Orientation.signs box19941_8_gram9_run0 0 0 4 11 (41348115526885) true = box19941_8_gram9_right := by decide +kernel

private theorem box19941_8_gram10_run : box19941_8_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram9_left

private def box19941_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram9_left 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram10_left : Option (Grid 12) := box19941_8_gram10_leftRows.map Grid.ofRows
private theorem box19941_8_gram10_left_eq : splitChild? row19941Orientation.signs box19941_8_gram9_left 0 0 1 11 (29626527727397) false = box19941_8_gram10_left := by decide +kernel

private def box19941_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram9_left 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram10_right : Option (Grid 12) := box19941_8_gram10_rightRows.map Grid.ofRows
private theorem box19941_8_gram10_right_eq : splitChild? row19941Orientation.signs box19941_8_gram9_left 0 0 1 11 (29626527727397) true = box19941_8_gram10_right := by decide +kernel

private def box19941_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram10_left.bind (run row19941Orientation.signs 32 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b96421535362b6526152b0526052653264b163b140b1b671b251b051502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_8_gram11_run0 : Option (Grid 12) := box19941_8_gram11_run0Rows.map Grid.ofRows
private theorem box19941_8_gram11_run0_eq : (box19941_8_gram10_left.bind (run row19941Orientation.signs 32 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b96421535362b6526152b0526052653264b163b140b1b671b251b051502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031)) = box19941_8_gram11_run0 := by decide +kernel

private def box19941_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram11_run0.bind (run row19941Orientation.signs 26 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b964))).map Grid.toRows)
private def box19941_8_gram11_run32 : Option (Grid 12) := box19941_8_gram11_run32Rows.map Grid.ofRows
private theorem box19941_8_gram11_run32_eq : (box19941_8_gram11_run0.bind (run row19941Orientation.signs 26 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b964)) = box19941_8_gram11_run32 := by decide +kernel

private theorem box19941_8_gram11_run : box19941_8_gram10_left.bind (run row19941Orientation.signs 58 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b96421535362b6526152b0526052653264b163b140b1b671b251b051502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031) = box19941_8_gram11_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b96421535362b6526152b0526052653264b163b140b1b671b251b051502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031 box19941_8_gram11_run0_eq (box19941_8_gram11_run32_eq)

def box19941_8_gram11 : Tree 12 := .close 58 0x8096908660b48694809490849062b052605264b160b140b1b25192319031502186b084b0b6802130321093b861b486949184b96421535362b6526152b0526052653264b163b140b1b671b251b051502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031
private theorem box19941_8_gram11_checked : box19941_8_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram11_run (by decide +kernel)

private def box19941_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram10_right.bind (run row19941Orientation.signs 26 0x8094906292719761726121309184976481b364b184b06120321074ba61b460b42153b65274b164b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_8_gram12_run0 : Option (Grid 12) := box19941_8_gram12_run0Rows.map Grid.ofRows
private theorem box19941_8_gram12_run0_eq : (box19941_8_gram10_right.bind (run row19941Orientation.signs 26 0x8094906292719761726121309184976481b364b184b06120321074ba61b460b42153b65274b164b153b140b1b671b251b731b031)) = box19941_8_gram12_run0 := by decide +kernel

private theorem box19941_8_gram12_run : box19941_8_gram10_right.bind (run row19941Orientation.signs 26 0x8094906292719761726121309184976481b364b184b06120321074ba61b460b42153b65274b164b153b140b1b671b251b731b031) = box19941_8_gram12_run0 :=
  box19941_8_gram12_run0_eq

def box19941_8_gram12 : Tree 12 := .close 26 0x8094906292719761726121309184976481b364b184b06120321074ba61b460b42153b65274b164b153b140b1b671b251b731b031
private theorem box19941_8_gram12_checked : box19941_8_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram12_run (by decide +kernel)

def box19941_8_gram10 : Tree 12 := .split 0 0x0 1 11 (29626527727397) box19941_8_gram11 box19941_8_gram12
private theorem box19941_8_gram10_checked : box19941_8_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram10_run box19941_8_gram10_left_eq box19941_8_gram10_right_eq box19941_8_gram11_checked box19941_8_gram12_checked

private def box19941_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_8_gram13_run0 : Option (Grid 12) := box19941_8_gram13_run0Rows.map Grid.ofRows
private theorem box19941_8_gram13_run0_eq : (box19941_8_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1)) = box19941_8_gram13_run0 := by decide +kernel

private theorem box19941_8_gram13_run : box19941_8_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1) = box19941_8_gram13_run0 :=
  box19941_8_gram13_run0_eq

def box19941_8_gram13 : Tree 12 := .close 7 0xba71b74174ba71baa1b4b7a474b1
private theorem box19941_8_gram13_checked : box19941_8_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram13_run (by decide +kernel)

def box19941_8_gram9 : Tree 12 := .split 13 0xb07370b1b07370b1b07370b1b07370b1b0737083817387b381b3 4 11 (41348115526885) box19941_8_gram10 box19941_8_gram13
private theorem box19941_8_gram9_checked : box19941_8_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram9_run box19941_8_gram9_left_eq box19941_8_gram9_right_eq box19941_8_gram10_checked box19941_8_gram13_checked

def box19941_8_gram7 : Tree 12 := .split 4 0x74bab652b731b031 3 11 (-182007169120736) box19941_8_gram8 box19941_8_gram9
private theorem box19941_8_gram7_checked : box19941_8_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram7_run box19941_8_gram7_left_eq box19941_8_gram7_right_eq box19941_8_gram8_checked box19941_8_gram9_checked

private def box19941_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram6_right.bind (run row19941Orientation.signs 32 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b7637561b460b487b381b38173b07321535362b6526052653264b143b17081b671b251b3417531b03140315021213063206120321087b381b36153215353b143b1b731))).map Grid.toRows)
private def box19941_8_gram14_run0 : Option (Grid 12) := box19941_8_gram14_run0Rows.map Grid.ofRows
private theorem box19941_8_gram14_run0_eq : (box19941_8_gram6_right.bind (run row19941Orientation.signs 32 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b7637561b460b487b381b38173b07321535362b6526052653264b143b17081b671b251b3417531b03140315021213063206120321087b381b36153215353b143b1b731)) = box19941_8_gram14_run0 := by decide +kernel

private def box19941_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram14_run0.bind (run row19941Orientation.signs 19 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b76375))).map Grid.toRows)
private def box19941_8_gram14_run32 : Option (Grid 12) := box19941_8_gram14_run32Rows.map Grid.ofRows
private theorem box19941_8_gram14_run32_eq : (box19941_8_gram14_run0.bind (run row19941Orientation.signs 19 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b76375)) = box19941_8_gram14_run32 := by decide +kernel

private theorem box19941_8_gram14_run : box19941_8_gram6_right.bind (run row19941Orientation.signs 51 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b7637561b460b487b381b38173b07321535362b6526052653264b143b17081b671b251b3417531b03140315021213063206120321087b381b36153215353b143b1b731) = box19941_8_gram14_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b7637561b460b487b381b38173b07321535362b6526052653264b143b17081b671b251b3417531b03140315021213063206120321087b381b36153215353b143b1b731 box19941_8_gram14_run0_eq (box19941_8_gram14_run32_eq)

def box19941_8_gram14 : Tree 12 := .close 51 0x649886a784968694a8b387b3a6535362653264b1b67186716351b34184b061203210a3b7637561b460b487b381b38173b07321535362b6526052653264b143b17081b671b251b3417531b03140315021213063206120321087b381b36153215353b143b1b731
private theorem box19941_8_gram14_checked : box19941_8_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram14_run (by decide +kernel)

def box19941_8_gram6 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram7 box19941_8_gram14
private theorem box19941_8_gram6_checked : box19941_8_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram6_run box19941_8_gram6_left_eq box19941_8_gram6_right_eq box19941_8_gram7_checked box19941_8_gram14_checked

private def box19941_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4))).map Grid.toRows)
private def box19941_8_gram15_run0 : Option (Grid 12) := box19941_8_gram15_run0Rows.map Grid.ofRows
private theorem box19941_8_gram15_run0_eq : (box19941_8_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4)) = box19941_8_gram15_run0 := by decide +kernel

private theorem box19941_8_gram15_run : box19941_8_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4) = box19941_8_gram15_run0 :=
  box19941_8_gram15_run0_eq

def box19941_8_gram15 : Tree 12 := .close 8 0xb1a4b174a17474b1b47174ba71baa1b4
private theorem box19941_8_gram15_checked : box19941_8_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram15_run (by decide +kernel)

def box19941_8_gram5 : Tree 12 := .split 1 0xb731 4 11 (64791291125860) box19941_8_gram6 box19941_8_gram15
theorem box19941_8_gram5_checked : box19941_8_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram5_run box19941_8_gram5_left_eq box19941_8_gram5_right_eq box19941_8_gram6_checked box19941_8_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
