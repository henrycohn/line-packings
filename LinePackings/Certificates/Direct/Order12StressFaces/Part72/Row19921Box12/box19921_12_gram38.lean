module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

/-! # Gram checks for row 19921 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram0_right.bind (run row19921Orientation.signs 19 0x4231502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19921_12_gram38_run0 : Option (Grid 12) := box19921_12_gram38_run0Rows.map Grid.ofRows
private theorem box19921_12_gram38_run0_eq : (box19921_12_gram0_right.bind (run row19921Orientation.signs 19 0x4231502121303210215321303210215321303210215321303210215321303210215321303210)) = box19921_12_gram38_run0 := by decide +kernel

private theorem box19921_12_gram38_run : box19921_12_gram0_right.bind (run row19921Orientation.signs 19 0x4231502121303210215321303210215321303210215321303210215321303210215321303210) = box19921_12_gram38_run0 :=
  box19921_12_gram38_run0_eq

private def box19921_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram38_run0 0 0 1 11 (159407277986785) false).map Grid.toRows)
private def box19921_12_gram38_left : Option (Grid 12) := box19921_12_gram38_leftRows.map Grid.ofRows
private theorem box19921_12_gram38_left_eq : splitChild? row19921Orientation.signs box19921_12_gram38_run0 0 0 1 11 (159407277986785) false = box19921_12_gram38_left := by decide +kernel

private def box19921_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram38_run0 0 0 1 11 (159407277986785) true).map Grid.toRows)
private def box19921_12_gram38_right : Option (Grid 12) := box19921_12_gram38_rightRows.map Grid.ofRows
private theorem box19921_12_gram38_right_eq : splitChild? row19921Orientation.signs box19921_12_gram38_run0 0 0 1 11 (159407277986785) true = box19921_12_gram38_right := by decide +kernel

private theorem box19921_12_gram39_run : box19921_12_gram38_left.bind (run row19921Orientation.signs 0 0x0) = box19921_12_gram38_left :=
  run_from_zero row19921Orientation.signs 0 box19921_12_gram38_left

private def box19921_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram38_left 0 0 3 11 (-86954932784207) false).map Grid.toRows)
private def box19921_12_gram39_left : Option (Grid 12) := box19921_12_gram39_leftRows.map Grid.ofRows
private theorem box19921_12_gram39_left_eq : splitChild? row19921Orientation.signs box19921_12_gram38_left 0 0 3 11 (-86954932784207) false = box19921_12_gram39_left := by decide +kernel

private def box19921_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram38_left 0 0 3 11 (-86954932784207) true).map Grid.toRows)
private def box19921_12_gram39_right : Option (Grid 12) := box19921_12_gram39_rightRows.map Grid.ofRows
private theorem box19921_12_gram39_right_eq : splitChild? row19921Orientation.signs box19921_12_gram38_left 0 0 3 11 (-86954932784207) true = box19921_12_gram39_right := by decide +kernel

private def box19921_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram39_left.bind (run row19921Orientation.signs 26 0xa3b7b3a7a5b3a1b3a1836152b47163a8a3b7b3a786b9b9a8a3b7b3a7a8b381b371b3a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box19921_12_gram40_run0 : Option (Grid 12) := box19921_12_gram40_run0Rows.map Grid.ofRows
private theorem box19921_12_gram40_run0_eq : (box19921_12_gram39_left.bind (run row19921Orientation.signs 26 0xa3b7b3a7a5b3a1b3a1836152b47163a8a3b7b3a786b9b9a8a3b7b3a7a8b381b371b3a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7)) = box19921_12_gram40_run0 := by decide +kernel

private theorem box19921_12_gram40_run : box19921_12_gram39_left.bind (run row19921Orientation.signs 26 0xa3b7b3a7a5b3a1b3a1836152b47163a8a3b7b3a786b9b9a8a3b7b3a7a8b381b371b3a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7) = box19921_12_gram40_run0 :=
  box19921_12_gram40_run0_eq

private def box19921_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram40_run0 0 0 1 11 (137270758569730) false).map Grid.toRows)
private def box19921_12_gram40_left : Option (Grid 12) := box19921_12_gram40_leftRows.map Grid.ofRows
private theorem box19921_12_gram40_left_eq : splitChild? row19921Orientation.signs box19921_12_gram40_run0 0 0 1 11 (137270758569730) false = box19921_12_gram40_left := by decide +kernel

private def box19921_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram40_run0 0 0 1 11 (137270758569730) true).map Grid.toRows)
private def box19921_12_gram40_right : Option (Grid 12) := box19921_12_gram40_rightRows.map Grid.ofRows
private theorem box19921_12_gram40_right_eq : splitChild? row19921Orientation.signs box19921_12_gram40_run0 0 0 1 11 (137270758569730) true = box19921_12_gram40_right := by decide +kernel

private def box19921_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram40_left.bind (run row19921Orientation.signs 15 0x61b5653263b163b061a4608164b061a4b4a164b0a1b3605250b1b4a1b031))).map Grid.toRows)
private def box19921_12_gram41_run0 : Option (Grid 12) := box19921_12_gram41_run0Rows.map Grid.ofRows
private theorem box19921_12_gram41_run0_eq : (box19921_12_gram40_left.bind (run row19921Orientation.signs 15 0x61b5653263b163b061a4608164b061a4b4a164b0a1b3605250b1b4a1b031)) = box19921_12_gram41_run0 := by decide +kernel

private theorem box19921_12_gram41_run : box19921_12_gram40_left.bind (run row19921Orientation.signs 15 0x61b5653263b163b061a4608164b061a4b4a164b0a1b3605250b1b4a1b031) = box19921_12_gram41_run0 :=
  box19921_12_gram41_run0_eq

private def box19921_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram41_run0 0 0 1 11 (126202498861203) false).map Grid.toRows)
private def box19921_12_gram41_left : Option (Grid 12) := box19921_12_gram41_leftRows.map Grid.ofRows
private theorem box19921_12_gram41_left_eq : splitChild? row19921Orientation.signs box19921_12_gram41_run0 0 0 1 11 (126202498861203) false = box19921_12_gram41_left := by decide +kernel

private def box19921_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram41_run0 0 0 1 11 (126202498861203) true).map Grid.toRows)
private def box19921_12_gram41_right : Option (Grid 12) := box19921_12_gram41_rightRows.map Grid.ofRows
private theorem box19921_12_gram41_right_eq : splitChild? row19921Orientation.signs box19921_12_gram41_run0 0 0 1 11 (126202498861203) true = box19921_12_gram41_right := by decide +kernel

private def box19921_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram41_left.bind (run row19921Orientation.signs 32 0x653265b132616321613021306310321061b561a421a4a263a2536052653265b164b163b142b160b1b4a163b02130321042a661b561a4a5b3a1b3a263b253a25321536052653264b163b153b150b1b4a1b031))).map Grid.toRows)
private def box19921_12_gram42_run0 : Option (Grid 12) := box19921_12_gram42_run0Rows.map Grid.ofRows
private theorem box19921_12_gram42_run0_eq : (box19921_12_gram41_left.bind (run row19921Orientation.signs 32 0x653265b132616321613021306310321061b561a421a4a263a2536052653265b164b163b142b160b1b4a163b02130321042a661b561a4a5b3a1b3a263b253a25321536052653264b163b153b150b1b4a1b031)) = box19921_12_gram42_run0 := by decide +kernel

private def box19921_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram42_run0.bind (run row19921Orientation.signs 9 0x653265b132616321613021306310321061b5))).map Grid.toRows)
private def box19921_12_gram42_run32 : Option (Grid 12) := box19921_12_gram42_run32Rows.map Grid.ofRows
private theorem box19921_12_gram42_run32_eq : (box19921_12_gram42_run0.bind (run row19921Orientation.signs 9 0x653265b132616321613021306310321061b5)) = box19921_12_gram42_run32 := by decide +kernel

private theorem box19921_12_gram42_run : box19921_12_gram41_left.bind (run row19921Orientation.signs 41 0x653265b132616321613021306310321061b561a421a4a263a2536052653265b164b163b142b160b1b4a163b02130321042a661b561a4a5b3a1b3a263b253a25321536052653264b163b153b150b1b4a1b031) = box19921_12_gram42_run32 :=
  run_from_eq row19921Orientation.signs 32 9 0x653265b132616321613021306310321061b561a421a4a263a2536052653265b164b163b142b160b1b4a163b02130321042a661b561a4a5b3a1b3a263b253a25321536052653264b163b153b150b1b4a1b031 box19921_12_gram42_run0_eq (box19921_12_gram42_run32_eq)

def box19921_12_gram42 : Tree 12 := .close 41 0x653265b132616321613021306310321061b561a421a4a263a2536052653265b164b163b142b160b1b4a163b02130321042a661b561a4a5b3a1b3a263b253a25321536052653264b163b153b150b1b4a1b031
private theorem box19921_12_gram42_checked : box19921_12_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram42_run (by decide +kernel)

private def box19921_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram41_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_12_gram43_run0 : Option (Grid 12) := box19921_12_gram43_run0Rows.map Grid.ofRows
private theorem box19921_12_gram43_run0_eq : (box19921_12_gram41_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_12_gram43_run0 := by decide +kernel

private theorem box19921_12_gram43_run : box19921_12_gram41_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_12_gram43_run0 :=
  box19921_12_gram43_run0_eq

def box19921_12_gram43 : Tree 12 := .close 1 0xb031
private theorem box19921_12_gram43_checked : box19921_12_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram43_run (by decide +kernel)

def box19921_12_gram41 : Tree 12 := .split 15 0x61b5653263b163b061a4608164b061a4b4a164b0a1b3605250b1b4a1b031 1 11 (126202498861203) box19921_12_gram42 box19921_12_gram43
private theorem box19921_12_gram41_checked : box19921_12_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram41_run box19921_12_gram41_left_eq box19921_12_gram41_right_eq box19921_12_gram42_checked box19921_12_gram43_checked

private def box19921_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram40_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_12_gram44_run0 : Option (Grid 12) := box19921_12_gram44_run0Rows.map Grid.ofRows
private theorem box19921_12_gram44_run0_eq : (box19921_12_gram40_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_12_gram44_run0 := by decide +kernel

private theorem box19921_12_gram44_run : box19921_12_gram40_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_12_gram44_run0 :=
  box19921_12_gram44_run0_eq

def box19921_12_gram44 : Tree 12 := .close 1 0xb031
private theorem box19921_12_gram44_checked : box19921_12_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram44_run (by decide +kernel)

def box19921_12_gram40 : Tree 12 := .split 26 0xa3b7b3a7a5b3a1b3a1836152b47163a8a3b7b3a786b9b9a8a3b7b3a7a8b381b371b3a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7 1 11 (137270758569730) box19921_12_gram41 box19921_12_gram44
private theorem box19921_12_gram40_checked : box19921_12_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram40_run box19921_12_gram40_left_eq box19921_12_gram40_right_eq box19921_12_gram41_checked box19921_12_gram44_checked

private def box19921_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram39_right.bind (run row19921Orientation.signs 2 0x72a3a3b7))).map Grid.toRows)
private def box19921_12_gram45_run0 : Option (Grid 12) := box19921_12_gram45_run0Rows.map Grid.ofRows
private theorem box19921_12_gram45_run0_eq : (box19921_12_gram39_right.bind (run row19921Orientation.signs 2 0x72a3a3b7)) = box19921_12_gram45_run0 := by decide +kernel

private theorem box19921_12_gram45_run : box19921_12_gram39_right.bind (run row19921Orientation.signs 2 0x72a3a3b7) = box19921_12_gram45_run0 :=
  box19921_12_gram45_run0_eq

private def box19921_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram45_run0 0 0 1 11 (137270758569730) false).map Grid.toRows)
private def box19921_12_gram45_left : Option (Grid 12) := box19921_12_gram45_leftRows.map Grid.ofRows
private theorem box19921_12_gram45_left_eq : splitChild? row19921Orientation.signs box19921_12_gram45_run0 0 0 1 11 (137270758569730) false = box19921_12_gram45_left := by decide +kernel

private def box19921_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram45_run0 0 0 1 11 (137270758569730) true).map Grid.toRows)
private def box19921_12_gram45_right : Option (Grid 12) := box19921_12_gram45_rightRows.map Grid.ofRows
private theorem box19921_12_gram45_right_eq : splitChild? row19921Orientation.signs box19921_12_gram45_run0 0 0 1 11 (137270758569730) true = box19921_12_gram45_right := by decide +kernel

private def box19921_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram45_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_12_gram46_run0 : Option (Grid 12) := box19921_12_gram46_run0Rows.map Grid.ofRows
private theorem box19921_12_gram46_run0_eq : (box19921_12_gram45_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_12_gram46_run0 := by decide +kernel

private theorem box19921_12_gram46_run : box19921_12_gram45_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_12_gram46_run0 :=
  box19921_12_gram46_run0_eq

private def box19921_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram46_run0 0 0 3 11 (-72790051431308) false).map Grid.toRows)
private def box19921_12_gram46_left : Option (Grid 12) := box19921_12_gram46_leftRows.map Grid.ofRows
private theorem box19921_12_gram46_left_eq : splitChild? row19921Orientation.signs box19921_12_gram46_run0 0 0 3 11 (-72790051431308) false = box19921_12_gram46_left := by decide +kernel

private def box19921_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram46_run0 0 0 3 11 (-72790051431308) true).map Grid.toRows)
private def box19921_12_gram46_right : Option (Grid 12) := box19921_12_gram46_rightRows.map Grid.ofRows
private theorem box19921_12_gram46_right_eq : splitChild? row19921Orientation.signs box19921_12_gram46_run0 0 0 3 11 (-72790051431308) true = box19921_12_gram46_right := by decide +kernel

private def box19921_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram46_left.bind (run row19921Orientation.signs 9 0x615286b965b270b863a8a3b7a8b387b3b253))).map Grid.toRows)
private def box19921_12_gram47_run0 : Option (Grid 12) := box19921_12_gram47_run0Rows.map Grid.ofRows
private theorem box19921_12_gram47_run0_eq : (box19921_12_gram46_left.bind (run row19921Orientation.signs 9 0x615286b965b270b863a8a3b7a8b387b3b253)) = box19921_12_gram47_run0 := by decide +kernel

private theorem box19921_12_gram47_run : box19921_12_gram46_left.bind (run row19921Orientation.signs 9 0x615286b965b270b863a8a3b7a8b387b3b253) = box19921_12_gram47_run0 :=
  box19921_12_gram47_run0_eq

private def box19921_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram47_run0 0 0 1 11 (126202498861203) false).map Grid.toRows)
private def box19921_12_gram47_left : Option (Grid 12) := box19921_12_gram47_leftRows.map Grid.ofRows
private theorem box19921_12_gram47_left_eq : splitChild? row19921Orientation.signs box19921_12_gram47_run0 0 0 1 11 (126202498861203) false = box19921_12_gram47_left := by decide +kernel

private def box19921_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram47_run0 0 0 1 11 (126202498861203) true).map Grid.toRows)
private def box19921_12_gram47_right : Option (Grid 12) := box19921_12_gram47_rightRows.map Grid.ofRows
private theorem box19921_12_gram47_right_eq : splitChild? row19921Orientation.signs box19921_12_gram47_run0 0 0 1 11 (126202498861203) true = box19921_12_gram47_right := by decide +kernel

private def box19921_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram47_left.bind (run row19921Orientation.signs 4 0x63b22130321021b5))).map Grid.toRows)
private def box19921_12_gram48_run0 : Option (Grid 12) := box19921_12_gram48_run0Rows.map Grid.ofRows
private theorem box19921_12_gram48_run0_eq : (box19921_12_gram47_left.bind (run row19921Orientation.signs 4 0x63b22130321021b5)) = box19921_12_gram48_run0 := by decide +kernel

private theorem box19921_12_gram48_run : box19921_12_gram47_left.bind (run row19921Orientation.signs 4 0x63b22130321021b5) = box19921_12_gram48_run0 :=
  box19921_12_gram48_run0_eq

private def box19921_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram48_run0 0 0 3 11 (-79872492107758) false).map Grid.toRows)
private def box19921_12_gram48_left : Option (Grid 12) := box19921_12_gram48_leftRows.map Grid.ofRows
private theorem box19921_12_gram48_left_eq : splitChild? row19921Orientation.signs box19921_12_gram48_run0 0 0 3 11 (-79872492107758) false = box19921_12_gram48_left := by decide +kernel

private def box19921_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram48_run0 0 0 3 11 (-79872492107758) true).map Grid.toRows)
private def box19921_12_gram48_right : Option (Grid 12) := box19921_12_gram48_rightRows.map Grid.ofRows
private theorem box19921_12_gram48_right_eq : splitChild? row19921Orientation.signs box19921_12_gram48_run0 0 0 3 11 (-79872492107758) true = box19921_12_gram48_right := by decide +kernel

private def box19921_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram48_left.bind (run row19921Orientation.signs 32 0x61a464b161a464b161b2b4806180213032106032608121b561a4a1b361b38073b25363b264b02130321086b9b9a8a3b7a1b521b5a8b387b3a5b381b370b3b073b25360323210))).map Grid.toRows)
private def box19921_12_gram49_run0 : Option (Grid 12) := box19921_12_gram49_run0Rows.map Grid.ofRows
private theorem box19921_12_gram49_run0_eq : (box19921_12_gram48_left.bind (run row19921Orientation.signs 32 0x61a464b161a464b161b2b4806180213032106032608121b561a4a1b361b38073b25363b264b02130321086b9b9a8a3b7a1b521b5a8b387b3a5b381b370b3b073b25360323210)) = box19921_12_gram49_run0 := by decide +kernel

private def box19921_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram49_run0.bind (run row19921Orientation.signs 3 0x61a464b161a4))).map Grid.toRows)
private def box19921_12_gram49_run32 : Option (Grid 12) := box19921_12_gram49_run32Rows.map Grid.ofRows
private theorem box19921_12_gram49_run32_eq : (box19921_12_gram49_run0.bind (run row19921Orientation.signs 3 0x61a464b161a4)) = box19921_12_gram49_run32 := by decide +kernel

private theorem box19921_12_gram49_run : box19921_12_gram48_left.bind (run row19921Orientation.signs 35 0x61a464b161a464b161b2b4806180213032106032608121b561a4a1b361b38073b25363b264b02130321086b9b9a8a3b7a1b521b5a8b387b3a5b381b370b3b073b25360323210) = box19921_12_gram49_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x61a464b161a464b161b2b4806180213032106032608121b561a4a1b361b38073b25363b264b02130321086b9b9a8a3b7a1b521b5a8b387b3a5b381b370b3b073b25360323210 box19921_12_gram49_run0_eq (box19921_12_gram49_run32_eq)

private def box19921_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram49_run32 0 0 1 11 (120668369006939) false).map Grid.toRows)
private def box19921_12_gram49_left : Option (Grid 12) := box19921_12_gram49_leftRows.map Grid.ofRows
private theorem box19921_12_gram49_left_eq : splitChild? row19921Orientation.signs box19921_12_gram49_run32 0 0 1 11 (120668369006939) false = box19921_12_gram49_left := by decide +kernel

private def box19921_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram49_run32 0 0 1 11 (120668369006939) true).map Grid.toRows)
private def box19921_12_gram49_right : Option (Grid 12) := box19921_12_gram49_rightRows.map Grid.ofRows
private theorem box19921_12_gram49_right_eq : splitChild? row19921Orientation.signs box19921_12_gram49_run32 0 0 1 11 (120668369006939) true = box19921_12_gram49_right := by decide +kernel

private def box19921_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram49_left.bind (run row19921Orientation.signs 23 0x2130321021b5b25361b2605265b1b2612130321021b561a4b25361b264b121303210a1b521b5a5b353b150b1b051))).map Grid.toRows)
private def box19921_12_gram50_run0 : Option (Grid 12) := box19921_12_gram50_run0Rows.map Grid.ofRows
private theorem box19921_12_gram50_run0_eq : (box19921_12_gram49_left.bind (run row19921Orientation.signs 23 0x2130321021b5b25361b2605265b1b2612130321021b561a4b25361b264b121303210a1b521b5a5b353b150b1b051)) = box19921_12_gram50_run0 := by decide +kernel

private theorem box19921_12_gram50_run : box19921_12_gram49_left.bind (run row19921Orientation.signs 23 0x2130321021b5b25361b2605265b1b2612130321021b561a4b25361b264b121303210a1b521b5a5b353b150b1b051) = box19921_12_gram50_run0 :=
  box19921_12_gram50_run0_eq

private def box19921_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram50_run0 0 0 3 11 (-83413712445983) false).map Grid.toRows)
private def box19921_12_gram50_left : Option (Grid 12) := box19921_12_gram50_leftRows.map Grid.ofRows
private theorem box19921_12_gram50_left_eq : splitChild? row19921Orientation.signs box19921_12_gram50_run0 0 0 3 11 (-83413712445983) false = box19921_12_gram50_left := by decide +kernel

private def box19921_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram50_run0 0 0 3 11 (-83413712445983) true).map Grid.toRows)
private def box19921_12_gram50_right : Option (Grid 12) := box19921_12_gram50_rightRows.map Grid.ofRows
private theorem box19921_12_gram50_right_eq : splitChild? row19921Orientation.signs box19921_12_gram50_run0 0 0 3 11 (-83413712445983) true = box19921_12_gram50_right := by decide +kernel

private def box19921_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram50_left.bind (run row19921Orientation.signs 32 0x743242713261724142314321213061206310321021b642a661b543a561a472b3a1b371b3b6a3a263b253a25363526052653265b163b153b160b150b1b261b03163b0))).map Grid.toRows)
private def box19921_12_gram51_run0 : Option (Grid 12) := box19921_12_gram51_run0Rows.map Grid.ofRows
private theorem box19921_12_gram51_run0_eq : (box19921_12_gram50_left.bind (run row19921Orientation.signs 32 0x743242713261724142314321213061206310321021b642a661b543a561a472b3a1b371b3b6a3a263b253a25363526052653265b163b153b160b150b1b261b03163b0)) = box19921_12_gram51_run0 := by decide +kernel

private def box19921_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram51_run0.bind (run row19921Orientation.signs 1 0x7432))).map Grid.toRows)
private def box19921_12_gram51_run32 : Option (Grid 12) := box19921_12_gram51_run32Rows.map Grid.ofRows
private theorem box19921_12_gram51_run32_eq : (box19921_12_gram51_run0.bind (run row19921Orientation.signs 1 0x7432)) = box19921_12_gram51_run32 := by decide +kernel

private theorem box19921_12_gram51_run : box19921_12_gram50_left.bind (run row19921Orientation.signs 33 0x743242713261724142314321213061206310321021b642a661b543a561a472b3a1b371b3b6a3a263b253a25363526052653265b163b153b160b150b1b261b03163b0) = box19921_12_gram51_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x743242713261724142314321213061206310321021b642a661b543a561a472b3a1b371b3b6a3a263b253a25363526052653265b163b153b160b150b1b261b03163b0 box19921_12_gram51_run0_eq (box19921_12_gram51_run32_eq)

def box19921_12_gram51 : Tree 12 := .close 33 0x743242713261724142314321213061206310321021b642a661b543a561a472b3a1b371b3b6a3a263b253a25363526052653265b163b153b160b150b1b261b03163b0
private theorem box19921_12_gram51_checked : box19921_12_gram51.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram51_run (by decide +kernel)

private def box19921_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram50_right.bind (run row19921Orientation.signs 22 0xa543543254b143212130321043a721b642a661a4a2b3a1b3a253b4a1b26121303210a3b7a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_12_gram52_run0 : Option (Grid 12) := box19921_12_gram52_run0Rows.map Grid.ofRows
private theorem box19921_12_gram52_run0_eq : (box19921_12_gram50_right.bind (run row19921Orientation.signs 22 0xa543543254b143212130321043a721b642a661a4a2b3a1b3a253b4a1b26121303210a3b7a1b521b5a5b3b253)) = box19921_12_gram52_run0 := by decide +kernel

private theorem box19921_12_gram52_run : box19921_12_gram50_right.bind (run row19921Orientation.signs 22 0xa543543254b143212130321043a721b642a661a4a2b3a1b3a253b4a1b26121303210a3b7a1b521b5a5b3b253) = box19921_12_gram52_run0 :=
  box19921_12_gram52_run0_eq

def box19921_12_gram52 : Tree 12 := .close 22 0xa543543254b143212130321043a721b642a661a4a2b3a1b3a253b4a1b26121303210a3b7a1b521b5a5b3b253
private theorem box19921_12_gram52_checked : box19921_12_gram52.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram52_run (by decide +kernel)

def box19921_12_gram50 : Tree 12 := .split 23 0x2130321021b5b25361b2605265b1b2612130321021b561a4b25361b264b121303210a1b521b5a5b353b150b1b051 3 11 (-83413712445983) box19921_12_gram51 box19921_12_gram52
private theorem box19921_12_gram50_checked : box19921_12_gram50.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram50_run box19921_12_gram50_left_eq box19921_12_gram50_right_eq box19921_12_gram51_checked box19921_12_gram52_checked

private def box19921_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram49_right.bind (run row19921Orientation.signs 18 0xa4b1b4a1b4212130321042a621a661b561a4a1b3b6a3a263b253a253653264b163b153b1))).map Grid.toRows)
private def box19921_12_gram53_run0 : Option (Grid 12) := box19921_12_gram53_run0Rows.map Grid.ofRows
private theorem box19921_12_gram53_run0_eq : (box19921_12_gram49_right.bind (run row19921Orientation.signs 18 0xa4b1b4a1b4212130321042a621a661b561a4a1b3b6a3a263b253a253653264b163b153b1)) = box19921_12_gram53_run0 := by decide +kernel

private theorem box19921_12_gram53_run : box19921_12_gram49_right.bind (run row19921Orientation.signs 18 0xa4b1b4a1b4212130321042a621a661b561a4a1b3b6a3a263b253a253653264b163b153b1) = box19921_12_gram53_run0 :=
  box19921_12_gram53_run0_eq

def box19921_12_gram53 : Tree 12 := .close 18 0xa4b1b4a1b4212130321042a621a661b561a4a1b3b6a3a263b253a253653264b163b153b1
private theorem box19921_12_gram53_checked : box19921_12_gram53.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram53_run (by decide +kernel)

def box19921_12_gram49 : Tree 12 := .split 35 0x61a464b161a464b161b2b4806180213032106032608121b561a4a1b361b38073b25363b264b02130321086b9b9a8a3b7a1b521b5a8b387b3a5b381b370b3b073b25360323210 1 11 (120668369006939) box19921_12_gram50 box19921_12_gram53
private theorem box19921_12_gram49_checked : box19921_12_gram49.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram49_run box19921_12_gram49_left_eq box19921_12_gram49_right_eq box19921_12_gram50_checked box19921_12_gram53_checked

private def box19921_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram48_right.bind (run row19921Orientation.signs 24 0x61a4b25364b0b4802130321086b9b9a821b5a8b3a1b3b25361b2615221303210a3b7a1b521b587b3a5b3b25360323210))).map Grid.toRows)
private def box19921_12_gram54_run0 : Option (Grid 12) := box19921_12_gram54_run0Rows.map Grid.ofRows
private theorem box19921_12_gram54_run0_eq : (box19921_12_gram48_right.bind (run row19921Orientation.signs 24 0x61a4b25364b0b4802130321086b9b9a821b5a8b3a1b3b25361b2615221303210a3b7a1b521b587b3a5b3b25360323210)) = box19921_12_gram54_run0 := by decide +kernel

private theorem box19921_12_gram54_run : box19921_12_gram48_right.bind (run row19921Orientation.signs 24 0x61a4b25364b0b4802130321086b9b9a821b5a8b3a1b3b25361b2615221303210a3b7a1b521b587b3a5b3b25360323210) = box19921_12_gram54_run0 :=
  box19921_12_gram54_run0_eq

private def box19921_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram54_run0 0 0 1 11 (120668369006939) false).map Grid.toRows)
private def box19921_12_gram54_left : Option (Grid 12) := box19921_12_gram54_leftRows.map Grid.ofRows
private theorem box19921_12_gram54_left_eq : splitChild? row19921Orientation.signs box19921_12_gram54_run0 0 0 1 11 (120668369006939) false = box19921_12_gram54_left := by decide +kernel

private def box19921_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram54_run0 0 0 1 11 (120668369006939) true).map Grid.toRows)
private def box19921_12_gram54_right : Option (Grid 12) := box19921_12_gram54_rightRows.map Grid.ofRows
private theorem box19921_12_gram54_right_eq : splitChild? row19921Orientation.signs box19921_12_gram54_run0 0 0 1 11 (120668369006939) true = box19921_12_gram54_right := by decide +kernel

private def box19921_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram54_left.bind (run row19921Orientation.signs 14 0x84b3b4a384a3b43243212130321042a621b543a5a2b3b25364b153b1))).map Grid.toRows)
private def box19921_12_gram55_run0 : Option (Grid 12) := box19921_12_gram55_run0Rows.map Grid.ofRows
private theorem box19921_12_gram55_run0_eq : (box19921_12_gram54_left.bind (run row19921Orientation.signs 14 0x84b3b4a384a3b43243212130321042a621b543a5a2b3b25364b153b1)) = box19921_12_gram55_run0 := by decide +kernel

private theorem box19921_12_gram55_run : box19921_12_gram54_left.bind (run row19921Orientation.signs 14 0x84b3b4a384a3b43243212130321042a621b543a5a2b3b25364b153b1) = box19921_12_gram55_run0 :=
  box19921_12_gram55_run0_eq

def box19921_12_gram55 : Tree 12 := .close 14 0x84b3b4a384a3b43243212130321042a621b543a5a2b3b25364b153b1
private theorem box19921_12_gram55_checked : box19921_12_gram55.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram55_run (by decide +kernel)

private def box19921_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram54_right.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a25361b264b1b261b051b4802130321021b661a48073b25361b2506265b16081b2612130321021b6a1b561a4a5b3a1b381b370b3b25361b264b153b1b471b051b031))).map Grid.toRows)
private def box19921_12_gram56_run0 : Option (Grid 12) := box19921_12_gram56_run0Rows.map Grid.ofRows
private theorem box19921_12_gram56_run0_eq : (box19921_12_gram54_right.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a25361b264b1b261b051b4802130321021b661a48073b25361b2506265b16081b2612130321021b6a1b561a4a5b3a1b381b370b3b25361b264b153b1b471b051b031)) = box19921_12_gram56_run0 := by decide +kernel

private def box19921_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram56_run0.bind (run row19921Orientation.signs 29 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a253))).map Grid.toRows)
private def box19921_12_gram56_run32 : Option (Grid 12) := box19921_12_gram56_run32Rows.map Grid.ofRows
private theorem box19921_12_gram56_run32_eq : (box19921_12_gram56_run0.bind (run row19921Orientation.signs 29 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a253)) = box19921_12_gram56_run32 := by decide +kernel

private theorem box19921_12_gram56_run : box19921_12_gram54_right.bind (run row19921Orientation.signs 61 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a25361b264b1b261b051b4802130321021b661a48073b25361b2506265b16081b2612130321021b6a1b561a4a5b3a1b381b370b3b25361b264b153b1b471b051b031) = box19921_12_gram56_run32 :=
  run_from_eq row19921Orientation.signs 32 29 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a25361b264b1b261b051b4802130321021b661a48073b25361b2506265b16081b2612130321021b6a1b561a4a5b3a1b381b370b3b25361b264b153b1b471b051b031 box19921_12_gram56_run0_eq (box19921_12_gram56_run32_eq)

def box19921_12_gram56 : Tree 12 := .close 61 0x743272413241423143212130321074ba43bab4a884b742a621a6a1b4a2b372b3a25361b264b1b261b421b4802130321021b642a6a2b3b253a25361b264b1b261b051b4802130321021b661a48073b25361b2506265b16081b2612130321021b6a1b561a4a5b3a1b381b370b3b25361b264b153b1b471b051b031
private theorem box19921_12_gram56_checked : box19921_12_gram56.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram56_run (by decide +kernel)

def box19921_12_gram54 : Tree 12 := .split 24 0x61a4b25364b0b4802130321086b9b9a821b5a8b3a1b3b25361b2615221303210a3b7a1b521b587b3a5b3b25360323210 1 11 (120668369006939) box19921_12_gram55 box19921_12_gram56
private theorem box19921_12_gram54_checked : box19921_12_gram54.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram54_run box19921_12_gram54_left_eq box19921_12_gram54_right_eq box19921_12_gram55_checked box19921_12_gram56_checked

def box19921_12_gram48 : Tree 12 := .split 4 0x63b22130321021b5 3 11 (-79872492107758) box19921_12_gram49 box19921_12_gram54
private theorem box19921_12_gram48_checked : box19921_12_gram48.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram48_run box19921_12_gram48_left_eq box19921_12_gram48_right_eq box19921_12_gram49_checked box19921_12_gram54_checked

private def box19921_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram47_right.bind (run row19921Orientation.signs 32 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b0213032102153605265b161a461b264b12130321061a4b253215361b2b4a1b47164b0b480618021303210a1b381b371b3b253215360b2605253b150b1b471b051b031))).map Grid.toRows)
private def box19921_12_gram57_run0 : Option (Grid 12) := box19921_12_gram57_run0Rows.map Grid.ofRows
private theorem box19921_12_gram57_run0_eq : (box19921_12_gram47_right.bind (run row19921Orientation.signs 32 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b0213032102153605265b161a461b264b12130321061a4b253215361b2b4a1b47164b0b480618021303210a1b381b371b3b253215360b2605253b150b1b471b051b031)) = box19921_12_gram57_run0 := by decide +kernel

private def box19921_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram57_run0.bind (run row19921Orientation.signs 32 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b02130))).map Grid.toRows)
private def box19921_12_gram57_run32 : Option (Grid 12) := box19921_12_gram57_run32Rows.map Grid.ofRows
private theorem box19921_12_gram57_run32_eq : (box19921_12_gram57_run0.bind (run row19921Orientation.signs 32 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b02130)) = box19921_12_gram57_run32 := by decide +kernel

private def box19921_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram57_run32.bind (run row19921Orientation.signs 3 0x61a4605265b1))).map Grid.toRows)
private def box19921_12_gram57_run64 : Option (Grid 12) := box19921_12_gram57_run64Rows.map Grid.ofRows
private theorem box19921_12_gram57_run64_eq : (box19921_12_gram57_run32.bind (run row19921Orientation.signs 3 0x61a4605265b1)) = box19921_12_gram57_run64 := by decide +kernel

private theorem box19921_12_gram57_run : box19921_12_gram47_right.bind (run row19921Orientation.signs 67 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b0213032102153605265b161a461b264b12130321061a4b253215361b2b4a1b47164b0b480618021303210a1b381b371b3b253215360b2605253b150b1b471b051b031) = box19921_12_gram57_run64 :=
  run_from_eq row19921Orientation.signs 32 35 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b0213032102153605265b161a461b264b12130321061a4b253215361b2b4a1b47164b0b480618021303210a1b381b371b3b253215360b2605253b150b1b471b051b031 box19921_12_gram57_run0_eq (run_from_eq row19921Orientation.signs 32 3 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b02130 box19921_12_gram57_run32_eq (box19921_12_gram57_run64_eq))

private def box19921_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram57_run64 0 0 3 11 (-79872492107758) false).map Grid.toRows)
private def box19921_12_gram57_left : Option (Grid 12) := box19921_12_gram57_leftRows.map Grid.ofRows
private theorem box19921_12_gram57_left_eq : splitChild? row19921Orientation.signs box19921_12_gram57_run64 0 0 3 11 (-79872492107758) false = box19921_12_gram57_left := by decide +kernel

private def box19921_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram57_run64 0 0 3 11 (-79872492107758) true).map Grid.toRows)
private def box19921_12_gram57_right : Option (Grid 12) := box19921_12_gram57_rightRows.map Grid.ofRows
private theorem box19921_12_gram57_right_eq : splitChild? row19921Orientation.signs box19921_12_gram57_run64 0 0 3 11 (-79872492107758) true = box19921_12_gram57_right := by decide +kernel

private def box19921_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram57_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_12_gram58_run0 : Option (Grid 12) := box19921_12_gram58_run0Rows.map Grid.ofRows
private theorem box19921_12_gram58_run0_eq : (box19921_12_gram57_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_12_gram58_run0 := by decide +kernel

private theorem box19921_12_gram58_run : box19921_12_gram57_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_12_gram58_run0 :=
  box19921_12_gram58_run0_eq

def box19921_12_gram58 : Tree 12 := .close 1 0xb031
private theorem box19921_12_gram58_checked : box19921_12_gram58.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram58_run (by decide +kernel)

private def box19921_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram57_right.bind (run row19921Orientation.signs 32 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1b4a1608161b02130b420321086b9a3b721b642a661a4a5b3a2b3a1b381b386a3a263b2536052653265b164b163b153b150b1b961b03163b032b061b021303210))).map Grid.toRows)
private def box19921_12_gram59_run0 : Option (Grid 12) := box19921_12_gram59_run0Rows.map Grid.ofRows
private theorem box19921_12_gram59_run0_eq : (box19921_12_gram57_right.bind (run row19921Orientation.signs 32 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1b4a1608161b02130b420321086b9a3b721b642a661a4a5b3a2b3a1b381b386a3a263b2536052653265b164b163b153b150b1b961b03163b032b061b021303210)) = box19921_12_gram59_run0 := by decide +kernel

private def box19921_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram59_run0.bind (run row19921Orientation.signs 19 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1))).map Grid.toRows)
private def box19921_12_gram59_run32 : Option (Grid 12) := box19921_12_gram59_run32Rows.map Grid.ofRows
private theorem box19921_12_gram59_run32_eq : (box19921_12_gram59_run0.bind (run row19921Orientation.signs 19 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1)) = box19921_12_gram59_run32 := by decide +kernel

private theorem box19921_12_gram59_run : box19921_12_gram57_right.bind (run row19921Orientation.signs 51 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1b4a1608161b02130b420321086b9a3b721b642a661a4a5b3a2b3a1b381b386a3a263b2536052653265b164b163b153b150b1b961b03163b032b061b021303210) = box19921_12_gram59_run32 :=
  run_from_eq row19921Orientation.signs 32 19 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1b4a1608161b02130b420321086b9a3b721b642a661a4a5b3a2b3a1b381b386a3a263b2536052653265b164b163b153b150b1b961b03163b032b061b021303210 box19921_12_gram59_run0_eq (box19921_12_gram59_run32_eq)

def box19921_12_gram59 : Tree 12 := .close 51 0x21602130321021b6b16561a4a1b3b6a3b2a3a263a163b253a25363526052653265b164b163b1b4a1608161b02130b420321086b9a3b721b642a661a4a5b3a2b3a1b381b386a3a263b2536052653265b164b163b153b150b1b961b03163b032b061b021303210
private theorem box19921_12_gram59_checked : box19921_12_gram59.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram59_run (by decide +kernel)

def box19921_12_gram57 : Tree 12 := .split 67 0x61a4605265b164b161b061a42153605265b164b161b061a4605265b164b161b061a4605265b164b161b061a4605265b164b061b0605265b161b061a4605265b164b061b0213032102153605265b161a461b264b12130321061a4b253215361b2b4a1b47164b0b480618021303210a1b381b371b3b253215360b2605253b150b1b471b051b031 3 11 (-79872492107758) box19921_12_gram58 box19921_12_gram59
private theorem box19921_12_gram57_checked : box19921_12_gram57.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram57_run box19921_12_gram57_left_eq box19921_12_gram57_right_eq box19921_12_gram58_checked box19921_12_gram59_checked

def box19921_12_gram47 : Tree 12 := .split 9 0x615286b965b270b863a8a3b7a8b387b3b253 1 11 (126202498861203) box19921_12_gram48 box19921_12_gram57
private theorem box19921_12_gram47_checked : box19921_12_gram47.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram47_run box19921_12_gram47_left_eq box19921_12_gram47_right_eq box19921_12_gram48_checked box19921_12_gram57_checked

private def box19921_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram46_right.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a487b3a5b372a3b25361b284712130321064a8a8b7a3b7b387a1b581b521b587b385a361a3a173b25363b221303210a3b8b3a863a8a8b721b587b3a5b3b083b253))).map Grid.toRows)
private def box19921_12_gram60_run0 : Option (Grid 12) := box19921_12_gram60_run0Rows.map Grid.ofRows
private theorem box19921_12_gram60_run0_eq : (box19921_12_gram46_right.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a487b3a5b372a3b25361b284712130321064a8a8b7a3b7b387a1b581b521b587b385a361a3a173b25363b221303210a3b8b3a863a8a8b721b587b3a5b3b083b253)) = box19921_12_gram60_run0 := by decide +kernel

private def box19921_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram60_run0.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a4))).map Grid.toRows)
private def box19921_12_gram60_run32 : Option (Grid 12) := box19921_12_gram60_run32Rows.map Grid.ofRows
private theorem box19921_12_gram60_run32_eq : (box19921_12_gram60_run0.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a4)) = box19921_12_gram60_run32 := by decide +kernel

private def box19921_12_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram60_run32.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a253))).map Grid.toRows)
private def box19921_12_gram60_run64 : Option (Grid 12) := box19921_12_gram60_run64Rows.map Grid.ofRows
private theorem box19921_12_gram60_run64_eq : (box19921_12_gram60_run32.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a253)) = box19921_12_gram60_run64 := by decide +kernel

private def box19921_12_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram60_run64.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7))).map Grid.toRows)
private def box19921_12_gram60_run96 : Option (Grid 12) := box19921_12_gram60_run96Rows.map Grid.ofRows
private theorem box19921_12_gram60_run96_eq : (box19921_12_gram60_run64.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7)) = box19921_12_gram60_run96 := by decide +kernel

private def box19921_12_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram60_run96.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3))).map Grid.toRows)
private def box19921_12_gram60_run128 : Option (Grid 12) := box19921_12_gram60_run128Rows.map Grid.ofRows
private theorem box19921_12_gram60_run128_eq : (box19921_12_gram60_run96.bind (run row19921Orientation.signs 32 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3)) = box19921_12_gram60_run128 := by decide +kernel

private def box19921_12_gram60_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram60_run128.bind (run row19921Orientation.signs 22 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8))).map Grid.toRows)
private def box19921_12_gram60_run160 : Option (Grid 12) := box19921_12_gram60_run160Rows.map Grid.ofRows
private theorem box19921_12_gram60_run160_eq : (box19921_12_gram60_run128.bind (run row19921Orientation.signs 22 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8)) = box19921_12_gram60_run160 := by decide +kernel

private theorem box19921_12_gram60_run : box19921_12_gram46_right.bind (run row19921Orientation.signs 182 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a487b3a5b372a3b25361b284712130321064a8a8b7a3b7b387a1b581b521b587b385a361a3a173b25363b221303210a3b8b3a863a8a8b721b587b3a5b3b083b253) = box19921_12_gram60_run160 :=
  run_from_eq row19921Orientation.signs 32 150 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a487b3a5b372a3b25361b284712130321064a8a8b7a3b7b387a1b581b521b587b385a361a3a173b25363b221303210a3b8b3a863a8a8b721b587b3a5b3b083b253 box19921_12_gram60_run0_eq (run_from_eq row19921Orientation.signs 32 118 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a4 box19921_12_gram60_run32_eq (run_from_eq row19921Orientation.signs 32 86 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a253 box19921_12_gram60_run64_eq (run_from_eq row19921Orientation.signs 32 54 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7 box19921_12_gram60_run96_eq (run_from_eq row19921Orientation.signs 32 22 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3 box19921_12_gram60_run128_eq (box19921_12_gram60_run160_eq)))))

def box19921_12_gram60 : Tree 12 := .close 182 0x4231432143bab4a884b742a664b1b4212130321042a62174a2b372b3b253a253b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a661a4217487b3a5b3a2b372b3b253a25361b2b43264b12130b4203210b4a8a8b784b7a3b743a7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b12130b4203210b4a8a8b784b7a3b7b38742a6a1b561a4217487b3a5b3a2b372b3b253a25361b264b142712130b4203210b4a8a8b7a3b7b38742a6a1b561a487b3a5b3a2b372b3b253a25361b264b1847121303210b4a8a8b7a3b7b387a1b521b5b4a561a487b3a5b372a3b25361b284712130321064a8a8b7a3b7b387a1b581b521b587b385a361a3a173b25363b221303210a3b8b3a863a8a8b721b587b3a5b3b083b253
private theorem box19921_12_gram60_checked : box19921_12_gram60.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram60_run (by decide +kernel)

def box19921_12_gram46 : Tree 12 := .split 1 0xb051 3 11 (-72790051431308) box19921_12_gram47 box19921_12_gram60
private theorem box19921_12_gram46_checked : box19921_12_gram46.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram46_run box19921_12_gram46_left_eq box19921_12_gram46_right_eq box19921_12_gram47_checked box19921_12_gram60_checked

private theorem box19921_12_gram61_run : box19921_12_gram45_right.bind (run row19921Orientation.signs 0 0x0) = box19921_12_gram45_right :=
  run_from_zero row19921Orientation.signs 0 box19921_12_gram45_right

private def box19921_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram45_right 0 0 3 11 (-73330972561730) false).map Grid.toRows)
private def box19921_12_gram61_left : Option (Grid 12) := box19921_12_gram61_leftRows.map Grid.ofRows
private theorem box19921_12_gram61_left_eq : splitChild? row19921Orientation.signs box19921_12_gram45_right 0 0 3 11 (-73330972561730) false = box19921_12_gram61_left := by decide +kernel

private def box19921_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram45_right 0 0 3 11 (-73330972561730) true).map Grid.toRows)
private def box19921_12_gram61_right : Option (Grid 12) := box19921_12_gram61_rightRows.map Grid.ofRows
private theorem box19921_12_gram61_right_eq : splitChild? row19921Orientation.signs box19921_12_gram45_right 0 0 3 11 (-73330972561730) true = box19921_12_gram61_right := by decide +kernel

private def box19921_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram61_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_12_gram62_run0 : Option (Grid 12) := box19921_12_gram62_run0Rows.map Grid.ofRows
private theorem box19921_12_gram62_run0_eq : (box19921_12_gram61_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_12_gram62_run0 := by decide +kernel

private theorem box19921_12_gram62_run : box19921_12_gram61_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_12_gram62_run0 :=
  box19921_12_gram62_run0_eq

def box19921_12_gram62 : Tree 12 := .close 1 0xb031
private theorem box19921_12_gram62_checked : box19921_12_gram62.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram62_run (by decide +kernel)

private def box19921_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram61_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3))).map Grid.toRows)
private def box19921_12_gram63_run0 : Option (Grid 12) := box19921_12_gram63_run0Rows.map Grid.ofRows
private theorem box19921_12_gram63_run0_eq : (box19921_12_gram61_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3)) = box19921_12_gram63_run0 := by decide +kernel

private theorem box19921_12_gram63_run : box19921_12_gram61_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3) = box19921_12_gram63_run0 :=
  box19921_12_gram63_run0_eq

def box19921_12_gram63 : Tree 12 := .close 4 0xb031b3a8a8b787b3
private theorem box19921_12_gram63_checked : box19921_12_gram63.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram63_run (by decide +kernel)

def box19921_12_gram61 : Tree 12 := .split 0 0x0 3 11 (-73330972561730) box19921_12_gram62 box19921_12_gram63
private theorem box19921_12_gram61_checked : box19921_12_gram61.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram61_run box19921_12_gram61_left_eq box19921_12_gram61_right_eq box19921_12_gram62_checked box19921_12_gram63_checked

def box19921_12_gram45 : Tree 12 := .split 2 0x72a3a3b7 1 11 (137270758569730) box19921_12_gram46 box19921_12_gram61
private theorem box19921_12_gram45_checked : box19921_12_gram45.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram45_run box19921_12_gram45_left_eq box19921_12_gram45_right_eq box19921_12_gram46_checked box19921_12_gram61_checked

def box19921_12_gram39 : Tree 12 := .split 0 0x0 3 11 (-86954932784207) box19921_12_gram40 box19921_12_gram45
private theorem box19921_12_gram39_checked : box19921_12_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram39_run box19921_12_gram39_left_eq box19921_12_gram39_right_eq box19921_12_gram40_checked box19921_12_gram45_checked

private def box19921_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram38_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_12_gram64_run0 : Option (Grid 12) := box19921_12_gram64_run0Rows.map Grid.ofRows
private theorem box19921_12_gram64_run0_eq : (box19921_12_gram38_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_12_gram64_run0 := by decide +kernel

private theorem box19921_12_gram64_run : box19921_12_gram38_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_12_gram64_run0 :=
  box19921_12_gram64_run0_eq

def box19921_12_gram64 : Tree 12 := .close 1 0xb031
private theorem box19921_12_gram64_checked : box19921_12_gram64.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram64_run (by decide +kernel)

def box19921_12_gram38 : Tree 12 := .split 19 0x4231502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (159407277986785) box19921_12_gram39 box19921_12_gram64
theorem box19921_12_gram38_checked : box19921_12_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram38_run box19921_12_gram38_left_eq box19921_12_gram38_right_eq box19921_12_gram39_checked box19921_12_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
