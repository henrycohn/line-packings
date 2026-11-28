module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18679_1_start : Option (Grid 12) := box18679_1_startRows.map Grid.ofRows
private theorem box18679_1_start_eq : (some (angleStart row18679Pattern row18679Cuts (204157319045446, 204526754952379))) = box18679_1_start := by decide +kernel

private def box18679_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_start.bind (run row18679Orientation.signs 17 0x9284824082303210215321303210215321303210215321303210b498908421534380))).map Grid.toRows)
private def box18679_1_gram0_run0 : Option (Grid 12) := box18679_1_gram0_run0Rows.map Grid.ofRows
private theorem box18679_1_gram0_run0_eq : (box18679_1_start.bind (run row18679Orientation.signs 17 0x9284824082303210215321303210215321303210215321303210b498908421534380)) = box18679_1_gram0_run0 := by decide +kernel

private theorem box18679_1_gram0_run : box18679_1_start.bind (run row18679Orientation.signs 17 0x9284824082303210215321303210215321303210215321303210b498908421534380) = box18679_1_gram0_run0 :=
  box18679_1_gram0_run0_eq

private def box18679_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram0_run0 0 0 3 9 (-109603744591010) false).map Grid.toRows)
private def box18679_1_gram0_left : Option (Grid 12) := box18679_1_gram0_leftRows.map Grid.ofRows
private theorem box18679_1_gram0_left_eq : splitChild? row18679Orientation.signs box18679_1_gram0_run0 0 0 3 9 (-109603744591010) false = box18679_1_gram0_left := by decide +kernel

private def box18679_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram0_run0 0 0 3 9 (-109603744591010) true).map Grid.toRows)
private def box18679_1_gram0_right : Option (Grid 12) := box18679_1_gram0_rightRows.map Grid.ofRows
private theorem box18679_1_gram0_right_eq : splitChild? row18679Orientation.signs box18679_1_gram0_run0 0 0 3 9 (-109603744591010) true = box18679_1_gram0_right := by decide +kernel

private def box18679_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram0_left.bind (run row18679Orientation.signs 12 0x432121303210215332102130321043986397908321532130))).map Grid.toRows)
private def box18679_1_gram1_run0 : Option (Grid 12) := box18679_1_gram1_run0Rows.map Grid.ofRows
private theorem box18679_1_gram1_run0_eq : (box18679_1_gram0_left.bind (run row18679Orientation.signs 12 0x432121303210215332102130321043986397908321532130)) = box18679_1_gram1_run0 := by decide +kernel

private theorem box18679_1_gram1_run : box18679_1_gram0_left.bind (run row18679Orientation.signs 12 0x432121303210215332102130321043986397908321532130) = box18679_1_gram1_run0 :=
  box18679_1_gram1_run0_eq

private def box18679_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram1_run0 0 0 3 9 (-157065249771695) false).map Grid.toRows)
private def box18679_1_gram1_left : Option (Grid 12) := box18679_1_gram1_leftRows.map Grid.ofRows
private theorem box18679_1_gram1_left_eq : splitChild? row18679Orientation.signs box18679_1_gram1_run0 0 0 3 9 (-157065249771695) false = box18679_1_gram1_left := by decide +kernel

private def box18679_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram1_run0 0 0 3 9 (-157065249771695) true).map Grid.toRows)
private def box18679_1_gram1_right : Option (Grid 12) := box18679_1_gram1_rightRows.map Grid.ofRows
private theorem box18679_1_gram1_right_eq : splitChild? row18679Orientation.signs box18679_1_gram1_run0 0 0 3 9 (-157065249771695) true = box18679_1_gram1_right := by decide +kernel

private def box18679_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram1_left.bind (run row18679Orientation.signs 15 0xb962b93293b192b1b391b291b9619261324091304398b198819391839083))).map Grid.toRows)
private def box18679_1_gram2_run0 : Option (Grid 12) := box18679_1_gram2_run0Rows.map Grid.ofRows
private theorem box18679_1_gram2_run0_eq : (box18679_1_gram1_left.bind (run row18679Orientation.signs 15 0xb962b93293b192b1b391b291b9619261324091304398b198819391839083)) = box18679_1_gram2_run0 := by decide +kernel

private theorem box18679_1_gram2_run : box18679_1_gram1_left.bind (run row18679Orientation.signs 15 0xb962b93293b192b1b391b291b9619261324091304398b198819391839083) = box18679_1_gram2_run0 :=
  box18679_1_gram2_run0_eq

def box18679_1_gram2 : Tree 12 := .close 15 0xb962b93293b192b1b391b291b9619261324091304398b198819391839083
private theorem box18679_1_gram2_checked : box18679_1_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_1_gram2_run (by decide +kernel)

private theorem box18679_1_gram3_run : box18679_1_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_1_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_1_gram1_right

private def box18679_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram1_right 0 0 3 4 (82815208067195) false).map Grid.toRows)
private def box18679_1_gram3_left : Option (Grid 12) := box18679_1_gram3_leftRows.map Grid.ofRows
private theorem box18679_1_gram3_left_eq : splitChild? row18679Orientation.signs box18679_1_gram1_right 0 0 3 4 (82815208067195) false = box18679_1_gram3_left := by decide +kernel

private def box18679_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram1_right 0 0 3 4 (82815208067195) true).map Grid.toRows)
private def box18679_1_gram3_right : Option (Grid 12) := box18679_1_gram3_rightRows.map Grid.ofRows
private theorem box18679_1_gram3_right_eq : splitChild? row18679Orientation.signs box18679_1_gram1_right 0 0 3 4 (82815208067195) true = box18679_1_gram3_right := by decide +kernel

private def box18679_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram3_left.bind (run row18679Orientation.signs 32 0x84b0b480b420b298b09882b690848043b062605286426532b29140316321502143802130b1989284b0849132b061824032402130b198928460842153864291324031438082403240b184814380434031))).map Grid.toRows)
private def box18679_1_gram4_run0 : Option (Grid 12) := box18679_1_gram4_run0Rows.map Grid.ofRows
private theorem box18679_1_gram4_run0_eq : (box18679_1_gram3_left.bind (run row18679Orientation.signs 32 0x84b0b480b420b298b09882b690848043b062605286426532b29140316321502143802130b1989284b0849132b061824032402130b198928460842153864291324031438082403240b184814380434031)) = box18679_1_gram4_run0 := by decide +kernel

private def box18679_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram4_run0.bind (run row18679Orientation.signs 8 0x84b0b480b420b298b09882b690848043))).map Grid.toRows)
private def box18679_1_gram4_run32 : Option (Grid 12) := box18679_1_gram4_run32Rows.map Grid.ofRows
private theorem box18679_1_gram4_run32_eq : (box18679_1_gram4_run0.bind (run row18679Orientation.signs 8 0x84b0b480b420b298b09882b690848043)) = box18679_1_gram4_run32 := by decide +kernel

private theorem box18679_1_gram4_run : box18679_1_gram3_left.bind (run row18679Orientation.signs 40 0x84b0b480b420b298b09882b690848043b062605286426532b29140316321502143802130b1989284b0849132b061824032402130b198928460842153864291324031438082403240b184814380434031) = box18679_1_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 8 0x84b0b480b420b298b09882b690848043b062605286426532b29140316321502143802130b1989284b0849132b061824032402130b198928460842153864291324031438082403240b184814380434031 box18679_1_gram4_run0_eq (box18679_1_gram4_run32_eq)

def box18679_1_gram4 : Tree 12 := .close 40 0x84b0b480b420b298b09882b690848043b062605286426532b29140316321502143802130b1989284b0849132b061824032402130b198928460842153864291324031438082403240b184814380434031
private theorem box18679_1_gram4_checked : box18679_1_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box18679_1_gram4_run (by decide +kernel)

private def box18679_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240))).map Grid.toRows)
private def box18679_1_gram5_run0 : Option (Grid 12) := box18679_1_gram5_run0Rows.map Grid.ofRows
private theorem box18679_1_gram5_run0_eq : (box18679_1_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240)) = box18679_1_gram5_run0 := by decide +kernel

private theorem box18679_1_gram5_run : box18679_1_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240) = box18679_1_gram5_run0 :=
  box18679_1_gram5_run0_eq

def box18679_1_gram5 : Tree 12 := .close 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240
private theorem box18679_1_gram5_checked : box18679_1_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_1_gram5_run (by decide +kernel)

def box18679_1_gram3 : Tree 12 := .split 0 0x0 3 4 (82815208067195) box18679_1_gram4 box18679_1_gram5
private theorem box18679_1_gram3_checked : box18679_1_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_1_gram3_run box18679_1_gram3_left_eq box18679_1_gram3_right_eq box18679_1_gram4_checked box18679_1_gram5_checked

def box18679_1_gram1 : Tree 12 := .split 12 0x432121303210215332102130321043986397908321532130 3 9 (-157065249771695) box18679_1_gram2 box18679_1_gram3
private theorem box18679_1_gram1_checked : box18679_1_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_1_gram1_run box18679_1_gram1_left_eq box18679_1_gram1_right_eq box18679_1_gram2_checked box18679_1_gram3_checked

private def box18679_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram0_right.bind (run row18679Orientation.signs 2 0x86422130))).map Grid.toRows)
private def box18679_1_gram6_run0 : Option (Grid 12) := box18679_1_gram6_run0Rows.map Grid.ofRows
private theorem box18679_1_gram6_run0_eq : (box18679_1_gram0_right.bind (run row18679Orientation.signs 2 0x86422130)) = box18679_1_gram6_run0 := by decide +kernel

private theorem box18679_1_gram6_run : box18679_1_gram0_right.bind (run row18679Orientation.signs 2 0x86422130) = box18679_1_gram6_run0 :=
  box18679_1_gram6_run0_eq

private def box18679_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram6_run0 0 0 3 4 (123017388743602) false).map Grid.toRows)
private def box18679_1_gram6_left : Option (Grid 12) := box18679_1_gram6_leftRows.map Grid.ofRows
private theorem box18679_1_gram6_left_eq : splitChild? row18679Orientation.signs box18679_1_gram6_run0 0 0 3 4 (123017388743602) false = box18679_1_gram6_left := by decide +kernel

private def box18679_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram6_run0 0 0 3 4 (123017388743602) true).map Grid.toRows)
private def box18679_1_gram6_right : Option (Grid 12) := box18679_1_gram6_rightRows.map Grid.ofRows
private theorem box18679_1_gram6_right_eq : splitChild? row18679Orientation.signs box18679_1_gram6_run0 0 0 3 4 (123017388743602) true = box18679_1_gram6_right := by decide +kernel

private theorem box18679_1_gram7_run : box18679_1_gram6_left.bind (run row18679Orientation.signs 0 0x0) = box18679_1_gram6_left :=
  run_from_zero row18679Orientation.signs 0 box18679_1_gram6_left

private def box18679_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram6_left 0 0 3 9 (-62142239410325) false).map Grid.toRows)
private def box18679_1_gram7_left : Option (Grid 12) := box18679_1_gram7_leftRows.map Grid.ofRows
private theorem box18679_1_gram7_left_eq : splitChild? row18679Orientation.signs box18679_1_gram6_left 0 0 3 9 (-62142239410325) false = box18679_1_gram7_left := by decide +kernel

private def box18679_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram6_left 0 0 3 9 (-62142239410325) true).map Grid.toRows)
private def box18679_1_gram7_right : Option (Grid 12) := box18679_1_gram7_rightRows.map Grid.ofRows
private theorem box18679_1_gram7_right_eq : splitChild? row18679Orientation.signs box18679_1_gram6_left 0 0 3 9 (-62142239410325) true = box18679_1_gram7_right := by decide +kernel

private theorem box18679_1_gram8_run : box18679_1_gram7_left.bind (run row18679Orientation.signs 0 0x0) = box18679_1_gram7_left :=
  run_from_zero row18679Orientation.signs 0 box18679_1_gram7_left

private def box18679_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram7_left 0 0 3 4 (82262705639213) false).map Grid.toRows)
private def box18679_1_gram8_left : Option (Grid 12) := box18679_1_gram8_leftRows.map Grid.ofRows
private theorem box18679_1_gram8_left_eq : splitChild? row18679Orientation.signs box18679_1_gram7_left 0 0 3 4 (82262705639213) false = box18679_1_gram8_left := by decide +kernel

private def box18679_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_1_gram7_left 0 0 3 4 (82262705639213) true).map Grid.toRows)
private def box18679_1_gram8_right : Option (Grid 12) := box18679_1_gram8_rightRows.map Grid.ofRows
private theorem box18679_1_gram8_right_eq : splitChild? row18679Orientation.signs box18679_1_gram7_left 0 0 3 4 (82262705639213) true = box18679_1_gram8_right := by decide +kernel

private def box18679_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram8_left.bind (run row18679Orientation.signs 11 0x31203296219691749243632132402130634140313240))).map Grid.toRows)
private def box18679_1_gram9_run0 : Option (Grid 12) := box18679_1_gram9_run0Rows.map Grid.ofRows
private theorem box18679_1_gram9_run0_eq : (box18679_1_gram8_left.bind (run row18679Orientation.signs 11 0x31203296219691749243632132402130634140313240)) = box18679_1_gram9_run0 := by decide +kernel

private theorem box18679_1_gram9_run : box18679_1_gram8_left.bind (run row18679Orientation.signs 11 0x31203296219691749243632132402130634140313240) = box18679_1_gram9_run0 :=
  box18679_1_gram9_run0_eq

def box18679_1_gram9 : Tree 12 := .close 11 0x31203296219691749243632132402130634140313240
private theorem box18679_1_gram9_checked : box18679_1_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box18679_1_gram9_run (by decide +kernel)

private def box18679_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram8_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263634242316321824032402130321063842143423140313240))).map Grid.toRows)
private def box18679_1_gram10_run0 : Option (Grid 12) := box18679_1_gram10_run0Rows.map Grid.ofRows
private theorem box18679_1_gram10_run0_eq : (box18679_1_gram8_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263634242316321824032402130321063842143423140313240)) = box18679_1_gram10_run0 := by decide +kernel

private theorem box18679_1_gram10_run : box18679_1_gram8_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263634242316321824032402130321063842143423140313240) = box18679_1_gram10_run0 :=
  box18679_1_gram10_run0_eq

def box18679_1_gram10 : Tree 12 := .close 17 0xb29882b6b29692649263634242316321824032402130321063842143423140313240
private theorem box18679_1_gram10_checked : box18679_1_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box18679_1_gram10_run (by decide +kernel)

def box18679_1_gram8 : Tree 12 := .split 0 0x0 3 4 (82262705639213) box18679_1_gram9 box18679_1_gram10
private theorem box18679_1_gram8_checked : box18679_1_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box18679_1_gram8_run box18679_1_gram8_left_eq box18679_1_gram8_right_eq box18679_1_gram9_checked box18679_1_gram10_checked

private def box18679_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram7_right.bind (run row18679Orientation.signs 7 0x312032b992b8b398b29882b6b293))).map Grid.toRows)
private def box18679_1_gram11_run0 : Option (Grid 12) := box18679_1_gram11_run0Rows.map Grid.ofRows
private theorem box18679_1_gram11_run0_eq : (box18679_1_gram7_right.bind (run row18679Orientation.signs 7 0x312032b992b8b398b29882b6b293)) = box18679_1_gram11_run0 := by decide +kernel

private theorem box18679_1_gram11_run : box18679_1_gram7_right.bind (run row18679Orientation.signs 7 0x312032b992b8b398b29882b6b293) = box18679_1_gram11_run0 :=
  box18679_1_gram11_run0_eq

def box18679_1_gram11 : Tree 12 := .close 7 0x312032b992b8b398b29882b6b293
private theorem box18679_1_gram11_checked : box18679_1_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box18679_1_gram11_run (by decide +kernel)

def box18679_1_gram7 : Tree 12 := .split 0 0x0 3 9 (-62142239410325) box18679_1_gram8 box18679_1_gram11
private theorem box18679_1_gram7_checked : box18679_1_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box18679_1_gram7_run box18679_1_gram7_left_eq box18679_1_gram7_right_eq box18679_1_gram8_checked box18679_1_gram11_checked

private def box18679_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_1_gram6_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231))).map Grid.toRows)
private def box18679_1_gram12_run0 : Option (Grid 12) := box18679_1_gram12_run0Rows.map Grid.ofRows
private theorem box18679_1_gram12_run0_eq : (box18679_1_gram6_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231)) = box18679_1_gram12_run0 := by decide +kernel

private theorem box18679_1_gram12_run : box18679_1_gram6_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231) = box18679_1_gram12_run0 :=
  box18679_1_gram12_run0_eq

def box18679_1_gram12 : Tree 12 := .close 5 0xb29882b6b29692644231
private theorem box18679_1_gram12_checked : box18679_1_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_1_gram12_run (by decide +kernel)

def box18679_1_gram6 : Tree 12 := .split 2 0x86422130 3 4 (123017388743602) box18679_1_gram7 box18679_1_gram12
private theorem box18679_1_gram6_checked : box18679_1_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_1_gram6_run box18679_1_gram6_left_eq box18679_1_gram6_right_eq box18679_1_gram7_checked box18679_1_gram12_checked

def box18679_1_gram0 : Tree 12 := .split 17 0x9284824082303210215321303210215321303210215321303210b498908421534380 3 9 (-109603744591010) box18679_1_gram1 box18679_1_gram6
private theorem box18679_1_gram0_checked : box18679_1_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_1_start = true :=
  Tree.checkToFrom_split_eq box18679_1_gram0_run box18679_1_gram0_left_eq box18679_1_gram0_right_eq box18679_1_gram1_checked box18679_1_gram6_checked

def box18679_1 : CoherenceTree 12 := .box box18679_1_gram0

theorem box18679_1_checked : box18679_1.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18679_1_gram0)
    box18679_1_start_eq box18679_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
