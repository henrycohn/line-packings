module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
private def box34449_8_start : Option (Grid 11) := box34449_8_startRows.map Grid.ofRows
private theorem box34449_8_start_eq : (some (angleStart row34449Pattern row34449Cuts (197656654458315, 198086519524310))) = box34449_8_start := by decide +kernel

private def box34449_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_start.bind (run row34449Orientation.signs 7 0x3210213032107032213032102130))).map Grid.toRows)
private def box34449_8_gram0_run0 : Option (Grid 11) := box34449_8_gram0_run0Rows.map Grid.ofRows
private theorem box34449_8_gram0_run0_eq : (box34449_8_start.bind (run row34449Orientation.signs 7 0x3210213032107032213032102130)) = box34449_8_gram0_run0 := by decide +kernel

private theorem box34449_8_gram0_run : box34449_8_start.bind (run row34449Orientation.signs 7 0x3210213032107032213032102130) = box34449_8_gram0_run0 :=
  box34449_8_gram0_run0_eq

private def box34449_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_run0 0 0 1 9 (97103733158908) false).map Grid.toRows)
private def box34449_8_gram0_left : Option (Grid 11) := box34449_8_gram0_leftRows.map Grid.ofRows
private theorem box34449_8_gram0_left_eq : splitChild? row34449Orientation.signs box34449_8_gram0_run0 0 0 1 9 (97103733158908) false = box34449_8_gram0_left := by decide +kernel

private def box34449_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_run0 0 0 1 9 (97103733158908) true).map Grid.toRows)
private def box34449_8_gram0_right : Option (Grid 11) := box34449_8_gram0_rightRows.map Grid.ofRows
private theorem box34449_8_gram0_right_eq : splitChild? row34449Orientation.signs box34449_8_gram0_run0 0 0 1 9 (97103733158908) true = box34449_8_gram0_right := by decide +kernel

private theorem box34449_8_gram1_run : box34449_8_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_8_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_8_gram0_left

private def box34449_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_left 0 0 3 9 (-97103733158908) false).map Grid.toRows)
private def box34449_8_gram1_left : Option (Grid 11) := box34449_8_gram1_leftRows.map Grid.ofRows
private theorem box34449_8_gram1_left_eq : splitChild? row34449Orientation.signs box34449_8_gram0_left 0 0 3 9 (-97103733158908) false = box34449_8_gram1_left := by decide +kernel

private def box34449_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_left 0 0 3 9 (-97103733158908) true).map Grid.toRows)
private def box34449_8_gram1_right : Option (Grid 11) := box34449_8_gram1_rightRows.map Grid.ofRows
private theorem box34449_8_gram1_right_eq : splitChild? row34449Orientation.signs box34449_8_gram0_left 0 0 3 9 (-97103733158908) true = box34449_8_gram1_right := by decide +kernel

private def box34449_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_8_gram2_run0 : Option (Grid 11) := box34449_8_gram2_run0Rows.map Grid.ofRows
private theorem box34449_8_gram2_run0_eq : (box34449_8_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_8_gram2_run0 := by decide +kernel

private theorem box34449_8_gram2_run : box34449_8_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_8_gram2_run0 :=
  box34449_8_gram2_run0_eq

private def box34449_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram2_run0 0 0 1 9 (46612339976207) false).map Grid.toRows)
private def box34449_8_gram2_left : Option (Grid 11) := box34449_8_gram2_leftRows.map Grid.ofRows
private theorem box34449_8_gram2_left_eq : splitChild? row34449Orientation.signs box34449_8_gram2_run0 0 0 1 9 (46612339976207) false = box34449_8_gram2_left := by decide +kernel

private def box34449_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram2_run0 0 0 1 9 (46612339976207) true).map Grid.toRows)
private def box34449_8_gram2_right : Option (Grid 11) := box34449_8_gram2_rightRows.map Grid.ofRows
private theorem box34449_8_gram2_right_eq : splitChild? row34449Orientation.signs box34449_8_gram2_run0 0 0 1 9 (46612339976207) true = box34449_8_gram2_right := by decide +kernel

private theorem box34449_8_gram3_run : box34449_8_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_8_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_8_gram2_left

private def box34449_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram2_left 0 0 3 9 (-147595126341609) false).map Grid.toRows)
private def box34449_8_gram3_left : Option (Grid 11) := box34449_8_gram3_leftRows.map Grid.ofRows
private theorem box34449_8_gram3_left_eq : splitChild? row34449Orientation.signs box34449_8_gram2_left 0 0 3 9 (-147595126341609) false = box34449_8_gram3_left := by decide +kernel

private def box34449_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram2_left 0 0 3 9 (-147595126341609) true).map Grid.toRows)
private def box34449_8_gram3_right : Option (Grid 11) := box34449_8_gram3_rightRows.map Grid.ofRows
private theorem box34449_8_gram3_right_eq : splitChild? row34449Orientation.signs box34449_8_gram2_left 0 0 3 9 (-147595126341609) true = box34449_8_gram3_right := by decide +kernel

private def box34449_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram3_left.bind (run row34449Orientation.signs 3 0x739887937398))).map Grid.toRows)
private def box34449_8_gram4_run0 : Option (Grid 11) := box34449_8_gram4_run0Rows.map Grid.ofRows
private theorem box34449_8_gram4_run0_eq : (box34449_8_gram3_left.bind (run row34449Orientation.signs 3 0x739887937398)) = box34449_8_gram4_run0 := by decide +kernel

private theorem box34449_8_gram4_run : box34449_8_gram3_left.bind (run row34449Orientation.signs 3 0x739887937398) = box34449_8_gram4_run0 :=
  box34449_8_gram4_run0_eq

def box34449_8_gram4 : Tree 11 := .close 3 0x739887937398
private theorem box34449_8_gram4_checked : box34449_8_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram4_run (by decide +kernel)

private theorem box34449_8_gram5_run : box34449_8_gram3_right.bind (run row34449Orientation.signs 0 0x0) = box34449_8_gram3_right :=
  run_from_zero row34449Orientation.signs 0 box34449_8_gram3_right

private def box34449_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram3_right 0 0 1 9 (21366643384856) false).map Grid.toRows)
private def box34449_8_gram5_left : Option (Grid 11) := box34449_8_gram5_leftRows.map Grid.ofRows
private theorem box34449_8_gram5_left_eq : splitChild? row34449Orientation.signs box34449_8_gram3_right 0 0 1 9 (21366643384856) false = box34449_8_gram5_left := by decide +kernel

private def box34449_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram3_right 0 0 1 9 (21366643384856) true).map Grid.toRows)
private def box34449_8_gram5_right : Option (Grid 11) := box34449_8_gram5_rightRows.map Grid.ofRows
private theorem box34449_8_gram5_right_eq : splitChild? row34449Orientation.signs box34449_8_gram3_right 0 0 1 9 (21366643384856) true = box34449_8_gram5_right := by decide +kernel

private def box34449_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram5_left.bind (run row34449Orientation.signs 8 0x70646072706276919671607470646072769196817194709386919651964194319031))).map Grid.toRows)
private def box34449_8_gram6_run0 : Option (Grid 11) := box34449_8_gram6_run0Rows.map Grid.ofRows
private theorem box34449_8_gram6_run0_eq : (box34449_8_gram5_left.bind (run row34449Orientation.signs 8 0x70646072706276919671607470646072769196817194709386919651964194319031)) = box34449_8_gram6_run0 := by decide +kernel

private def box34449_8_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram6_run0.bind (run row34449Orientation.signs 8 0x706460727062769196716074706460727691))).map Grid.toRows)
private def box34449_8_gram6_run8 : Option (Grid 11) := box34449_8_gram6_run8Rows.map Grid.ofRows
private theorem box34449_8_gram6_run8_eq : (box34449_8_gram6_run0.bind (run row34449Orientation.signs 8 0x706460727062769196716074706460727691)) = box34449_8_gram6_run8 := by decide +kernel

private def box34449_8_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram6_run8.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_8_gram6_run16 : Option (Grid 11) := box34449_8_gram6_run16Rows.map Grid.ofRows
private theorem box34449_8_gram6_run16_eq : (box34449_8_gram6_run8.bind (run row34449Orientation.signs 1 0x7064)) = box34449_8_gram6_run16 := by decide +kernel

private theorem box34449_8_gram6_run : box34449_8_gram5_left.bind (run row34449Orientation.signs 17 0x70646072706276919671607470646072769196817194709386919651964194319031) = box34449_8_gram6_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x70646072706276919671607470646072769196817194709386919651964194319031 box34449_8_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x706460727062769196716074706460727691 box34449_8_gram6_run8_eq (box34449_8_gram6_run16_eq))

def box34449_8_gram6 : Tree 11 := .close 17 0x70646072706276919671607470646072769196817194709386919651964194319031
private theorem box34449_8_gram6_checked : box34449_8_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram6_run (by decide +kernel)

private def box34449_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram5_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_8_gram7_run0 : Option (Grid 11) := box34449_8_gram7_run0Rows.map Grid.ofRows
private theorem box34449_8_gram7_run0_eq : (box34449_8_gram5_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_8_gram7_run0 := by decide +kernel

private theorem box34449_8_gram7_run : box34449_8_gram5_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_8_gram7_run0 :=
  box34449_8_gram7_run0_eq

private def box34449_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram7_run0 0 0 3 9 (-122349429750259) false).map Grid.toRows)
private def box34449_8_gram7_left : Option (Grid 11) := box34449_8_gram7_leftRows.map Grid.ofRows
private theorem box34449_8_gram7_left_eq : splitChild? row34449Orientation.signs box34449_8_gram7_run0 0 0 3 9 (-122349429750259) false = box34449_8_gram7_left := by decide +kernel

private def box34449_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram7_run0 0 0 3 9 (-122349429750259) true).map Grid.toRows)
private def box34449_8_gram7_right : Option (Grid 11) := box34449_8_gram7_rightRows.map Grid.ofRows
private theorem box34449_8_gram7_right_eq : splitChild? row34449Orientation.signs box34449_8_gram7_run0 0 0 3 9 (-122349429750259) true = box34449_8_gram7_right := by decide +kernel

private def box34449_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram7_left.bind (run row34449Orientation.signs 8 0x976196707640714061407130706460727062769196816081964071408610967470648073607276818793709390737398719494319031))).map Grid.toRows)
private def box34449_8_gram8_run0 : Option (Grid 11) := box34449_8_gram8_run0Rows.map Grid.ofRows
private theorem box34449_8_gram8_run0_eq : (box34449_8_gram7_left.bind (run row34449Orientation.signs 8 0x976196707640714061407130706460727062769196816081964071408610967470648073607276818793709390737398719494319031)) = box34449_8_gram8_run0 := by decide +kernel

private def box34449_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram8_run0.bind (run row34449Orientation.signs 8 0x9761967076407140614071307064607270627691968160819640714086109674706480736072))).map Grid.toRows)
private def box34449_8_gram8_run8 : Option (Grid 11) := box34449_8_gram8_run8Rows.map Grid.ofRows
private theorem box34449_8_gram8_run8_eq : (box34449_8_gram8_run0.bind (run row34449Orientation.signs 8 0x9761967076407140614071307064607270627691968160819640714086109674706480736072)) = box34449_8_gram8_run8 := by decide +kernel

private def box34449_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram8_run8.bind (run row34449Orientation.signs 8 0x97619670764071406140713070646072706276919681))).map Grid.toRows)
private def box34449_8_gram8_run16 : Option (Grid 11) := box34449_8_gram8_run16Rows.map Grid.ofRows
private theorem box34449_8_gram8_run16_eq : (box34449_8_gram8_run8.bind (run row34449Orientation.signs 8 0x97619670764071406140713070646072706276919681)) = box34449_8_gram8_run16 := by decide +kernel

private def box34449_8_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram8_run16.bind (run row34449Orientation.signs 3 0x976196707640))).map Grid.toRows)
private def box34449_8_gram8_run24 : Option (Grid 11) := box34449_8_gram8_run24Rows.map Grid.ofRows
private theorem box34449_8_gram8_run24_eq : (box34449_8_gram8_run16.bind (run row34449Orientation.signs 3 0x976196707640)) = box34449_8_gram8_run24 := by decide +kernel

private theorem box34449_8_gram8_run : box34449_8_gram7_left.bind (run row34449Orientation.signs 27 0x976196707640714061407130706460727062769196816081964071408610967470648073607276818793709390737398719494319031) = box34449_8_gram8_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x976196707640714061407130706460727062769196816081964071408610967470648073607276818793709390737398719494319031 box34449_8_gram8_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x9761967076407140614071307064607270627691968160819640714086109674706480736072 box34449_8_gram8_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x97619670764071406140713070646072706276919681 box34449_8_gram8_run16_eq (box34449_8_gram8_run24_eq)))

def box34449_8_gram8 : Tree 11 := .close 27 0x976196707640714061407130706460727062769196816081964071408610967470648073607276818793709390737398719494319031
private theorem box34449_8_gram8_checked : box34449_8_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram8_run (by decide +kernel)

private def box34449_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram7_right.bind (run row34449Orientation.signs 8 0x6074607276919681867170317194879396419431))).map Grid.toRows)
private def box34449_8_gram9_run0 : Option (Grid 11) := box34449_8_gram9_run0Rows.map Grid.ofRows
private theorem box34449_8_gram9_run0_eq : (box34449_8_gram7_right.bind (run row34449Orientation.signs 8 0x6074607276919681867170317194879396419431)) = box34449_8_gram9_run0 := by decide +kernel

private def box34449_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram9_run0.bind (run row34449Orientation.signs 2 0x60746072))).map Grid.toRows)
private def box34449_8_gram9_run8 : Option (Grid 11) := box34449_8_gram9_run8Rows.map Grid.ofRows
private theorem box34449_8_gram9_run8_eq : (box34449_8_gram9_run0.bind (run row34449Orientation.signs 2 0x60746072)) = box34449_8_gram9_run8 := by decide +kernel

private theorem box34449_8_gram9_run : box34449_8_gram7_right.bind (run row34449Orientation.signs 10 0x6074607276919681867170317194879396419431) = box34449_8_gram9_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6074607276919681867170317194879396419431 box34449_8_gram9_run0_eq (box34449_8_gram9_run8_eq)

def box34449_8_gram9 : Tree 11 := .close 10 0x6074607276919681867170317194879396419431
private theorem box34449_8_gram9_checked : box34449_8_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram9_run (by decide +kernel)

def box34449_8_gram7 : Tree 11 := .split 2 0x90419431 3 9 (-122349429750259) box34449_8_gram8 box34449_8_gram9
private theorem box34449_8_gram7_checked : box34449_8_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram7_run box34449_8_gram7_left_eq box34449_8_gram7_right_eq box34449_8_gram8_checked box34449_8_gram9_checked

def box34449_8_gram5 : Tree 11 := .split 0 0x0 1 9 (21366643384856) box34449_8_gram6 box34449_8_gram7
private theorem box34449_8_gram5_checked : box34449_8_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram5_run box34449_8_gram5_left_eq box34449_8_gram5_right_eq box34449_8_gram6_checked box34449_8_gram7_checked

def box34449_8_gram3 : Tree 11 := .split 0 0x0 3 9 (-147595126341609) box34449_8_gram4 box34449_8_gram5
private theorem box34449_8_gram3_checked : box34449_8_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram3_run box34449_8_gram3_left_eq box34449_8_gram3_right_eq box34449_8_gram4_checked box34449_8_gram5_checked

private def box34449_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_8_gram10_run0 : Option (Grid 11) := box34449_8_gram10_run0Rows.map Grid.ofRows
private theorem box34449_8_gram10_run0_eq : (box34449_8_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_8_gram10_run0 := by decide +kernel

private theorem box34449_8_gram10_run : box34449_8_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_8_gram10_run0 :=
  box34449_8_gram10_run0_eq

private def box34449_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram10_run0 0 0 3 9 (-137842238022045) false).map Grid.toRows)
private def box34449_8_gram10_left : Option (Grid 11) := box34449_8_gram10_leftRows.map Grid.ofRows
private theorem box34449_8_gram10_left_eq : splitChild? row34449Orientation.signs box34449_8_gram10_run0 0 0 3 9 (-137842238022045) false = box34449_8_gram10_left := by decide +kernel

private def box34449_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram10_run0 0 0 3 9 (-137842238022045) true).map Grid.toRows)
private def box34449_8_gram10_right : Option (Grid 11) := box34449_8_gram10_rightRows.map Grid.ofRows
private theorem box34449_8_gram10_right_eq : splitChild? row34449Orientation.signs box34449_8_gram10_run0 0 0 3 9 (-137842238022045) true = box34449_8_gram10_right := by decide +kernel

private def box34449_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram10_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398))).map Grid.toRows)
private def box34449_8_gram11_run0 : Option (Grid 11) := box34449_8_gram11_run0Rows.map Grid.ofRows
private theorem box34449_8_gram11_run0_eq : (box34449_8_gram10_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398)) = box34449_8_gram11_run0 := by decide +kernel

private def box34449_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram11_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041))).map Grid.toRows)
private def box34449_8_gram11_run8 : Option (Grid 11) := box34449_8_gram11_run8Rows.map Grid.ofRows
private theorem box34449_8_gram11_run8_eq : (box34449_8_gram11_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041)) = box34449_8_gram11_run8 := by decide +kernel

private def box34449_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram11_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_8_gram11_run16 : Option (Grid 11) := box34449_8_gram11_run16Rows.map Grid.ofRows
private theorem box34449_8_gram11_run16_eq : (box34449_8_gram11_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_8_gram11_run16 := by decide +kernel

private theorem box34449_8_gram11_run : box34449_8_gram10_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681904132709387879394738473714370437398) = box34449_8_gram11_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681904132709387879394738473714370437398 box34449_8_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176819041 box34449_8_gram11_run8_eq (box34449_8_gram11_run16_eq))

def box34449_8_gram11 : Tree 11 := .close 17 0x80648093907386436372607284917681904132709387879394738473714370437398
private theorem box34449_8_gram11_checked : box34449_8_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram11_run (by decide +kernel)

private def box34449_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_8_gram12_run0 : Option (Grid 11) := box34449_8_gram12_run0Rows.map Grid.ofRows
private theorem box34449_8_gram12_run0_eq : (box34449_8_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_8_gram12_run0 := by decide +kernel

private theorem box34449_8_gram12_run : box34449_8_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_8_gram12_run0 :=
  box34449_8_gram12_run0_eq

private def box34449_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram12_run0 0 0 1 9 (71858036567557) false).map Grid.toRows)
private def box34449_8_gram12_left : Option (Grid 11) := box34449_8_gram12_leftRows.map Grid.ofRows
private theorem box34449_8_gram12_left_eq : splitChild? row34449Orientation.signs box34449_8_gram12_run0 0 0 1 9 (71858036567557) false = box34449_8_gram12_left := by decide +kernel

private def box34449_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram12_run0 0 0 1 9 (71858036567557) true).map Grid.toRows)
private def box34449_8_gram12_right : Option (Grid 11) := box34449_8_gram12_rightRows.map Grid.ofRows
private theorem box34449_8_gram12_right_eq : splitChild? row34449Orientation.signs box34449_8_gram12_run0 0 0 1 9 (71858036567557) true = box34449_8_gram12_right := by decide +kernel

private def box34449_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram12_left.bind (run row34449Orientation.signs 4 0xa985859190419431))).map Grid.toRows)
private def box34449_8_gram13_run0 : Option (Grid 11) := box34449_8_gram13_run0Rows.map Grid.ofRows
private theorem box34449_8_gram13_run0_eq : (box34449_8_gram12_left.bind (run row34449Orientation.signs 4 0xa985859190419431)) = box34449_8_gram13_run0 := by decide +kernel

private theorem box34449_8_gram13_run : box34449_8_gram12_left.bind (run row34449Orientation.signs 4 0xa985859190419431) = box34449_8_gram13_run0 :=
  box34449_8_gram13_run0_eq

private def box34449_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram13_run0 0 0 3 9 (-117472985590477) false).map Grid.toRows)
private def box34449_8_gram13_left : Option (Grid 11) := box34449_8_gram13_leftRows.map Grid.ofRows
private theorem box34449_8_gram13_left_eq : splitChild? row34449Orientation.signs box34449_8_gram13_run0 0 0 3 9 (-117472985590477) false = box34449_8_gram13_left := by decide +kernel

private def box34449_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram13_run0 0 0 3 9 (-117472985590477) true).map Grid.toRows)
private def box34449_8_gram13_right : Option (Grid 11) := box34449_8_gram13_rightRows.map Grid.ofRows
private theorem box34449_8_gram13_right_eq : splitChild? row34449Orientation.signs box34449_8_gram13_run0 0 0 3 9 (-117472985590477) true = box34449_8_gram13_right := by decide +kernel

private def box34449_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram13_left.bind (run row34449Orientation.signs 8 0x968196a8869196a8a95396728670607270627681a39887939273a953714370436081739880939031))).map Grid.toRows)
private def box34449_8_gram14_run0 : Option (Grid 11) := box34449_8_gram14_run0Rows.map Grid.ofRows
private theorem box34449_8_gram14_run0_eq : (box34449_8_gram13_left.bind (run row34449Orientation.signs 8 0x968196a8869196a8a95396728670607270627681a39887939273a953714370436081739880939031)) = box34449_8_gram14_run0 := by decide +kernel

private def box34449_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram14_run0.bind (run row34449Orientation.signs 8 0x968196a8869196a8a95396728670607270627681a3988793))).map Grid.toRows)
private def box34449_8_gram14_run8 : Option (Grid 11) := box34449_8_gram14_run8Rows.map Grid.ofRows
private theorem box34449_8_gram14_run8_eq : (box34449_8_gram14_run0.bind (run row34449Orientation.signs 8 0x968196a8869196a8a95396728670607270627681a3988793)) = box34449_8_gram14_run8 := by decide +kernel

private def box34449_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram14_run8.bind (run row34449Orientation.signs 4 0x968196a8869196a8))).map Grid.toRows)
private def box34449_8_gram14_run16 : Option (Grid 11) := box34449_8_gram14_run16Rows.map Grid.ofRows
private theorem box34449_8_gram14_run16_eq : (box34449_8_gram14_run8.bind (run row34449Orientation.signs 4 0x968196a8869196a8)) = box34449_8_gram14_run16 := by decide +kernel

private theorem box34449_8_gram14_run : box34449_8_gram13_left.bind (run row34449Orientation.signs 20 0x968196a8869196a8a95396728670607270627681a39887939273a953714370436081739880939031) = box34449_8_gram14_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x968196a8869196a8a95396728670607270627681a39887939273a953714370436081739880939031 box34449_8_gram14_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x968196a8869196a8a95396728670607270627681a3988793 box34449_8_gram14_run8_eq (box34449_8_gram14_run16_eq))

private def box34449_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram14_run16 0 0 1 9 (59235188271882) false).map Grid.toRows)
private def box34449_8_gram14_left : Option (Grid 11) := box34449_8_gram14_leftRows.map Grid.ofRows
private theorem box34449_8_gram14_left_eq : splitChild? row34449Orientation.signs box34449_8_gram14_run16 0 0 1 9 (59235188271882) false = box34449_8_gram14_left := by decide +kernel

private def box34449_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram14_run16 0 0 1 9 (59235188271882) true).map Grid.toRows)
private def box34449_8_gram14_right : Option (Grid 11) := box34449_8_gram14_rightRows.map Grid.ofRows
private theorem box34449_8_gram14_right_eq : splitChild? row34449Orientation.signs box34449_8_gram14_run16 0 0 1 9 (59235188271882) true = box34449_8_gram14_right := by decide +kernel

private def box34449_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram14_left.bind (run row34449Orientation.signs 8 0x9073706276919681608186a571946194967465747593819380938591659154915391968194319031))).map Grid.toRows)
private def box34449_8_gram15_run0 : Option (Grid 11) := box34449_8_gram15_run0Rows.map Grid.ofRows
private theorem box34449_8_gram15_run0_eq : (box34449_8_gram14_left.bind (run row34449Orientation.signs 8 0x9073706276919681608186a571946194967465747593819380938591659154915391968194319031)) = box34449_8_gram15_run0 := by decide +kernel

private def box34449_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram15_run0.bind (run row34449Orientation.signs 8 0x9073706276919681608186a5719461949674657475938193))).map Grid.toRows)
private def box34449_8_gram15_run8 : Option (Grid 11) := box34449_8_gram15_run8Rows.map Grid.ofRows
private theorem box34449_8_gram15_run8_eq : (box34449_8_gram15_run0.bind (run row34449Orientation.signs 8 0x9073706276919681608186a5719461949674657475938193)) = box34449_8_gram15_run8 := by decide +kernel

private def box34449_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram15_run8.bind (run row34449Orientation.signs 4 0x9073706276919681))).map Grid.toRows)
private def box34449_8_gram15_run16 : Option (Grid 11) := box34449_8_gram15_run16Rows.map Grid.ofRows
private theorem box34449_8_gram15_run16_eq : (box34449_8_gram15_run8.bind (run row34449Orientation.signs 4 0x9073706276919681)) = box34449_8_gram15_run16 := by decide +kernel

private theorem box34449_8_gram15_run : box34449_8_gram14_left.bind (run row34449Orientation.signs 20 0x9073706276919681608186a571946194967465747593819380938591659154915391968194319031) = box34449_8_gram15_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x9073706276919681608186a571946194967465747593819380938591659154915391968194319031 box34449_8_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x9073706276919681608186a5719461949674657475938193 box34449_8_gram15_run8_eq (box34449_8_gram15_run16_eq))

def box34449_8_gram15 : Tree 11 := .close 20 0x9073706276919681608186a571946194967465747593819380938591659154915391968194319031
private theorem box34449_8_gram15_checked : box34449_8_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram15_run (by decide +kernel)

private def box34449_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram14_right.bind (run row34449Orientation.signs 8 0x708686a57640654065a8807360727062869176916591608171949674719380937093504385915491509190419431))).map Grid.toRows)
private def box34449_8_gram16_run0 : Option (Grid 11) := box34449_8_gram16_run0Rows.map Grid.ofRows
private theorem box34449_8_gram16_run0_eq : (box34449_8_gram14_right.bind (run row34449Orientation.signs 8 0x708686a57640654065a8807360727062869176916591608171949674719380937093504385915491509190419431)) = box34449_8_gram16_run0 := by decide +kernel

private def box34449_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram16_run0.bind (run row34449Orientation.signs 8 0x708686a57640654065a88073607270628691769165916081719496747193))).map Grid.toRows)
private def box34449_8_gram16_run8 : Option (Grid 11) := box34449_8_gram16_run8Rows.map Grid.ofRows
private theorem box34449_8_gram16_run8_eq : (box34449_8_gram16_run0.bind (run row34449Orientation.signs 8 0x708686a57640654065a88073607270628691769165916081719496747193)) = box34449_8_gram16_run8 := by decide +kernel

private def box34449_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram16_run8.bind (run row34449Orientation.signs 7 0x708686a57640654065a880736072))).map Grid.toRows)
private def box34449_8_gram16_run16 : Option (Grid 11) := box34449_8_gram16_run16Rows.map Grid.ofRows
private theorem box34449_8_gram16_run16_eq : (box34449_8_gram16_run8.bind (run row34449Orientation.signs 7 0x708686a57640654065a880736072)) = box34449_8_gram16_run16 := by decide +kernel

private theorem box34449_8_gram16_run : box34449_8_gram14_right.bind (run row34449Orientation.signs 23 0x708686a57640654065a8807360727062869176916591608171949674719380937093504385915491509190419431) = box34449_8_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x708686a57640654065a8807360727062869176916591608171949674719380937093504385915491509190419431 box34449_8_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x708686a57640654065a88073607270628691769165916081719496747193 box34449_8_gram16_run8_eq (box34449_8_gram16_run16_eq))

def box34449_8_gram16 : Tree 11 := .close 23 0x708686a57640654065a8807360727062869176916591608171949674719380937093504385915491509190419431
private theorem box34449_8_gram16_checked : box34449_8_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram16_run (by decide +kernel)

def box34449_8_gram14 : Tree 11 := .split 20 0x968196a8869196a8a95396728670607270627681a39887939273a953714370436081739880939031 1 9 (59235188271882) box34449_8_gram15 box34449_8_gram16
private theorem box34449_8_gram14_checked : box34449_8_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram14_run box34449_8_gram14_left_eq box34449_8_gram14_right_eq box34449_8_gram15_checked box34449_8_gram16_checked

private def box34449_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram13_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681867196a5719496748793709394319031))).map Grid.toRows)
private def box34449_8_gram17_run0 : Option (Grid 11) := box34449_8_gram17_run0Rows.map Grid.ofRows
private theorem box34449_8_gram17_run0_eq : (box34449_8_gram13_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681867196a5719496748793709394319031)) = box34449_8_gram17_run0 := by decide +kernel

private def box34449_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram17_run0.bind (run row34449Orientation.signs 6 0x762060747064607276919681))).map Grid.toRows)
private def box34449_8_gram17_run8 : Option (Grid 11) := box34449_8_gram17_run8Rows.map Grid.ofRows
private theorem box34449_8_gram17_run8_eq : (box34449_8_gram17_run0.bind (run row34449Orientation.signs 6 0x762060747064607276919681)) = box34449_8_gram17_run8 := by decide +kernel

private theorem box34449_8_gram17_run : box34449_8_gram13_right.bind (run row34449Orientation.signs 14 0x762060747064607276919681867196a5719496748793709394319031) = box34449_8_gram17_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x762060747064607276919681867196a5719496748793709394319031 box34449_8_gram17_run0_eq (box34449_8_gram17_run8_eq)

def box34449_8_gram17 : Tree 11 := .close 14 0x762060747064607276919681867196a5719496748793709394319031
private theorem box34449_8_gram17_checked : box34449_8_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram17_run (by decide +kernel)

def box34449_8_gram13 : Tree 11 := .split 4 0xa985859190419431 3 9 (-117472985590477) box34449_8_gram14 box34449_8_gram17
private theorem box34449_8_gram13_checked : box34449_8_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram13_run box34449_8_gram13_left_eq box34449_8_gram13_right_eq box34449_8_gram14_checked box34449_8_gram17_checked

private def box34449_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591))).map Grid.toRows)
private def box34449_8_gram18_run0 : Option (Grid 11) := box34449_8_gram18_run0Rows.map Grid.ofRows
private theorem box34449_8_gram18_run0_eq : (box34449_8_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591)) = box34449_8_gram18_run0 := by decide +kernel

private theorem box34449_8_gram18_run : box34449_8_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591) = box34449_8_gram18_run0 :=
  box34449_8_gram18_run0_eq

private def box34449_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram18_run0 0 0 3 9 (-117472985590477) false).map Grid.toRows)
private def box34449_8_gram18_left : Option (Grid 11) := box34449_8_gram18_leftRows.map Grid.ofRows
private theorem box34449_8_gram18_left_eq : splitChild? row34449Orientation.signs box34449_8_gram18_run0 0 0 3 9 (-117472985590477) false = box34449_8_gram18_left := by decide +kernel

private def box34449_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram18_run0 0 0 3 9 (-117472985590477) true).map Grid.toRows)
private def box34449_8_gram18_right : Option (Grid 11) := box34449_8_gram18_rightRows.map Grid.ofRows
private theorem box34449_8_gram18_right_eq : splitChild? row34449Orientation.signs box34449_8_gram18_run0 0 0 3 9 (-117472985590477) true = box34449_8_gram18_right := by decide +kernel

private def box34449_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram18_left.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a953714370436081a798a39873988093a95390419431))).map Grid.toRows)
private def box34449_8_gram19_run0 : Option (Grid 11) := box34449_8_gram19_run0Rows.map Grid.ofRows
private theorem box34449_8_gram19_run0_eq : (box34449_8_gram18_left.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a953714370436081a798a39873988093a95390419431)) = box34449_8_gram19_run0 := by decide +kernel

private def box34449_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram19_run0.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a95371437043))).map Grid.toRows)
private def box34449_8_gram19_run8 : Option (Grid 11) := box34449_8_gram19_run8Rows.map Grid.ofRows
private theorem box34449_8_gram19_run8_eq : (box34449_8_gram19_run0.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a95371437043)) = box34449_8_gram19_run8 := by decide +kernel

private def box34449_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram19_run8.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a26171802160714060727062))).map Grid.toRows)
private def box34449_8_gram19_run16 : Option (Grid 11) := box34449_8_gram19_run16Rows.map Grid.ofRows
private theorem box34449_8_gram19_run16_eq : (box34449_8_gram19_run8.bind (run row34449Orientation.signs 8 0x9273321096a8867021607140607270627681a26171802160714060727062)) = box34449_8_gram19_run16 := by decide +kernel

private def box34449_8_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram19_run16.bind (run row34449Orientation.signs 7 0x9273321096a88670216071406072))).map Grid.toRows)
private def box34449_8_gram19_run24 : Option (Grid 11) := box34449_8_gram19_run24Rows.map Grid.ofRows
private theorem box34449_8_gram19_run24_eq : (box34449_8_gram19_run16.bind (run row34449Orientation.signs 7 0x9273321096a88670216071406072)) = box34449_8_gram19_run24 := by decide +kernel

private theorem box34449_8_gram19_run : box34449_8_gram18_left.bind (run row34449Orientation.signs 31 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a953714370436081a798a39873988093a95390419431) = box34449_8_gram19_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a953714370436081a798a39873988093a95390419431 box34449_8_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 15 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a95371437043 box34449_8_gram19_run8_eq (run_from_eq row34449Orientation.signs 8 7 0x9273321096a8867021607140607270627681a26171802160714060727062 box34449_8_gram19_run16_eq (box34449_8_gram19_run24_eq)))

private def box34449_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram19_run24 0 0 1 9 (84480884863232) false).map Grid.toRows)
private def box34449_8_gram19_left : Option (Grid 11) := box34449_8_gram19_leftRows.map Grid.ofRows
private theorem box34449_8_gram19_left_eq : splitChild? row34449Orientation.signs box34449_8_gram19_run24 0 0 1 9 (84480884863232) false = box34449_8_gram19_left := by decide +kernel

private def box34449_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram19_run24 0 0 1 9 (84480884863232) true).map Grid.toRows)
private def box34449_8_gram19_right : Option (Grid 11) := box34449_8_gram19_rightRows.map Grid.ofRows
private theorem box34449_8_gram19_right_eq : splitChild? row34449Orientation.signs box34449_8_gram19_run24 0 0 1 9 (84480884863232) true = box34449_8_gram19_right := by decide +kernel

private def box34449_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram19_left.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674a7648093a45385915491968190419431))).map Grid.toRows)
private def box34449_8_gram20_run0 : Option (Grid 11) := box34449_8_gram20_run0Rows.map Grid.ofRows
private theorem box34449_8_gram20_run0_eq : (box34449_8_gram19_left.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674a7648093a45385915491968190419431)) = box34449_8_gram20_run0 := by decide +kernel

private def box34449_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram20_run0.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674))).map Grid.toRows)
private def box34449_8_gram20_run8 : Option (Grid 11) := box34449_8_gram20_run8Rows.map Grid.ofRows
private theorem box34449_8_gram20_run8_eq : (box34449_8_gram20_run0.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674)) = box34449_8_gram20_run8 := by decide +kernel

private def box34449_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram20_run8.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a75360727062))).map Grid.toRows)
private def box34449_8_gram20_run16 : Option (Grid 11) := box34449_8_gram20_run16Rows.map Grid.ofRows
private theorem box34449_8_gram20_run16_eq : (box34449_8_gram20_run8.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a75360727062)) = box34449_8_gram20_run16 := by decide +kernel

private def box34449_8_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram20_run16.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a2612180))).map Grid.toRows)
private def box34449_8_gram20_run24 : Option (Grid 11) := box34449_8_gram20_run24Rows.map Grid.ofRows
private theorem box34449_8_gram20_run24_eq : (box34449_8_gram20_run16.bind (run row34449Orientation.signs 8 0x61a881a6a1956174a973a7627691a2612180)) = box34449_8_gram20_run24 := by decide +kernel

private def box34449_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram20_run24.bind (run row34449Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box34449_8_gram20_run32 : Option (Grid 11) := box34449_8_gram20_run32Rows.map Grid.ofRows
private theorem box34449_8_gram20_run32_eq : (box34449_8_gram20_run24.bind (run row34449Orientation.signs 1 0x61a8)) = box34449_8_gram20_run32 := by decide +kernel

private theorem box34449_8_gram20_run : box34449_8_gram19_left.bind (run row34449Orientation.signs 33 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674a7648093a45385915491968190419431) = box34449_8_gram20_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674a7648093a45385915491968190419431 box34449_8_gram20_run0_eq (run_from_eq row34449Orientation.signs 8 17 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674 box34449_8_gram20_run8_eq (run_from_eq row34449Orientation.signs 8 9 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a75360727062 box34449_8_gram20_run16_eq (run_from_eq row34449Orientation.signs 8 1 0x61a881a6a1956174a973a7627691a2612180 box34449_8_gram20_run24_eq (box34449_8_gram20_run32_eq))))

def box34449_8_gram20 : Tree 11 := .close 33 0x61a881a6a1956174a973a7627691a261218086707640714082a6a273a7536072706296a17691608186707598a195a9859674a7648093a45385915491968190419431
private theorem box34449_8_gram20_checked : box34449_8_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram20_run (by decide +kernel)

private def box34449_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram19_right.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a453706260814290a387a7648093a4537591549190419431))).map Grid.toRows)
private def box34449_8_gram21_run0 : Option (Grid 11) := box34449_8_gram21_run0Rows.map Grid.ofRows
private theorem box34449_8_gram21_run0_eq : (box34449_8_gram19_right.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a453706260814290a387a7648093a4537591549190419431)) = box34449_8_gram21_run0 := by decide +kernel

private def box34449_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram21_run0.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a453706260814290))).map Grid.toRows)
private def box34449_8_gram21_run8 : Option (Grid 11) := box34449_8_gram21_run8Rows.map Grid.ofRows
private theorem box34449_8_gram21_run8_eq : (box34449_8_gram21_run0.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a453706260814290)) = box34449_8_gram21_run8 := by decide +kernel

private def box34449_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram21_run8.bind (run row34449Orientation.signs 4 0x4032324142313270))).map Grid.toRows)
private def box34449_8_gram21_run16 : Option (Grid 11) := box34449_8_gram21_run16Rows.map Grid.ofRows
private theorem box34449_8_gram21_run16_eq : (box34449_8_gram21_run8.bind (run row34449Orientation.signs 4 0x4032324142313270)) = box34449_8_gram21_run16 := by decide +kernel

private theorem box34449_8_gram21_run : box34449_8_gram19_right.bind (run row34449Orientation.signs 20 0x4032324142313270214042a6a273a753a453706260814290a387a7648093a4537591549190419431) = box34449_8_gram21_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x4032324142313270214042a6a273a753a453706260814290a387a7648093a4537591549190419431 box34449_8_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x4032324142313270214042a6a273a753a453706260814290 box34449_8_gram21_run8_eq (box34449_8_gram21_run16_eq))

def box34449_8_gram21 : Tree 11 := .close 20 0x4032324142313270214042a6a273a753a453706260814290a387a7648093a4537591549190419431
private theorem box34449_8_gram21_checked : box34449_8_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram21_run (by decide +kernel)

def box34449_8_gram19 : Tree 11 := .split 31 0x9273321096a8867021607140607270627681a261718021607140607270627681a398a19587938273a953714370436081a798a39873988093a95390419431 1 9 (84480884863232) box34449_8_gram20 box34449_8_gram21
private theorem box34449_8_gram19_checked : box34449_8_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram19_run box34449_8_gram19_left_eq box34449_8_gram19_right_eq box34449_8_gram20_checked box34449_8_gram21_checked

private def box34449_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram18_right.bind (run row34449Orientation.signs 4 0xa953768187937593))).map Grid.toRows)
private def box34449_8_gram22_run0 : Option (Grid 11) := box34449_8_gram22_run0Rows.map Grid.ofRows
private theorem box34449_8_gram22_run0_eq : (box34449_8_gram18_right.bind (run row34449Orientation.signs 4 0xa953768187937593)) = box34449_8_gram22_run0 := by decide +kernel

private theorem box34449_8_gram22_run : box34449_8_gram18_right.bind (run row34449Orientation.signs 4 0xa953768187937593) = box34449_8_gram22_run0 :=
  box34449_8_gram22_run0_eq

private def box34449_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram22_run0 0 0 1 9 (84480884863232) false).map Grid.toRows)
private def box34449_8_gram22_left : Option (Grid 11) := box34449_8_gram22_leftRows.map Grid.ofRows
private theorem box34449_8_gram22_left_eq : splitChild? row34449Orientation.signs box34449_8_gram22_run0 0 0 1 9 (84480884863232) false = box34449_8_gram22_left := by decide +kernel

private def box34449_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram22_run0 0 0 1 9 (84480884863232) true).map Grid.toRows)
private def box34449_8_gram22_right : Option (Grid 11) := box34449_8_gram22_rightRows.map Grid.ofRows
private theorem box34449_8_gram22_right_eq : splitChild? row34449Orientation.signs box34449_8_gram22_run0 0 0 1 9 (84480884863232) true = box34449_8_gram22_right := by decide +kernel

private def box34449_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram22_left.bind (run row34449Orientation.signs 8 0x7064607270627681708160817194809394319031))).map Grid.toRows)
private def box34449_8_gram23_run0 : Option (Grid 11) := box34449_8_gram23_run0Rows.map Grid.ofRows
private theorem box34449_8_gram23_run0_eq : (box34449_8_gram22_left.bind (run row34449Orientation.signs 8 0x7064607270627681708160817194809394319031)) = box34449_8_gram23_run0 := by decide +kernel

private def box34449_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram23_run0.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_8_gram23_run8 : Option (Grid 11) := box34449_8_gram23_run8Rows.map Grid.ofRows
private theorem box34449_8_gram23_run8_eq : (box34449_8_gram23_run0.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_8_gram23_run8 := by decide +kernel

private theorem box34449_8_gram23_run : box34449_8_gram22_left.bind (run row34449Orientation.signs 10 0x7064607270627681708160817194809394319031) = box34449_8_gram23_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7064607270627681708160817194809394319031 box34449_8_gram23_run0_eq (box34449_8_gram23_run8_eq)

def box34449_8_gram23 : Tree 11 := .close 10 0x7064607270627681708160817194809394319031
private theorem box34449_8_gram23_checked : box34449_8_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram23_run (by decide +kernel)

private def box34449_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram22_right.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a98596746574809370938591549190419431))).map Grid.toRows)
private def box34449_8_gram24_run0 : Option (Grid 11) := box34449_8_gram24_run0Rows.map Grid.ofRows
private theorem box34449_8_gram24_run0_eq : (box34449_8_gram22_right.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a98596746574809370938591549190419431)) = box34449_8_gram24_run0 := by decide +kernel

private def box34449_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run0.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a985))).map Grid.toRows)
private def box34449_8_gram24_run8 : Option (Grid 11) := box34449_8_gram24_run8Rows.map Grid.ofRows
private theorem box34449_8_gram24_run8_eq : (box34449_8_gram24_run0.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a985)) = box34449_8_gram24_run8 := by decide +kernel

private def box34449_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run8.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8))).map Grid.toRows)
private def box34449_8_gram24_run16 : Option (Grid 11) := box34449_8_gram24_run16Rows.map Grid.ofRows
private theorem box34449_8_gram24_run16_eq : (box34449_8_gram24_run8.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8)) = box34449_8_gram24_run16 := by decide +kernel

private def box34449_8_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run16.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a59674))).map Grid.toRows)
private def box34449_8_gram24_run24 : Option (Grid 11) := box34449_8_gram24_run24Rows.map Grid.ofRows
private theorem box34449_8_gram24_run24_eq : (box34449_8_gram24_run16.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a59674)) = box34449_8_gram24_run24 := by decide +kernel

private def box34449_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run24.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a5967480939073607270627691))).map Grid.toRows)
private def box34449_8_gram24_run32 : Option (Grid 11) := box34449_8_gram24_run32Rows.map Grid.ofRows
private theorem box34449_8_gram24_run32_eq : (box34449_8_gram24_run24.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a5967480939073607270627691)) = box34449_8_gram24_run32 := by decide +kernel

private def box34449_8_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run32.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470))).map Grid.toRows)
private def box34449_8_gram24_run40 : Option (Grid 11) := box34449_8_gram24_run40Rows.map Grid.ofRows
private theorem box34449_8_gram24_run40_eq : (box34449_8_gram24_run32.bind (run row34449Orientation.signs 8 0x8760762086a570946094967465749074809390736072706276915491968160819470)) = box34449_8_gram24_run40 := by decide +kernel

private def box34449_8_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run40.bind (run row34449Orientation.signs 8 0x8760762086a5709460949674657490748093))).map Grid.toRows)
private def box34449_8_gram24_run48 : Option (Grid 11) := box34449_8_gram24_run48Rows.map Grid.ofRows
private theorem box34449_8_gram24_run48_eq : (box34449_8_gram24_run40.bind (run row34449Orientation.signs 8 0x8760762086a5709460949674657490748093)) = box34449_8_gram24_run48 := by decide +kernel

private def box34449_8_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram24_run48.bind (run row34449Orientation.signs 1 0x8760))).map Grid.toRows)
private def box34449_8_gram24_run56 : Option (Grid 11) := box34449_8_gram24_run56Rows.map Grid.ofRows
private theorem box34449_8_gram24_run56_eq : (box34449_8_gram24_run48.bind (run row34449Orientation.signs 1 0x8760)) = box34449_8_gram24_run56 := by decide +kernel

private theorem box34449_8_gram24_run : box34449_8_gram22_right.bind (run row34449Orientation.signs 57 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a98596746574809370938591549190419431) = box34449_8_gram24_run56 :=
  run_from_eq row34449Orientation.signs 8 49 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a98596746574809370938591549190419431 box34449_8_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 41 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a985 box34449_8_gram24_run8_eq (run_from_eq row34449Orientation.signs 8 33 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8 box34449_8_gram24_run16_eq (run_from_eq row34449Orientation.signs 8 25 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a59674 box34449_8_gram24_run24_eq (run_from_eq row34449Orientation.signs 8 17 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a5967480939073607270627691 box34449_8_gram24_run32_eq (run_from_eq row34449Orientation.signs 8 9 0x8760762086a570946094967465749074809390736072706276915491968160819470 box34449_8_gram24_run40_eq (run_from_eq row34449Orientation.signs 8 1 0x8760762086a5709460949674657490748093 box34449_8_gram24_run48_eq (box34449_8_gram24_run56_eq)))))))

def box34449_8_gram24 : Tree 11 := .close 57 0x8760762086a570946094967465749074809390736072706276915491968160819470714086a59674809390736072706276916591968160817180947065a886a5967470628691769165919681718096a865a8a953706286916081a39896a58195a98596746574809370938591549190419431
private theorem box34449_8_gram24_checked : box34449_8_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram24_run (by decide +kernel)

def box34449_8_gram22 : Tree 11 := .split 4 0xa953768187937593 1 9 (84480884863232) box34449_8_gram23 box34449_8_gram24
private theorem box34449_8_gram22_checked : box34449_8_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram22_run box34449_8_gram22_left_eq box34449_8_gram22_right_eq box34449_8_gram23_checked box34449_8_gram24_checked

def box34449_8_gram18 : Tree 11 := .split 2 0xa9858591 3 9 (-117472985590477) box34449_8_gram19 box34449_8_gram22
private theorem box34449_8_gram18_checked : box34449_8_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram18_run box34449_8_gram18_left_eq box34449_8_gram18_right_eq box34449_8_gram19_checked box34449_8_gram22_checked

def box34449_8_gram12 : Tree 11 := .split 3 0x857376818793 1 9 (71858036567557) box34449_8_gram13 box34449_8_gram18
private theorem box34449_8_gram12_checked : box34449_8_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram12_run box34449_8_gram12_left_eq box34449_8_gram12_right_eq box34449_8_gram13_checked box34449_8_gram18_checked

def box34449_8_gram10 : Tree 11 := .split 1 0x9341 3 9 (-137842238022045) box34449_8_gram11 box34449_8_gram12
private theorem box34449_8_gram10_checked : box34449_8_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram10_run box34449_8_gram10_left_eq box34449_8_gram10_right_eq box34449_8_gram11_checked box34449_8_gram12_checked

def box34449_8_gram2 : Tree 11 := .split 1 0x9083 1 9 (46612339976207) box34449_8_gram3 box34449_8_gram10
private theorem box34449_8_gram2_checked : box34449_8_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram2_run box34449_8_gram2_left_eq box34449_8_gram2_right_eq box34449_8_gram3_checked box34449_8_gram10_checked

private def box34449_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram1_right.bind (run row34449Orientation.signs 2 0x71957593))).map Grid.toRows)
private def box34449_8_gram25_run0 : Option (Grid 11) := box34449_8_gram25_run0Rows.map Grid.ofRows
private theorem box34449_8_gram25_run0_eq : (box34449_8_gram1_right.bind (run row34449Orientation.signs 2 0x71957593)) = box34449_8_gram25_run0 := by decide +kernel

private theorem box34449_8_gram25_run : box34449_8_gram1_right.bind (run row34449Orientation.signs 2 0x71957593) = box34449_8_gram25_run0 :=
  box34449_8_gram25_run0_eq

private def box34449_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram25_run0 0 0 1 9 (46612339976207) false).map Grid.toRows)
private def box34449_8_gram25_left : Option (Grid 11) := box34449_8_gram25_leftRows.map Grid.ofRows
private theorem box34449_8_gram25_left_eq : splitChild? row34449Orientation.signs box34449_8_gram25_run0 0 0 1 9 (46612339976207) false = box34449_8_gram25_left := by decide +kernel

private def box34449_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram25_run0 0 0 1 9 (46612339976207) true).map Grid.toRows)
private def box34449_8_gram25_right : Option (Grid 11) := box34449_8_gram25_rightRows.map Grid.ofRows
private theorem box34449_8_gram25_right_eq : splitChild? row34449Orientation.signs box34449_8_gram25_run0 0 0 1 9 (46612339976207) true = box34449_8_gram25_right := by decide +kernel

private def box34449_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram25_left.bind (run row34449Orientation.signs 8 0x73207310706471936072703276917391937170317195967476536591968196419431))).map Grid.toRows)
private def box34449_8_gram26_run0 : Option (Grid 11) := box34449_8_gram26_run0Rows.map Grid.ofRows
private theorem box34449_8_gram26_run0_eq : (box34449_8_gram25_left.bind (run row34449Orientation.signs 8 0x73207310706471936072703276917391937170317195967476536591968196419431)) = box34449_8_gram26_run0 := by decide +kernel

private def box34449_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram26_run0.bind (run row34449Orientation.signs 8 0x732073107064719360727032769173919371))).map Grid.toRows)
private def box34449_8_gram26_run8 : Option (Grid 11) := box34449_8_gram26_run8Rows.map Grid.ofRows
private theorem box34449_8_gram26_run8_eq : (box34449_8_gram26_run0.bind (run row34449Orientation.signs 8 0x732073107064719360727032769173919371)) = box34449_8_gram26_run8 := by decide +kernel

private def box34449_8_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram26_run8.bind (run row34449Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34449_8_gram26_run16 : Option (Grid 11) := box34449_8_gram26_run16Rows.map Grid.ofRows
private theorem box34449_8_gram26_run16_eq : (box34449_8_gram26_run8.bind (run row34449Orientation.signs 1 0x7320)) = box34449_8_gram26_run16 := by decide +kernel

private theorem box34449_8_gram26_run : box34449_8_gram25_left.bind (run row34449Orientation.signs 17 0x73207310706471936072703276917391937170317195967476536591968196419431) = box34449_8_gram26_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x73207310706471936072703276917391937170317195967476536591968196419431 box34449_8_gram26_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x732073107064719360727032769173919371 box34449_8_gram26_run8_eq (box34449_8_gram26_run16_eq))

def box34449_8_gram26 : Tree 11 := .close 17 0x73207310706471936072703276917391937170317195967476536591968196419431
private theorem box34449_8_gram26_checked : box34449_8_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram26_run (by decide +kernel)

private def box34449_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram25_right.bind (run row34449Orientation.signs 2 0x90519431))).map Grid.toRows)
private def box34449_8_gram27_run0 : Option (Grid 11) := box34449_8_gram27_run0Rows.map Grid.ofRows
private theorem box34449_8_gram27_run0_eq : (box34449_8_gram25_right.bind (run row34449Orientation.signs 2 0x90519431)) = box34449_8_gram27_run0 := by decide +kernel

private theorem box34449_8_gram27_run : box34449_8_gram25_right.bind (run row34449Orientation.signs 2 0x90519431) = box34449_8_gram27_run0 :=
  box34449_8_gram27_run0_eq

private def box34449_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram27_run0 0 0 3 9 (-46612339976207) false).map Grid.toRows)
private def box34449_8_gram27_left : Option (Grid 11) := box34449_8_gram27_leftRows.map Grid.ofRows
private theorem box34449_8_gram27_left_eq : splitChild? row34449Orientation.signs box34449_8_gram27_run0 0 0 3 9 (-46612339976207) false = box34449_8_gram27_left := by decide +kernel

private def box34449_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram27_run0 0 0 3 9 (-46612339976207) true).map Grid.toRows)
private def box34449_8_gram27_right : Option (Grid 11) := box34449_8_gram27_rightRows.map Grid.ofRows
private theorem box34449_8_gram27_right_eq : splitChild? row34449Orientation.signs box34449_8_gram27_run0 0 0 3 9 (-46612339976207) true = box34449_8_gram27_right := by decide +kernel

private def box34449_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram27_left.bind (run row34449Orientation.signs 3 0x768187939043))).map Grid.toRows)
private def box34449_8_gram28_run0 : Option (Grid 11) := box34449_8_gram28_run0Rows.map Grid.ofRows
private theorem box34449_8_gram28_run0_eq : (box34449_8_gram27_left.bind (run row34449Orientation.signs 3 0x768187939043)) = box34449_8_gram28_run0 := by decide +kernel

private theorem box34449_8_gram28_run : box34449_8_gram27_left.bind (run row34449Orientation.signs 3 0x768187939043) = box34449_8_gram28_run0 :=
  box34449_8_gram28_run0_eq

private def box34449_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram28_run0 0 0 1 9 (71858036567557) false).map Grid.toRows)
private def box34449_8_gram28_left : Option (Grid 11) := box34449_8_gram28_leftRows.map Grid.ofRows
private theorem box34449_8_gram28_left_eq : splitChild? row34449Orientation.signs box34449_8_gram28_run0 0 0 1 9 (71858036567557) false = box34449_8_gram28_left := by decide +kernel

private def box34449_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram28_run0 0 0 1 9 (71858036567557) true).map Grid.toRows)
private def box34449_8_gram28_right : Option (Grid 11) := box34449_8_gram28_rightRows.map Grid.ofRows
private theorem box34449_8_gram28_right_eq : splitChild? row34449Orientation.signs box34449_8_gram28_run0 0 0 1 9 (71858036567557) true = box34449_8_gram28_right := by decide +kernel

private def box34449_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram28_left.bind (run row34449Orientation.signs 8 0x61202197607471939273769196819671867132709640923071949674709394319031))).map Grid.toRows)
private def box34449_8_gram29_run0 : Option (Grid 11) := box34449_8_gram29_run0Rows.map Grid.ofRows
private theorem box34449_8_gram29_run0_eq : (box34449_8_gram28_left.bind (run row34449Orientation.signs 8 0x61202197607471939273769196819671867132709640923071949674709394319031)) = box34449_8_gram29_run0 := by decide +kernel

private def box34449_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram29_run0.bind (run row34449Orientation.signs 8 0x612021976074719392737691968196718671))).map Grid.toRows)
private def box34449_8_gram29_run8 : Option (Grid 11) := box34449_8_gram29_run8Rows.map Grid.ofRows
private theorem box34449_8_gram29_run8_eq : (box34449_8_gram29_run0.bind (run row34449Orientation.signs 8 0x612021976074719392737691968196718671)) = box34449_8_gram29_run8 := by decide +kernel

private def box34449_8_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram29_run8.bind (run row34449Orientation.signs 1 0x6120))).map Grid.toRows)
private def box34449_8_gram29_run16 : Option (Grid 11) := box34449_8_gram29_run16Rows.map Grid.ofRows
private theorem box34449_8_gram29_run16_eq : (box34449_8_gram29_run8.bind (run row34449Orientation.signs 1 0x6120)) = box34449_8_gram29_run16 := by decide +kernel

private theorem box34449_8_gram29_run : box34449_8_gram28_left.bind (run row34449Orientation.signs 17 0x61202197607471939273769196819671867132709640923071949674709394319031) = box34449_8_gram29_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x61202197607471939273769196819671867132709640923071949674709394319031 box34449_8_gram29_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x612021976074719392737691968196718671 box34449_8_gram29_run8_eq (box34449_8_gram29_run16_eq))

def box34449_8_gram29 : Tree 11 := .close 17 0x61202197607471939273769196819671867132709640923071949674709394319031
private theorem box34449_8_gram29_checked : box34449_8_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram29_run (by decide +kernel)

private def box34449_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram28_right.bind (run row34449Orientation.signs 5 0x92739073329092739031))).map Grid.toRows)
private def box34449_8_gram30_run0 : Option (Grid 11) := box34449_8_gram30_run0Rows.map Grid.ofRows
private theorem box34449_8_gram30_run0_eq : (box34449_8_gram28_right.bind (run row34449Orientation.signs 5 0x92739073329092739031)) = box34449_8_gram30_run0 := by decide +kernel

private theorem box34449_8_gram30_run : box34449_8_gram28_right.bind (run row34449Orientation.signs 5 0x92739073329092739031) = box34449_8_gram30_run0 :=
  box34449_8_gram30_run0_eq

private def box34449_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram30_run0 0 0 3 9 (-71858036567558) false).map Grid.toRows)
private def box34449_8_gram30_left : Option (Grid 11) := box34449_8_gram30_leftRows.map Grid.ofRows
private theorem box34449_8_gram30_left_eq : splitChild? row34449Orientation.signs box34449_8_gram30_run0 0 0 3 9 (-71858036567558) false = box34449_8_gram30_left := by decide +kernel

private def box34449_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram30_run0 0 0 3 9 (-71858036567558) true).map Grid.toRows)
private def box34449_8_gram30_right : Option (Grid 11) := box34449_8_gram30_rightRows.map Grid.ofRows
private theorem box34449_8_gram30_right_eq : splitChild? row34449Orientation.signs box34449_8_gram30_run0 0 0 3 9 (-71858036567558) true = box34449_8_gram30_right := by decide +kernel

private def box34449_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram30_left.bind (run row34449Orientation.signs 8 0x7064607270327691968196718671764070647193607276819640719496748793709394319031))).map Grid.toRows)
private def box34449_8_gram31_run0 : Option (Grid 11) := box34449_8_gram31_run0Rows.map Grid.ofRows
private theorem box34449_8_gram31_run0_eq : (box34449_8_gram30_left.bind (run row34449Orientation.signs 8 0x7064607270327691968196718671764070647193607276819640719496748793709394319031)) = box34449_8_gram31_run0 := by decide +kernel

private def box34449_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram31_run0.bind (run row34449Orientation.signs 8 0x70646072703276919681967186717640706471936072))).map Grid.toRows)
private def box34449_8_gram31_run8 : Option (Grid 11) := box34449_8_gram31_run8Rows.map Grid.ofRows
private theorem box34449_8_gram31_run8_eq : (box34449_8_gram31_run0.bind (run row34449Orientation.signs 8 0x70646072703276919681967186717640706471936072)) = box34449_8_gram31_run8 := by decide +kernel

private def box34449_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram31_run8.bind (run row34449Orientation.signs 3 0x706460727032))).map Grid.toRows)
private def box34449_8_gram31_run16 : Option (Grid 11) := box34449_8_gram31_run16Rows.map Grid.ofRows
private theorem box34449_8_gram31_run16_eq : (box34449_8_gram31_run8.bind (run row34449Orientation.signs 3 0x706460727032)) = box34449_8_gram31_run16 := by decide +kernel

private theorem box34449_8_gram31_run : box34449_8_gram30_left.bind (run row34449Orientation.signs 19 0x7064607270327691968196718671764070647193607276819640719496748793709394319031) = box34449_8_gram31_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x7064607270327691968196718671764070647193607276819640719496748793709394319031 box34449_8_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x70646072703276919681967186717640706471936072 box34449_8_gram31_run8_eq (box34449_8_gram31_run16_eq))

def box34449_8_gram31 : Tree 11 := .close 19 0x7064607270327691968196718671764070647193607276819640719496748793709394319031
private theorem box34449_8_gram31_checked : box34449_8_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram31_run (by decide +kernel)

private def box34449_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram30_right.bind (run row34449Orientation.signs 8 0x873287918261862182903290734092302130932032107194907481932193809370939273907370329431903132909230))).map Grid.toRows)
private def box34449_8_gram32_run0 : Option (Grid 11) := box34449_8_gram32_run0Rows.map Grid.ofRows
private theorem box34449_8_gram32_run0_eq : (box34449_8_gram30_right.bind (run row34449Orientation.signs 8 0x873287918261862182903290734092302130932032107194907481932193809370939273907370329431903132909230)) = box34449_8_gram32_run0 := by decide +kernel

private def box34449_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram32_run0.bind (run row34449Orientation.signs 8 0x8732879182618621829032907340923021309320321071949074819321938093))).map Grid.toRows)
private def box34449_8_gram32_run8 : Option (Grid 11) := box34449_8_gram32_run8Rows.map Grid.ofRows
private theorem box34449_8_gram32_run8_eq : (box34449_8_gram32_run0.bind (run row34449Orientation.signs 8 0x8732879182618621829032907340923021309320321071949074819321938093)) = box34449_8_gram32_run8 := by decide +kernel

private def box34449_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram32_run8.bind (run row34449Orientation.signs 8 0x87328791826186218290329073409230))).map Grid.toRows)
private def box34449_8_gram32_run16 : Option (Grid 11) := box34449_8_gram32_run16Rows.map Grid.ofRows
private theorem box34449_8_gram32_run16_eq : (box34449_8_gram32_run8.bind (run row34449Orientation.signs 8 0x87328791826186218290329073409230)) = box34449_8_gram32_run16 := by decide +kernel

private theorem box34449_8_gram32_run : box34449_8_gram30_right.bind (run row34449Orientation.signs 24 0x873287918261862182903290734092302130932032107194907481932193809370939273907370329431903132909230) = box34449_8_gram32_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x873287918261862182903290734092302130932032107194907481932193809370939273907370329431903132909230 box34449_8_gram32_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x8732879182618621829032907340923021309320321071949074819321938093 box34449_8_gram32_run8_eq (box34449_8_gram32_run16_eq))

def box34449_8_gram32 : Tree 11 := .close 24 0x873287918261862182903290734092302130932032107194907481932193809370939273907370329431903132909230
private theorem box34449_8_gram32_checked : box34449_8_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram32_run (by decide +kernel)

def box34449_8_gram30 : Tree 11 := .split 5 0x92739073329092739031 3 9 (-71858036567558) box34449_8_gram31 box34449_8_gram32
private theorem box34449_8_gram30_checked : box34449_8_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram30_run box34449_8_gram30_left_eq box34449_8_gram30_right_eq box34449_8_gram31_checked box34449_8_gram32_checked

def box34449_8_gram28 : Tree 11 := .split 3 0x768187939043 1 9 (71858036567557) box34449_8_gram29 box34449_8_gram30
private theorem box34449_8_gram28_checked : box34449_8_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram28_run box34449_8_gram28_left_eq box34449_8_gram28_right_eq box34449_8_gram29_checked box34449_8_gram30_checked

private def box34449_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram27_right.bind (run row34449Orientation.signs 6 0x931090747093907394319031))).map Grid.toRows)
private def box34449_8_gram33_run0 : Option (Grid 11) := box34449_8_gram33_run0Rows.map Grid.ofRows
private theorem box34449_8_gram33_run0_eq : (box34449_8_gram27_right.bind (run row34449Orientation.signs 6 0x931090747093907394319031)) = box34449_8_gram33_run0 := by decide +kernel

private theorem box34449_8_gram33_run : box34449_8_gram27_right.bind (run row34449Orientation.signs 6 0x931090747093907394319031) = box34449_8_gram33_run0 :=
  box34449_8_gram33_run0_eq

def box34449_8_gram33 : Tree 11 := .close 6 0x931090747093907394319031
private theorem box34449_8_gram33_checked : box34449_8_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram33_run (by decide +kernel)

def box34449_8_gram27 : Tree 11 := .split 2 0x90519431 3 9 (-46612339976207) box34449_8_gram28 box34449_8_gram33
private theorem box34449_8_gram27_checked : box34449_8_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram27_run box34449_8_gram27_left_eq box34449_8_gram27_right_eq box34449_8_gram28_checked box34449_8_gram33_checked

def box34449_8_gram25 : Tree 11 := .split 2 0x71957593 1 9 (46612339976207) box34449_8_gram26 box34449_8_gram27
private theorem box34449_8_gram25_checked : box34449_8_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram25_run box34449_8_gram25_left_eq box34449_8_gram25_right_eq box34449_8_gram26_checked box34449_8_gram27_checked

def box34449_8_gram1 : Tree 11 := .split 0 0x0 3 9 (-97103733158908) box34449_8_gram2 box34449_8_gram25
private theorem box34449_8_gram1_checked : box34449_8_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram1_run box34449_8_gram1_left_eq box34449_8_gram1_right_eq box34449_8_gram2_checked box34449_8_gram25_checked

private theorem box34449_8_gram34_run : box34449_8_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_8_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_8_gram0_right

private def box34449_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_right 0 0 3 9 (-80080368145217) false).map Grid.toRows)
private def box34449_8_gram34_left : Option (Grid 11) := box34449_8_gram34_leftRows.map Grid.ofRows
private theorem box34449_8_gram34_left_eq : splitChild? row34449Orientation.signs box34449_8_gram0_right 0 0 3 9 (-80080368145217) false = box34449_8_gram34_left := by decide +kernel

private def box34449_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram0_right 0 0 3 9 (-80080368145217) true).map Grid.toRows)
private def box34449_8_gram34_right : Option (Grid 11) := box34449_8_gram34_rightRows.map Grid.ofRows
private theorem box34449_8_gram34_right_eq : splitChild? row34449Orientation.signs box34449_8_gram0_right 0 0 3 9 (-80080368145217) true = box34449_8_gram34_right := by decide +kernel

private theorem box34449_8_gram35_run : box34449_8_gram34_left.bind (run row34449Orientation.signs 0 0x0) = box34449_8_gram34_left :=
  run_from_zero row34449Orientation.signs 0 box34449_8_gram34_left

private def box34449_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram34_left 0 0 1 9 (140720705757572) false).map Grid.toRows)
private def box34449_8_gram35_left : Option (Grid 11) := box34449_8_gram35_leftRows.map Grid.ofRows
private theorem box34449_8_gram35_left_eq : splitChild? row34449Orientation.signs box34449_8_gram34_left 0 0 1 9 (140720705757572) false = box34449_8_gram35_left := by decide +kernel

private def box34449_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram34_left 0 0 1 9 (140720705757572) true).map Grid.toRows)
private def box34449_8_gram35_right : Option (Grid 11) := box34449_8_gram35_rightRows.map Grid.ofRows
private theorem box34449_8_gram35_right_eq : splitChild? row34449Orientation.signs box34449_8_gram34_left 0 0 1 9 (140720705757572) true = box34449_8_gram35_right := by decide +kernel

private def box34449_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram35_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341))).map Grid.toRows)
private def box34449_8_gram36_run0 : Option (Grid 11) := box34449_8_gram36_run0Rows.map Grid.ofRows
private theorem box34449_8_gram36_run0_eq : (box34449_8_gram35_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341)) = box34449_8_gram36_run0 := by decide +kernel

private theorem box34449_8_gram36_run : box34449_8_gram35_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341) = box34449_8_gram36_run0 :=
  box34449_8_gram36_run0_eq

private def box34449_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram36_run0 0 0 3 9 (-113636459636829) false).map Grid.toRows)
private def box34449_8_gram36_left : Option (Grid 11) := box34449_8_gram36_leftRows.map Grid.ofRows
private theorem box34449_8_gram36_left_eq : splitChild? row34449Orientation.signs box34449_8_gram36_run0 0 0 3 9 (-113636459636829) false = box34449_8_gram36_left := by decide +kernel

private def box34449_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram36_run0 0 0 3 9 (-113636459636829) true).map Grid.toRows)
private def box34449_8_gram36_right : Option (Grid 11) := box34449_8_gram36_rightRows.map Grid.ofRows
private theorem box34449_8_gram36_right_eq : splitChild? row34449Orientation.signs box34449_8_gram36_run0 0 0 3 9 (-113636459636829) true = box34449_8_gram36_right := by decide +kernel

private def box34449_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram36_left.bind (run row34449Orientation.signs 8 0x76206074706460727062768160818790704386a170417398a19571938093a953904390419431))).map Grid.toRows)
private def box34449_8_gram37_run0 : Option (Grid 11) := box34449_8_gram37_run0Rows.map Grid.ofRows
private theorem box34449_8_gram37_run0_eq : (box34449_8_gram36_left.bind (run row34449Orientation.signs 8 0x76206074706460727062768160818790704386a170417398a19571938093a953904390419431)) = box34449_8_gram37_run0 := by decide +kernel

private def box34449_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram37_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062768160818790704386a17041))).map Grid.toRows)
private def box34449_8_gram37_run8 : Option (Grid 11) := box34449_8_gram37_run8Rows.map Grid.ofRows
private theorem box34449_8_gram37_run8_eq : (box34449_8_gram37_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062768160818790704386a17041)) = box34449_8_gram37_run8 := by decide +kernel

private def box34449_8_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram37_run8.bind (run row34449Orientation.signs 3 0x762060747064))).map Grid.toRows)
private def box34449_8_gram37_run16 : Option (Grid 11) := box34449_8_gram37_run16Rows.map Grid.ofRows
private theorem box34449_8_gram37_run16_eq : (box34449_8_gram37_run8.bind (run row34449Orientation.signs 3 0x762060747064)) = box34449_8_gram37_run16 := by decide +kernel

private theorem box34449_8_gram37_run : box34449_8_gram36_left.bind (run row34449Orientation.signs 19 0x76206074706460727062768160818790704386a170417398a19571938093a953904390419431) = box34449_8_gram37_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x76206074706460727062768160818790704386a170417398a19571938093a953904390419431 box34449_8_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x76206074706460727062768160818790704386a17041 box34449_8_gram37_run8_eq (box34449_8_gram37_run16_eq))

def box34449_8_gram37 : Tree 11 := .close 19 0x76206074706460727062768160818790704386a170417398a19571938093a953904390419431
private theorem box34449_8_gram37_checked : box34449_8_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram37_run (by decide +kernel)

private def box34449_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram36_right.bind (run row34449Orientation.signs 3 0x857382738793))).map Grid.toRows)
private def box34449_8_gram38_run0 : Option (Grid 11) := box34449_8_gram38_run0Rows.map Grid.ofRows
private theorem box34449_8_gram38_run0_eq : (box34449_8_gram36_right.bind (run row34449Orientation.signs 3 0x857382738793)) = box34449_8_gram38_run0 := by decide +kernel

private theorem box34449_8_gram38_run : box34449_8_gram36_right.bind (run row34449Orientation.signs 3 0x857382738793) = box34449_8_gram38_run0 :=
  box34449_8_gram38_run0_eq

private def box34449_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram38_run0 0 0 1 9 (118912219458240) false).map Grid.toRows)
private def box34449_8_gram38_left : Option (Grid 11) := box34449_8_gram38_leftRows.map Grid.ofRows
private theorem box34449_8_gram38_left_eq : splitChild? row34449Orientation.signs box34449_8_gram38_run0 0 0 1 9 (118912219458240) false = box34449_8_gram38_left := by decide +kernel

private def box34449_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram38_run0 0 0 1 9 (118912219458240) true).map Grid.toRows)
private def box34449_8_gram38_right : Option (Grid 11) := box34449_8_gram38_rightRows.map Grid.ofRows
private theorem box34449_8_gram38_right_eq : splitChild? row34449Orientation.signs box34449_8_gram38_run0 0 0 1 9 (118912219458240) true = box34449_8_gram38_right := by decide +kernel

private def box34449_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram38_left.bind (run row34449Orientation.signs 5 0x65a1a1955491a9819431))).map Grid.toRows)
private def box34449_8_gram39_run0 : Option (Grid 11) := box34449_8_gram39_run0Rows.map Grid.ofRows
private theorem box34449_8_gram39_run0_eq : (box34449_8_gram38_left.bind (run row34449Orientation.signs 5 0x65a1a1955491a9819431)) = box34449_8_gram39_run0 := by decide +kernel

private theorem box34449_8_gram39_run : box34449_8_gram38_left.bind (run row34449Orientation.signs 5 0x65a1a1955491a9819431) = box34449_8_gram39_run0 :=
  box34449_8_gram39_run0_eq

private def box34449_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram39_run0 0 0 3 9 (-96858413891023) false).map Grid.toRows)
private def box34449_8_gram39_left : Option (Grid 11) := box34449_8_gram39_leftRows.map Grid.ofRows
private theorem box34449_8_gram39_left_eq : splitChild? row34449Orientation.signs box34449_8_gram39_run0 0 0 3 9 (-96858413891023) false = box34449_8_gram39_left := by decide +kernel

private def box34449_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram39_run0 0 0 3 9 (-96858413891023) true).map Grid.toRows)
private def box34449_8_gram39_right : Option (Grid 11) := box34449_8_gram39_rightRows.map Grid.ofRows
private theorem box34449_8_gram39_right_eq : splitChild? row34449Orientation.signs box34449_8_gram39_run0 0 0 3 9 (-96858413891023) true = box34449_8_gram39_right := by decide +kernel

private def box34449_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram39_left.bind (run row34449Orientation.signs 8 0x216060818093827376819051504187937593549190419431))).map Grid.toRows)
private def box34449_8_gram40_run0 : Option (Grid 11) := box34449_8_gram40_run0Rows.map Grid.ofRows
private theorem box34449_8_gram40_run0_eq : (box34449_8_gram39_left.bind (run row34449Orientation.signs 8 0x216060818093827376819051504187937593549190419431)) = box34449_8_gram40_run0 := by decide +kernel

private def box34449_8_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram40_run0.bind (run row34449Orientation.signs 4 0x2160608180938273))).map Grid.toRows)
private def box34449_8_gram40_run8 : Option (Grid 11) := box34449_8_gram40_run8Rows.map Grid.ofRows
private theorem box34449_8_gram40_run8_eq : (box34449_8_gram40_run0.bind (run row34449Orientation.signs 4 0x2160608180938273)) = box34449_8_gram40_run8 := by decide +kernel

private theorem box34449_8_gram40_run : box34449_8_gram39_left.bind (run row34449Orientation.signs 12 0x216060818093827376819051504187937593549190419431) = box34449_8_gram40_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x216060818093827376819051504187937593549190419431 box34449_8_gram40_run0_eq (box34449_8_gram40_run8_eq)

private def box34449_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram40_run8 0 0 1 9 (108007976308574) false).map Grid.toRows)
private def box34449_8_gram40_left : Option (Grid 11) := box34449_8_gram40_leftRows.map Grid.ofRows
private theorem box34449_8_gram40_left_eq : splitChild? row34449Orientation.signs box34449_8_gram40_run8 0 0 1 9 (108007976308574) false = box34449_8_gram40_left := by decide +kernel

private def box34449_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram40_run8 0 0 1 9 (108007976308574) true).map Grid.toRows)
private def box34449_8_gram40_right : Option (Grid 11) := box34449_8_gram40_rightRows.map Grid.ofRows
private theorem box34449_8_gram40_right_eq : splitChild? row34449Orientation.signs box34449_8_gram40_run8 0 0 1 9 (108007976308574) true = box34449_8_gram40_right := by decide +kernel

private def box34449_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram40_left.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5a195a985657485915491a98190419431))).map Grid.toRows)
private def box34449_8_gram41_run0 : Option (Grid 11) := box34449_8_gram41_run0Rows.map Grid.ofRows
private theorem box34449_8_gram41_run0_eq : (box34449_8_gram40_left.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5a195a985657485915491a98190419431)) = box34449_8_gram41_run0 := by decide +kernel

private def box34449_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run0.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5))).map Grid.toRows)
private def box34449_8_gram41_run8 : Option (Grid 11) := box34449_8_gram41_run8Rows.map Grid.ofRows
private theorem box34449_8_gram41_run8_eq : (box34449_8_gram41_run0.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5)) = box34449_8_gram41_run8 := by decide +kernel

private def box34449_8_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run8.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5))).map Grid.toRows)
private def box34449_8_gram41_run16 : Option (Grid 11) := box34449_8_gram41_run16Rows.map Grid.ofRows
private theorem box34449_8_gram41_run16_eq : (box34449_8_gram41_run8.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5)) = box34449_8_gram41_run16 := by decide +kernel

private def box34449_8_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run16.bind (run row34449Orientation.signs 8 0x208686a5659460949064827390438043967286726072549196817681928182618621879084902180947092708270321021979073))).map Grid.toRows)
private def box34449_8_gram41_run24 : Option (Grid 11) := box34449_8_gram41_run24Rows.map Grid.ofRows
private theorem box34449_8_gram41_run24_eq : (box34449_8_gram41_run16.bind (run row34449Orientation.signs 8 0x208686a5659460949064827390438043967286726072549196817681928182618621879084902180947092708270321021979073)) = box34449_8_gram41_run24 := by decide +kernel

private def box34449_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run24.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790))).map Grid.toRows)
private def box34449_8_gram41_run32 : Option (Grid 11) := box34449_8_gram41_run32Rows.map Grid.ofRows
private theorem box34449_8_gram41_run32_eq : (box34449_8_gram41_run24.bind (run row34449Orientation.signs 8 0x208686a56594609490648273904380439672867260725491968176819281826186218790)) = box34449_8_gram41_run32 := by decide +kernel

private def box34449_8_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run32.bind (run row34449Orientation.signs 8 0x208686a565946094906482739043804396728672))).map Grid.toRows)
private def box34449_8_gram41_run40 : Option (Grid 11) := box34449_8_gram41_run40Rows.map Grid.ofRows
private theorem box34449_8_gram41_run40_eq : (box34449_8_gram41_run32.bind (run row34449Orientation.signs 8 0x208686a565946094906482739043804396728672)) = box34449_8_gram41_run40 := by decide +kernel

private def box34449_8_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram41_run40.bind (run row34449Orientation.signs 2 0x208686a5))).map Grid.toRows)
private def box34449_8_gram41_run48 : Option (Grid 11) := box34449_8_gram41_run48Rows.map Grid.ofRows
private theorem box34449_8_gram41_run48_eq : (box34449_8_gram41_run40.bind (run row34449Orientation.signs 2 0x208686a5)) = box34449_8_gram41_run48 := by decide +kernel

private theorem box34449_8_gram41_run : box34449_8_gram40_left.bind (run row34449Orientation.signs 50 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5a195a985657485915491a98190419431) = box34449_8_gram41_run48 :=
  run_from_eq row34449Orientation.signs 8 42 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5a195a985657485915491a98190419431 box34449_8_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 34 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5 box34449_8_gram41_run8_eq (run_from_eq row34449Orientation.signs 8 26 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5 box34449_8_gram41_run16_eq (run_from_eq row34449Orientation.signs 8 18 0x208686a5659460949064827390438043967286726072549196817681928182618621879084902180947092708270321021979073 box34449_8_gram41_run24_eq (run_from_eq row34449Orientation.signs 8 10 0x208686a56594609490648273904380439672867260725491968176819281826186218790 box34449_8_gram41_run32_eq (run_from_eq row34449Orientation.signs 8 2 0x208686a565946094906482739043804396728672 box34449_8_gram41_run40_eq (box34449_8_gram41_run48_eq))))))

def box34449_8_gram41 : Tree 11 := .close 50 0x208686a56594609490648273904380439672867260725491968176819281826186218790849021809470927082703210219790738073706286a1768160817140713096a5a1958093706286a1a9817681608186a5a195a985657485915491a98190419431
private theorem box34449_8_gram41_checked : box34449_8_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram41_run (by decide +kernel)

private def box34449_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram40_right.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a690738073706286a176816081a26186a5a1956574809385915491a981905190419431))).map Grid.toRows)
private def box34449_8_gram42_run0 : Option (Grid 11) := box34449_8_gram42_run0Rows.map Grid.ofRows
private theorem box34449_8_gram42_run0_eq : (box34449_8_gram40_right.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a690738073706286a176816081a26186a5a1956574809385915491a981905190419431)) = box34449_8_gram42_run0 := by decide +kernel

private def box34449_8_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram42_run0.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a690738073706286a176816081a26186a5a195))).map Grid.toRows)
private def box34449_8_gram42_run8 : Option (Grid 11) := box34449_8_gram42_run8Rows.map Grid.ofRows
private theorem box34449_8_gram42_run8_eq : (box34449_8_gram42_run0.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a690738073706286a176816081a26186a5a195)) = box34449_8_gram42_run8 := by decide +kernel

private def box34449_8_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram42_run8.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a69073))).map Grid.toRows)
private def box34449_8_gram42_run16 : Option (Grid 11) := box34449_8_gram42_run16Rows.map Grid.ofRows
private theorem box34449_8_gram42_run16_eq : (box34449_8_gram42_run8.bind (run row34449Orientation.signs 8 0x807270626081826160218790218082a69073)) = box34449_8_gram42_run16 := by decide +kernel

private def box34449_8_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram42_run16.bind (run row34449Orientation.signs 1 0x8072))).map Grid.toRows)
private def box34449_8_gram42_run24 : Option (Grid 11) := box34449_8_gram42_run24Rows.map Grid.ofRows
private theorem box34449_8_gram42_run24_eq : (box34449_8_gram42_run16.bind (run row34449Orientation.signs 1 0x8072)) = box34449_8_gram42_run24 := by decide +kernel

private theorem box34449_8_gram42_run : box34449_8_gram40_right.bind (run row34449Orientation.signs 25 0x807270626081826160218790218082a690738073706286a176816081a26186a5a1956574809385915491a981905190419431) = box34449_8_gram42_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x807270626081826160218790218082a690738073706286a176816081a26186a5a1956574809385915491a981905190419431 box34449_8_gram42_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x807270626081826160218790218082a690738073706286a176816081a26186a5a195 box34449_8_gram42_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x807270626081826160218790218082a69073 box34449_8_gram42_run16_eq (box34449_8_gram42_run24_eq)))

def box34449_8_gram42 : Tree 11 := .close 25 0x807270626081826160218790218082a690738073706286a176816081a26186a5a1956574809385915491a981905190419431
private theorem box34449_8_gram42_checked : box34449_8_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram42_run (by decide +kernel)

def box34449_8_gram40 : Tree 11 := .split 12 0x216060818093827376819051504187937593549190419431 1 9 (108007976308574) box34449_8_gram41 box34449_8_gram42
private theorem box34449_8_gram40_checked : box34449_8_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram40_run box34449_8_gram40_left_eq box34449_8_gram40_right_eq box34449_8_gram41_checked box34449_8_gram42_checked

private def box34449_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram39_right.bind (run row34449Orientation.signs 8 0x706460727062768170417640713060746072706286a17681608186a5657470548093549176819041719587938593759394539031))).map Grid.toRows)
private def box34449_8_gram43_run0 : Option (Grid 11) := box34449_8_gram43_run0Rows.map Grid.ofRows
private theorem box34449_8_gram43_run0_eq : (box34449_8_gram39_right.bind (run row34449Orientation.signs 8 0x706460727062768170417640713060746072706286a17681608186a5657470548093549176819041719587938593759394539031)) = box34449_8_gram43_run0 := by decide +kernel

private def box34449_8_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram43_run0.bind (run row34449Orientation.signs 8 0x706460727062768170417640713060746072706286a17681608186a56574705480935491))).map Grid.toRows)
private def box34449_8_gram43_run8 : Option (Grid 11) := box34449_8_gram43_run8Rows.map Grid.ofRows
private theorem box34449_8_gram43_run8_eq : (box34449_8_gram43_run0.bind (run row34449Orientation.signs 8 0x706460727062768170417640713060746072706286a17681608186a56574705480935491)) = box34449_8_gram43_run8 := by decide +kernel

private def box34449_8_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram43_run8.bind (run row34449Orientation.signs 8 0x7064607270627681704176407130607460727062))).map Grid.toRows)
private def box34449_8_gram43_run16 : Option (Grid 11) := box34449_8_gram43_run16Rows.map Grid.ofRows
private theorem box34449_8_gram43_run16_eq : (box34449_8_gram43_run8.bind (run row34449Orientation.signs 8 0x7064607270627681704176407130607460727062)) = box34449_8_gram43_run16 := by decide +kernel

private def box34449_8_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram43_run16.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_8_gram43_run24 : Option (Grid 11) := box34449_8_gram43_run24Rows.map Grid.ofRows
private theorem box34449_8_gram43_run24_eq : (box34449_8_gram43_run16.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_8_gram43_run24 := by decide +kernel

private theorem box34449_8_gram43_run : box34449_8_gram39_right.bind (run row34449Orientation.signs 26 0x706460727062768170417640713060746072706286a17681608186a5657470548093549176819041719587938593759394539031) = box34449_8_gram43_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x706460727062768170417640713060746072706286a17681608186a5657470548093549176819041719587938593759394539031 box34449_8_gram43_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x706460727062768170417640713060746072706286a17681608186a56574705480935491 box34449_8_gram43_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7064607270627681704176407130607460727062 box34449_8_gram43_run16_eq (box34449_8_gram43_run24_eq)))

def box34449_8_gram43 : Tree 11 := .close 26 0x706460727062768170417640713060746072706286a17681608186a5657470548093549176819041719587938593759394539031
private theorem box34449_8_gram43_checked : box34449_8_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram43_run (by decide +kernel)

def box34449_8_gram39 : Tree 11 := .split 5 0x65a1a1955491a9819431 3 9 (-96858413891023) box34449_8_gram40 box34449_8_gram43
private theorem box34449_8_gram39_checked : box34449_8_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram39_run box34449_8_gram39_left_eq box34449_8_gram39_right_eq box34449_8_gram40_checked box34449_8_gram43_checked

private def box34449_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram38_right.bind (run row34449Orientation.signs 8 0x8072806286a1608182616021218082a6a195809386a1a981a26190515041a1955491a98190419431))).map Grid.toRows)
private def box34449_8_gram44_run0 : Option (Grid 11) := box34449_8_gram44_run0Rows.map Grid.ofRows
private theorem box34449_8_gram44_run0_eq : (box34449_8_gram38_right.bind (run row34449Orientation.signs 8 0x8072806286a1608182616021218082a6a195809386a1a981a26190515041a1955491a98190419431)) = box34449_8_gram44_run0 := by decide +kernel

private def box34449_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram44_run0.bind (run row34449Orientation.signs 8 0x8072806286a1608182616021218082a6a195809386a1a981))).map Grid.toRows)
private def box34449_8_gram44_run8 : Option (Grid 11) := box34449_8_gram44_run8Rows.map Grid.ofRows
private theorem box34449_8_gram44_run8_eq : (box34449_8_gram44_run0.bind (run row34449Orientation.signs 8 0x8072806286a1608182616021218082a6a195809386a1a981)) = box34449_8_gram44_run8 := by decide +kernel

private def box34449_8_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram44_run8.bind (run row34449Orientation.signs 4 0x8072806286a16081))).map Grid.toRows)
private def box34449_8_gram44_run16 : Option (Grid 11) := box34449_8_gram44_run16Rows.map Grid.ofRows
private theorem box34449_8_gram44_run16_eq : (box34449_8_gram44_run8.bind (run row34449Orientation.signs 4 0x8072806286a16081)) = box34449_8_gram44_run16 := by decide +kernel

private theorem box34449_8_gram44_run : box34449_8_gram38_right.bind (run row34449Orientation.signs 20 0x8072806286a1608182616021218082a6a195809386a1a981a26190515041a1955491a98190419431) = box34449_8_gram44_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x8072806286a1608182616021218082a6a195809386a1a981a26190515041a1955491a98190419431 box34449_8_gram44_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x8072806286a1608182616021218082a6a195809386a1a981 box34449_8_gram44_run8_eq (box34449_8_gram44_run16_eq))

def box34449_8_gram44 : Tree 11 := .close 20 0x8072806286a1608182616021218082a6a195809386a1a981a26190515041a1955491a98190419431
private theorem box34449_8_gram44_checked : box34449_8_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram44_run (by decide +kernel)

def box34449_8_gram38 : Tree 11 := .split 3 0x857382738793 1 9 (118912219458240) box34449_8_gram39 box34449_8_gram44
private theorem box34449_8_gram38_checked : box34449_8_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram38_run box34449_8_gram38_left_eq box34449_8_gram38_right_eq box34449_8_gram39_checked box34449_8_gram44_checked

def box34449_8_gram36 : Tree 11 := .split 4 0xa398a195a9819341 3 9 (-113636459636829) box34449_8_gram37 box34449_8_gram38
private theorem box34449_8_gram36_checked : box34449_8_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram36_run box34449_8_gram36_left_eq box34449_8_gram36_right_eq box34449_8_gram37_checked box34449_8_gram38_checked

private def box34449_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram35_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_8_gram45_run0 : Option (Grid 11) := box34449_8_gram45_run0Rows.map Grid.ofRows
private theorem box34449_8_gram45_run0_eq : (box34449_8_gram35_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_8_gram45_run0 := by decide +kernel

private theorem box34449_8_gram45_run : box34449_8_gram35_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_8_gram45_run0 :=
  box34449_8_gram45_run0_eq

def box34449_8_gram45 : Tree 11 := .close 1 0x9031
private theorem box34449_8_gram45_checked : box34449_8_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram45_run (by decide +kernel)

def box34449_8_gram35 : Tree 11 := .split 0 0x0 1 9 (140720705757572) box34449_8_gram36 box34449_8_gram45
private theorem box34449_8_gram35_checked : box34449_8_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram35_run box34449_8_gram35_left_eq box34449_8_gram35_right_eq box34449_8_gram36_checked box34449_8_gram45_checked

private def box34449_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram34_right.bind (run row34449Orientation.signs 4 0x5073529775939073))).map Grid.toRows)
private def box34449_8_gram46_run0 : Option (Grid 11) := box34449_8_gram46_run0Rows.map Grid.ofRows
private theorem box34449_8_gram46_run0_eq : (box34449_8_gram34_right.bind (run row34449Orientation.signs 4 0x5073529775939073)) = box34449_8_gram46_run0 := by decide +kernel

private theorem box34449_8_gram46_run : box34449_8_gram34_right.bind (run row34449Orientation.signs 4 0x5073529775939073) = box34449_8_gram46_run0 :=
  box34449_8_gram46_run0_eq

private def box34449_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram46_run0 0 0 1 9 (147595126341609) false).map Grid.toRows)
private def box34449_8_gram46_left : Option (Grid 11) := box34449_8_gram46_leftRows.map Grid.ofRows
private theorem box34449_8_gram46_left_eq : splitChild? row34449Orientation.signs box34449_8_gram46_run0 0 0 1 9 (147595126341609) false = box34449_8_gram46_left := by decide +kernel

private def box34449_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram46_run0 0 0 1 9 (147595126341609) true).map Grid.toRows)
private def box34449_8_gram46_right : Option (Grid 11) := box34449_8_gram46_rightRows.map Grid.ofRows
private theorem box34449_8_gram46_right_eq : splitChild? row34449Orientation.signs box34449_8_gram46_run0 0 0 1 9 (147595126341609) true = box34449_8_gram46_right := by decide +kernel

private def box34449_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram46_left.bind (run row34449Orientation.signs 3 0xa195a9819051))).map Grid.toRows)
private def box34449_8_gram47_run0 : Option (Grid 11) := box34449_8_gram47_run0Rows.map Grid.ofRows
private theorem box34449_8_gram47_run0_eq : (box34449_8_gram46_left.bind (run row34449Orientation.signs 3 0xa195a9819051)) = box34449_8_gram47_run0 := by decide +kernel

private theorem box34449_8_gram47_run : box34449_8_gram46_left.bind (run row34449Orientation.signs 3 0xa195a9819051) = box34449_8_gram47_run0 :=
  box34449_8_gram47_run0_eq

private def box34449_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram47_run0 0 0 3 9 (-38100657469362) false).map Grid.toRows)
private def box34449_8_gram47_left : Option (Grid 11) := box34449_8_gram47_leftRows.map Grid.ofRows
private theorem box34449_8_gram47_left_eq : splitChild? row34449Orientation.signs box34449_8_gram47_run0 0 0 3 9 (-38100657469362) false = box34449_8_gram47_left := by decide +kernel

private def box34449_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram47_run0 0 0 3 9 (-38100657469362) true).map Grid.toRows)
private def box34449_8_gram47_right : Option (Grid 11) := box34449_8_gram47_rightRows.map Grid.ofRows
private theorem box34449_8_gram47_right_eq : splitChild? row34449Orientation.signs box34449_8_gram47_run0 0 0 3 9 (-38100657469362) true = box34449_8_gram47_right := by decide +kernel

private def box34449_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram47_left.bind (run row34449Orientation.signs 4 0xa985859385738793))).map Grid.toRows)
private def box34449_8_gram48_run0 : Option (Grid 11) := box34449_8_gram48_run0Rows.map Grid.ofRows
private theorem box34449_8_gram48_run0_eq : (box34449_8_gram47_left.bind (run row34449Orientation.signs 4 0xa985859385738793)) = box34449_8_gram48_run0 := by decide +kernel

private theorem box34449_8_gram48_run : box34449_8_gram47_left.bind (run row34449Orientation.signs 4 0xa985859385738793) = box34449_8_gram48_run0 :=
  box34449_8_gram48_run0_eq

private def box34449_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram48_run0 0 0 1 9 (122349429750258) false).map Grid.toRows)
private def box34449_8_gram48_left : Option (Grid 11) := box34449_8_gram48_leftRows.map Grid.ofRows
private theorem box34449_8_gram48_left_eq : splitChild? row34449Orientation.signs box34449_8_gram48_run0 0 0 1 9 (122349429750258) false = box34449_8_gram48_left := by decide +kernel

private def box34449_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram48_run0 0 0 1 9 (122349429750258) true).map Grid.toRows)
private def box34449_8_gram48_right : Option (Grid 11) := box34449_8_gram48_rightRows.map Grid.ofRows
private theorem box34449_8_gram48_right_eq : splitChild? row34449Orientation.signs box34449_8_gram48_run0 0 0 1 9 (122349429750258) true = box34449_8_gram48_right := by decide +kernel

private def box34449_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram48_left.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a195927390737032a98190313270709390419431))).map Grid.toRows)
private def box34449_8_gram49_run0 : Option (Grid 11) := box34449_8_gram49_run0Rows.map Grid.ofRows
private theorem box34449_8_gram49_run0_eq : (box34449_8_gram48_left.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a195927390737032a98190313270709390419431)) = box34449_8_gram49_run0 := by decide +kernel

private def box34449_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram49_run0.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a1959273))).map Grid.toRows)
private def box34449_8_gram49_run8 : Option (Grid 11) := box34449_8_gram49_run8Rows.map Grid.ofRows
private theorem box34449_8_gram49_run8_eq : (box34449_8_gram49_run0.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a1959273)) = box34449_8_gram49_run8 := by decide +kernel

private def box34449_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram49_run8.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290))).map Grid.toRows)
private def box34449_8_gram49_run16 : Option (Grid 11) := box34449_8_gram49_run16Rows.map Grid.ofRows
private theorem box34449_8_gram49_run16_eq : (box34449_8_gram49_run8.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290)) = box34449_8_gram49_run16 := by decide +kernel

private def box34449_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram49_run16.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273))).map Grid.toRows)
private def box34449_8_gram49_run24 : Option (Grid 11) := box34449_8_gram49_run24Rows.map Grid.ofRows
private theorem box34449_8_gram49_run24_eq : (box34449_8_gram49_run16.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273)) = box34449_8_gram49_run24 := by decide +kernel

private def box34449_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram49_run24.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291))).map Grid.toRows)
private def box34449_8_gram49_run32 : Option (Grid 11) := box34449_8_gram49_run32Rows.map Grid.ofRows
private theorem box34449_8_gram49_run32_eq : (box34449_8_gram49_run24.bind (run row34449Orientation.signs 8 0x82918261862121303210218682a586a1a2918291)) = box34449_8_gram49_run32 := by decide +kernel

private def box34449_8_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram49_run32.bind (run row34449Orientation.signs 2 0x82918261))).map Grid.toRows)
private def box34449_8_gram49_run40 : Option (Grid 11) := box34449_8_gram49_run40Rows.map Grid.ofRows
private theorem box34449_8_gram49_run40_eq : (box34449_8_gram49_run32.bind (run row34449Orientation.signs 2 0x82918261)) = box34449_8_gram49_run40 := by decide +kernel

private theorem box34449_8_gram49_run : box34449_8_gram48_left.bind (run row34449Orientation.signs 42 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a195927390737032a98190313270709390419431) = box34449_8_gram49_run40 :=
  run_from_eq row34449Orientation.signs 8 34 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a195927390737032a98190313270709390419431 box34449_8_gram49_run0_eq (run_from_eq row34449Orientation.signs 8 26 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a1959273 box34449_8_gram49_run8_eq (run_from_eq row34449Orientation.signs 8 18 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290 box34449_8_gram49_run16_eq (run_from_eq row34449Orientation.signs 8 10 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273 box34449_8_gram49_run24_eq (run_from_eq row34449Orientation.signs 8 2 0x82918261862121303210218682a586a1a2918291 box34449_8_gram49_run32_eq (box34449_8_gram49_run40_eq)))))

def box34449_8_gram49 : Tree 11 := .close 42 0x82918261862121303210218682a586a1a2918291a981a261a19582735273a92121309273a26132902130a1959273907370323290927390737032a98132905297a195927390737032a98190313270709390419431
private theorem box34449_8_gram49_checked : box34449_8_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram49_run (by decide +kernel)

private def box34449_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram48_right.bind (run row34449Orientation.signs 8 0x706460727062768160817054809386a1a1955491a98194319031))).map Grid.toRows)
private def box34449_8_gram50_run0 : Option (Grid 11) := box34449_8_gram50_run0Rows.map Grid.ofRows
private theorem box34449_8_gram50_run0_eq : (box34449_8_gram48_right.bind (run row34449Orientation.signs 8 0x706460727062768160817054809386a1a1955491a98194319031)) = box34449_8_gram50_run0 := by decide +kernel

private def box34449_8_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram50_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081))).map Grid.toRows)
private def box34449_8_gram50_run8 : Option (Grid 11) := box34449_8_gram50_run8Rows.map Grid.ofRows
private theorem box34449_8_gram50_run8_eq : (box34449_8_gram50_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081)) = box34449_8_gram50_run8 := by decide +kernel

private theorem box34449_8_gram50_run : box34449_8_gram48_right.bind (run row34449Orientation.signs 13 0x706460727062768160817054809386a1a1955491a98194319031) = box34449_8_gram50_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x706460727062768160817054809386a1a1955491a98194319031 box34449_8_gram50_run0_eq (box34449_8_gram50_run8_eq)

def box34449_8_gram50 : Tree 11 := .close 13 0x706460727062768160817054809386a1a1955491a98194319031
private theorem box34449_8_gram50_checked : box34449_8_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram50_run (by decide +kernel)

def box34449_8_gram48 : Tree 11 := .split 4 0xa985859385738793 1 9 (122349429750258) box34449_8_gram49 box34449_8_gram50
private theorem box34449_8_gram48_checked : box34449_8_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram48_run box34449_8_gram48_left_eq box34449_8_gram48_right_eq box34449_8_gram49_checked box34449_8_gram50_checked

private def box34449_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram47_right.bind (run row34449Orientation.signs 8 0xa261a25121303210a1955293a9329132a26121303210219392733290927390739031))).map Grid.toRows)
private def box34449_8_gram51_run0 : Option (Grid 11) := box34449_8_gram51_run0Rows.map Grid.ofRows
private theorem box34449_8_gram51_run0_eq : (box34449_8_gram47_right.bind (run row34449Orientation.signs 8 0xa261a25121303210a1955293a9329132a26121303210219392733290927390739031)) = box34449_8_gram51_run0 := by decide +kernel

private def box34449_8_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram51_run0.bind (run row34449Orientation.signs 8 0xa261a25121303210a1955293a9329132a261))).map Grid.toRows)
private def box34449_8_gram51_run8 : Option (Grid 11) := box34449_8_gram51_run8Rows.map Grid.ofRows
private theorem box34449_8_gram51_run8_eq : (box34449_8_gram51_run0.bind (run row34449Orientation.signs 8 0xa261a25121303210a1955293a9329132a261)) = box34449_8_gram51_run8 := by decide +kernel

private def box34449_8_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram51_run8.bind (run row34449Orientation.signs 1 0xa261))).map Grid.toRows)
private def box34449_8_gram51_run16 : Option (Grid 11) := box34449_8_gram51_run16Rows.map Grid.ofRows
private theorem box34449_8_gram51_run16_eq : (box34449_8_gram51_run8.bind (run row34449Orientation.signs 1 0xa261)) = box34449_8_gram51_run16 := by decide +kernel

private theorem box34449_8_gram51_run : box34449_8_gram47_right.bind (run row34449Orientation.signs 17 0xa261a25121303210a1955293a9329132a26121303210219392733290927390739031) = box34449_8_gram51_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0xa261a25121303210a1955293a9329132a26121303210219392733290927390739031 box34449_8_gram51_run0_eq (run_from_eq row34449Orientation.signs 8 1 0xa261a25121303210a1955293a9329132a261 box34449_8_gram51_run8_eq (box34449_8_gram51_run16_eq))

def box34449_8_gram51 : Tree 11 := .close 17 0xa261a25121303210a1955293a9329132a26121303210219392733290927390739031
private theorem box34449_8_gram51_checked : box34449_8_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram51_run (by decide +kernel)

def box34449_8_gram47 : Tree 11 := .split 3 0xa195a9819051 3 9 (-38100657469362) box34449_8_gram48 box34449_8_gram51
private theorem box34449_8_gram47_checked : box34449_8_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box34449_8_gram47_run box34449_8_gram47_left_eq box34449_8_gram47_right_eq box34449_8_gram48_checked box34449_8_gram51_checked

private def box34449_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram46_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451))).map Grid.toRows)
private def box34449_8_gram52_run0 : Option (Grid 11) := box34449_8_gram52_run0Rows.map Grid.ofRows
private theorem box34449_8_gram52_run0_eq : (box34449_8_gram46_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451)) = box34449_8_gram52_run0 := by decide +kernel

private def box34449_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram52_run0.bind (run row34449Orientation.signs 1 0xa195))).map Grid.toRows)
private def box34449_8_gram52_run8 : Option (Grid 11) := box34449_8_gram52_run8Rows.map Grid.ofRows
private theorem box34449_8_gram52_run8_eq : (box34449_8_gram52_run0.bind (run row34449Orientation.signs 1 0xa195)) = box34449_8_gram52_run8 := by decide +kernel

private theorem box34449_8_gram52_run : box34449_8_gram46_right.bind (run row34449Orientation.signs 9 0xa195a951a195a981a951a1955491a9819451) = box34449_8_gram52_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0xa195a951a195a981a951a1955491a9819451 box34449_8_gram52_run0_eq (box34449_8_gram52_run8_eq)

private def box34449_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram52_run8 0 0 3 9 (-38100657469362) false).map Grid.toRows)
private def box34449_8_gram52_left : Option (Grid 11) := box34449_8_gram52_leftRows.map Grid.ofRows
private theorem box34449_8_gram52_left_eq : splitChild? row34449Orientation.signs box34449_8_gram52_run8 0 0 3 9 (-38100657469362) false = box34449_8_gram52_left := by decide +kernel

private def box34449_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_8_gram52_run8 0 0 3 9 (-38100657469362) true).map Grid.toRows)
private def box34449_8_gram52_right : Option (Grid 11) := box34449_8_gram52_rightRows.map Grid.ofRows
private theorem box34449_8_gram52_right_eq : splitChild? row34449Orientation.signs box34449_8_gram52_run8 0 0 3 9 (-38100657469362) true = box34449_8_gram52_right := by decide +kernel

private def box34449_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram52_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a19041))).map Grid.toRows)
private def box34449_8_gram53_run0 : Option (Grid 11) := box34449_8_gram53_run0Rows.map Grid.ofRows
private theorem box34449_8_gram53_run0_eq : (box34449_8_gram52_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a19041)) = box34449_8_gram53_run0 := by decide +kernel

private def box34449_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram53_run0.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_8_gram53_run8 : Option (Grid 11) := box34449_8_gram53_run8Rows.map Grid.ofRows
private theorem box34449_8_gram53_run8_eq : (box34449_8_gram53_run0.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_8_gram53_run8 := by decide +kernel

private theorem box34449_8_gram53_run : box34449_8_gram52_left.bind (run row34449Orientation.signs 11 0x70646072706276816081705487938093904386a19041) = box34449_8_gram53_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70646072706276816081705487938093904386a19041 box34449_8_gram53_run0_eq (box34449_8_gram53_run8_eq)

def box34449_8_gram53 : Tree 11 := .close 11 0x70646072706276816081705487938093904386a19041
private theorem box34449_8_gram53_checked : box34449_8_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box34449_8_gram53_run (by decide +kernel)

private def box34449_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram52_right.bind (run row34449Orientation.signs 8 0x8064607276818460764071408430841070646072703280613270706460727681715470548793759386a1))).map Grid.toRows)
private def box34449_8_gram54_run0 : Option (Grid 11) := box34449_8_gram54_run0Rows.map Grid.ofRows
private theorem box34449_8_gram54_run0_eq : (box34449_8_gram52_right.bind (run row34449Orientation.signs 8 0x8064607276818460764071408430841070646072703280613270706460727681715470548793759386a1)) = box34449_8_gram54_run0 := by decide +kernel

private def box34449_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram54_run0.bind (run row34449Orientation.signs 8 0x8064607276818460764071408430841070646072703280613270))).map Grid.toRows)
private def box34449_8_gram54_run8 : Option (Grid 11) := box34449_8_gram54_run8Rows.map Grid.ofRows
private theorem box34449_8_gram54_run8_eq : (box34449_8_gram54_run0.bind (run row34449Orientation.signs 8 0x8064607276818460764071408430841070646072703280613270)) = box34449_8_gram54_run8 := by decide +kernel

private def box34449_8_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_8_gram54_run8.bind (run row34449Orientation.signs 5 0x80646072768184607640))).map Grid.toRows)
private def box34449_8_gram54_run16 : Option (Grid 11) := box34449_8_gram54_run16Rows.map Grid.ofRows
private theorem box34449_8_gram54_run16_eq : (box34449_8_gram54_run8.bind (run row34449Orientation.signs 5 0x80646072768184607640)) = box34449_8_gram54_run16 := by decide +kernel

private theorem box34449_8_gram54_run : box34449_8_gram52_right.bind (run row34449Orientation.signs 21 0x8064607276818460764071408430841070646072703280613270706460727681715470548793759386a1) = box34449_8_gram54_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x8064607276818460764071408430841070646072703280613270706460727681715470548793759386a1 box34449_8_gram54_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x8064607276818460764071408430841070646072703280613270 box34449_8_gram54_run8_eq (box34449_8_gram54_run16_eq))

def box34449_8_gram54 : Tree 11 := .close 21 0x8064607276818460764071408430841070646072703280613270706460727681715470548793759386a1
private theorem box34449_8_gram54_checked : box34449_8_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box34449_8_gram54_run (by decide +kernel)

def box34449_8_gram52 : Tree 11 := .split 9 0xa195a951a195a981a951a1955491a9819451 3 9 (-38100657469362) box34449_8_gram53 box34449_8_gram54
private theorem box34449_8_gram52_checked : box34449_8_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram52_run box34449_8_gram52_left_eq box34449_8_gram52_right_eq box34449_8_gram53_checked box34449_8_gram54_checked

def box34449_8_gram46 : Tree 11 := .split 4 0x5073529775939073 1 9 (147595126341609) box34449_8_gram47 box34449_8_gram52
private theorem box34449_8_gram46_checked : box34449_8_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram46_run box34449_8_gram46_left_eq box34449_8_gram46_right_eq box34449_8_gram47_checked box34449_8_gram52_checked

def box34449_8_gram34 : Tree 11 := .split 0 0x0 3 9 (-80080368145217) box34449_8_gram35 box34449_8_gram46
private theorem box34449_8_gram34_checked : box34449_8_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_8_gram34_run box34449_8_gram34_left_eq box34449_8_gram34_right_eq box34449_8_gram35_checked box34449_8_gram46_checked

def box34449_8_gram0 : Tree 11 := .split 7 0x3210213032107032213032102130 1 9 (97103733158908) box34449_8_gram1 box34449_8_gram34
private theorem box34449_8_gram0_checked : box34449_8_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_8_start = true :=
  Tree.checkToFrom_split_eq box34449_8_gram0_run box34449_8_gram0_left_eq box34449_8_gram0_right_eq box34449_8_gram1_checked box34449_8_gram34_checked

def box34449_8 : CoherenceTree 11 := .box box34449_8_gram0

theorem box34449_8_checked : box34449_8.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box34449_8_gram0)
    box34449_8_start_eq box34449_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
