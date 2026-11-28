module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box20986_6_start : Option (Grid 12) := box20986_6_startRows.map Grid.ofRows
private theorem box20986_6_start_eq : (some (angleStart row20986Pattern row20986Cuts (208590549928640, 208959985835573))) = box20986_6_start := by decide +kernel

private def box20986_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_start.bind (run row20986Orientation.signs 18 0x82302130b083804384535481845354815471b4758475b375b17542537153215363406310))).map Grid.toRows)
private def box20986_6_gram0_run0 : Option (Grid 12) := box20986_6_gram0_run0Rows.map Grid.ofRows
private theorem box20986_6_gram0_run0_eq : (box20986_6_start.bind (run row20986Orientation.signs 18 0x82302130b083804384535481845354815471b4758475b375b17542537153215363406310)) = box20986_6_gram0_run0 := by decide +kernel

private theorem box20986_6_gram0_run : box20986_6_start.bind (run row20986Orientation.signs 18 0x82302130b083804384535481845354815471b4758475b375b17542537153215363406310) = box20986_6_gram0_run0 :=
  box20986_6_gram0_run0_eq

private def box20986_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram0_run0 0 0 0 11 (95798729847181) false).map Grid.toRows)
private def box20986_6_gram0_left : Option (Grid 12) := box20986_6_gram0_leftRows.map Grid.ofRows
private theorem box20986_6_gram0_left_eq : splitChild? row20986Orientation.signs box20986_6_gram0_run0 0 0 0 11 (95798729847181) false = box20986_6_gram0_left := by decide +kernel

private def box20986_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram0_run0 0 0 0 11 (95798729847181) true).map Grid.toRows)
private def box20986_6_gram0_right : Option (Grid 12) := box20986_6_gram0_rightRows.map Grid.ofRows
private theorem box20986_6_gram0_right_eq : splitChild? row20986Orientation.signs box20986_6_gram0_run0 0 0 0 11 (95798729847181) true = box20986_6_gram0_right := by decide +kernel

private def box20986_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram0_left.bind (run row20986Orientation.signs 19 0x73647642703250213210b573215321303210215321303210215321303210a0b8215321303210))).map Grid.toRows)
private def box20986_6_gram1_run0 : Option (Grid 12) := box20986_6_gram1_run0Rows.map Grid.ofRows
private theorem box20986_6_gram1_run0_eq : (box20986_6_gram0_left.bind (run row20986Orientation.signs 19 0x73647642703250213210b573215321303210215321303210215321303210a0b8215321303210)) = box20986_6_gram1_run0 := by decide +kernel

private theorem box20986_6_gram1_run : box20986_6_gram0_left.bind (run row20986Orientation.signs 19 0x73647642703250213210b573215321303210215321303210215321303210a0b8215321303210) = box20986_6_gram1_run0 :=
  box20986_6_gram1_run0_eq

private def box20986_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram1_run0 0 0 0 11 (39218101852985) false).map Grid.toRows)
private def box20986_6_gram1_left : Option (Grid 12) := box20986_6_gram1_leftRows.map Grid.ofRows
private theorem box20986_6_gram1_left_eq : splitChild? row20986Orientation.signs box20986_6_gram1_run0 0 0 0 11 (39218101852985) false = box20986_6_gram1_left := by decide +kernel

private def box20986_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram1_run0 0 0 0 11 (39218101852985) true).map Grid.toRows)
private def box20986_6_gram1_right : Option (Grid 12) := box20986_6_gram1_rightRows.map Grid.ofRows
private theorem box20986_6_gram1_right_eq : splitChild? row20986Orientation.signs box20986_6_gram1_run0 0 0 0 11 (39218101852985) true = box20986_6_gram1_right := by decide +kernel

private def box20986_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430))).map Grid.toRows)
private def box20986_6_gram2_run0 : Option (Grid 12) := box20986_6_gram2_run0Rows.map Grid.ofRows
private theorem box20986_6_gram2_run0_eq : (box20986_6_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430)) = box20986_6_gram2_run0 := by decide +kernel

private theorem box20986_6_gram2_run : box20986_6_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430) = box20986_6_gram2_run0 :=
  box20986_6_gram2_run0_eq

def box20986_6_gram2 : Tree 12 := .close 4 0xb593b540b340b430
private theorem box20986_6_gram2_checked : box20986_6_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram2_run (by decide +kernel)

private def box20986_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram1_right.bind (run row20986Orientation.signs 2 0xb674b430))).map Grid.toRows)
private def box20986_6_gram3_run0 : Option (Grid 12) := box20986_6_gram3_run0Rows.map Grid.ofRows
private theorem box20986_6_gram3_run0_eq : (box20986_6_gram1_right.bind (run row20986Orientation.signs 2 0xb674b430)) = box20986_6_gram3_run0 := by decide +kernel

private theorem box20986_6_gram3_run : box20986_6_gram1_right.bind (run row20986Orientation.signs 2 0xb674b430) = box20986_6_gram3_run0 :=
  box20986_6_gram3_run0_eq

private def box20986_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram3_run0 0 0 0 7 (80440053941638) false).map Grid.toRows)
private def box20986_6_gram3_left : Option (Grid 12) := box20986_6_gram3_leftRows.map Grid.ofRows
private theorem box20986_6_gram3_left_eq : splitChild? row20986Orientation.signs box20986_6_gram3_run0 0 0 0 7 (80440053941638) false = box20986_6_gram3_left := by decide +kernel

private def box20986_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram3_run0 0 0 0 7 (80440053941638) true).map Grid.toRows)
private def box20986_6_gram3_right : Option (Grid 12) := box20986_6_gram3_rightRows.map Grid.ofRows
private theorem box20986_6_gram3_right_eq : splitChild? row20986Orientation.signs box20986_6_gram3_run0 0 0 0 7 (80440053941638) true = box20986_6_gram3_right := by decide +kernel

private def box20986_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_6_gram4_run0 : Option (Grid 12) := box20986_6_gram4_run0Rows.map Grid.ofRows
private theorem box20986_6_gram4_run0_eq : (box20986_6_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_6_gram4_run0 := by decide +kernel

private theorem box20986_6_gram4_run : box20986_6_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_6_gram4_run0 :=
  box20986_6_gram4_run0_eq

def box20986_6_gram4 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_6_gram4_checked : box20986_6_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram4_run (by decide +kernel)

private def box20986_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram3_right.bind (run row20986Orientation.signs 20 0xb670762060baa0b6b67060bab6a0a0b3b640a3b8b485b385b593a083b573a3b87364b670b3707640))).map Grid.toRows)
private def box20986_6_gram5_run0 : Option (Grid 12) := box20986_6_gram5_run0Rows.map Grid.ofRows
private theorem box20986_6_gram5_run0_eq : (box20986_6_gram3_right.bind (run row20986Orientation.signs 20 0xb670762060baa0b6b67060bab6a0a0b3b640a3b8b485b385b593a083b573a3b87364b670b3707640)) = box20986_6_gram5_run0 := by decide +kernel

private theorem box20986_6_gram5_run : box20986_6_gram3_right.bind (run row20986Orientation.signs 20 0xb670762060baa0b6b67060bab6a0a0b3b640a3b8b485b385b593a083b573a3b87364b670b3707640) = box20986_6_gram5_run0 :=
  box20986_6_gram5_run0_eq

def box20986_6_gram5 : Tree 12 := .close 20 0xb670762060baa0b6b67060bab6a0a0b3b640a3b8b485b385b593a083b573a3b87364b670b3707640
private theorem box20986_6_gram5_checked : box20986_6_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box20986_6_gram5_run (by decide +kernel)

def box20986_6_gram3 : Tree 12 := .split 2 0xb674b430 0 7 (80440053941638) box20986_6_gram4 box20986_6_gram5
private theorem box20986_6_gram3_checked : box20986_6_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram3_run box20986_6_gram3_left_eq box20986_6_gram3_right_eq box20986_6_gram4_checked box20986_6_gram5_checked

def box20986_6_gram1 : Tree 12 := .split 19 0x73647642703250213210b573215321303210215321303210215321303210a0b8215321303210 0 11 (39218101852985) box20986_6_gram2 box20986_6_gram3
private theorem box20986_6_gram1_checked : box20986_6_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_6_gram1_run box20986_6_gram1_left_eq box20986_6_gram1_right_eq box20986_6_gram2_checked box20986_6_gram3_checked

private def box20986_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram0_right.bind (run row20986Orientation.signs 17 0x21303210215370325021213032107364215321303210215376422130321021533210))).map Grid.toRows)
private def box20986_6_gram6_run0 : Option (Grid 12) := box20986_6_gram6_run0Rows.map Grid.ofRows
private theorem box20986_6_gram6_run0_eq : (box20986_6_gram0_right.bind (run row20986Orientation.signs 17 0x21303210215370325021213032107364215321303210215376422130321021533210)) = box20986_6_gram6_run0 := by decide +kernel

private theorem box20986_6_gram6_run : box20986_6_gram0_right.bind (run row20986Orientation.signs 17 0x21303210215370325021213032107364215321303210215376422130321021533210) = box20986_6_gram6_run0 :=
  box20986_6_gram6_run0_eq

private def box20986_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_run0 0 0 0 11 (152379357841377) false).map Grid.toRows)
private def box20986_6_gram6_left : Option (Grid 12) := box20986_6_gram6_leftRows.map Grid.ofRows
private theorem box20986_6_gram6_left_eq : splitChild? row20986Orientation.signs box20986_6_gram6_run0 0 0 0 11 (152379357841377) false = box20986_6_gram6_left := by decide +kernel

private def box20986_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_run0 0 0 0 11 (152379357841377) true).map Grid.toRows)
private def box20986_6_gram6_right : Option (Grid 12) := box20986_6_gram6_rightRows.map Grid.ofRows
private theorem box20986_6_gram6_right_eq : splitChild? row20986Orientation.signs box20986_6_gram6_run0 0 0 0 11 (152379357841377) true = box20986_6_gram6_right := by decide +kernel

private theorem box20986_6_gram7_run : box20986_6_gram6_left.bind (run row20986Orientation.signs 0 0x0) = box20986_6_gram6_left :=
  run_from_zero row20986Orientation.signs 0 box20986_6_gram6_left

private def box20986_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_left 0 0 0 7 (80440053941638) false).map Grid.toRows)
private def box20986_6_gram7_left : Option (Grid 12) := box20986_6_gram7_leftRows.map Grid.ofRows
private theorem box20986_6_gram7_left_eq : splitChild? row20986Orientation.signs box20986_6_gram6_left 0 0 0 7 (80440053941638) false = box20986_6_gram7_left := by decide +kernel

private def box20986_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_left 0 0 0 7 (80440053941638) true).map Grid.toRows)
private def box20986_6_gram7_right : Option (Grid 12) := box20986_6_gram7_rightRows.map Grid.ofRows
private theorem box20986_6_gram7_right_eq : splitChild? row20986Orientation.signs box20986_6_gram6_left 0 0 0 7 (80440053941638) true = box20986_6_gram7_right := by decide +kernel

private def box20986_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_6_gram8_run0 : Option (Grid 12) := box20986_6_gram8_run0Rows.map Grid.ofRows
private theorem box20986_6_gram8_run0_eq : (box20986_6_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_6_gram8_run0 := by decide +kernel

private theorem box20986_6_gram8_run : box20986_6_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_6_gram8_run0 :=
  box20986_6_gram8_run0_eq

def box20986_6_gram8 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_6_gram8_checked : box20986_6_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram8_run (by decide +kernel)

private theorem box20986_6_gram9_run : box20986_6_gram7_right.bind (run row20986Orientation.signs 0 0x0) = box20986_6_gram7_right :=
  run_from_zero row20986Orientation.signs 0 box20986_6_gram7_right

private def box20986_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram7_right 0 0 0 11 (124089043844279) false).map Grid.toRows)
private def box20986_6_gram9_left : Option (Grid 12) := box20986_6_gram9_leftRows.map Grid.ofRows
private theorem box20986_6_gram9_left_eq : splitChild? row20986Orientation.signs box20986_6_gram7_right 0 0 0 11 (124089043844279) false = box20986_6_gram9_left := by decide +kernel

private def box20986_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram7_right 0 0 0 11 (124089043844279) true).map Grid.toRows)
private def box20986_6_gram9_right : Option (Grid 12) := box20986_6_gram9_rightRows.map Grid.ofRows
private theorem box20986_6_gram9_right_eq : splitChild? row20986Orientation.signs box20986_6_gram7_right 0 0 0 11 (124089043844279) true = box20986_6_gram9_right := by decide +kernel

private def box20986_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270))).map Grid.toRows)
private def box20986_6_gram10_run0 : Option (Grid 12) := box20986_6_gram10_run0Rows.map Grid.ofRows
private theorem box20986_6_gram10_run0_eq : (box20986_6_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270)) = box20986_6_gram10_run0 := by decide +kernel

private theorem box20986_6_gram10_run : box20986_6_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270) = box20986_6_gram10_run0 :=
  box20986_6_gram10_run0_eq

private def box20986_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram10_run0 0 0 0 7 (104818199841423) false).map Grid.toRows)
private def box20986_6_gram10_left : Option (Grid 12) := box20986_6_gram10_leftRows.map Grid.ofRows
private theorem box20986_6_gram10_left_eq : splitChild? row20986Orientation.signs box20986_6_gram10_run0 0 0 0 7 (104818199841423) false = box20986_6_gram10_left := by decide +kernel

private def box20986_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram10_run0 0 0 0 7 (104818199841423) true).map Grid.toRows)
private def box20986_6_gram10_right : Option (Grid 12) := box20986_6_gram10_rightRows.map Grid.ofRows
private theorem box20986_6_gram10_right_eq : splitChild? row20986Orientation.signs box20986_6_gram10_run0 0 0 0 7 (104818199841423) true = box20986_6_gram10_right := by decide +kernel

private def box20986_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram10_left.bind (run row20986Orientation.signs 13 0x613063baa3b8b385b593b5735371b670b3707640734071407130))).map Grid.toRows)
private def box20986_6_gram11_run0 : Option (Grid 12) := box20986_6_gram11_run0Rows.map Grid.ofRows
private theorem box20986_6_gram11_run0_eq : (box20986_6_gram10_left.bind (run row20986Orientation.signs 13 0x613063baa3b8b385b593b5735371b670b3707640734071407130)) = box20986_6_gram11_run0 := by decide +kernel

private theorem box20986_6_gram11_run : box20986_6_gram10_left.bind (run row20986Orientation.signs 13 0x613063baa3b8b385b593b5735371b670b3707640734071407130) = box20986_6_gram11_run0 :=
  box20986_6_gram11_run0_eq

def box20986_6_gram11 : Tree 12 := .close 13 0x613063baa3b8b385b593b5735371b670b3707640734071407130
private theorem box20986_6_gram11_checked : box20986_6_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram11_run (by decide +kernel)

private def box20986_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram10_right.bind (run row20986Orientation.signs 14 0xa0b6b6a0b670a0b3a083703232b0a3b8b385b593b5736072b3707640))).map Grid.toRows)
private def box20986_6_gram12_run0 : Option (Grid 12) := box20986_6_gram12_run0Rows.map Grid.ofRows
private theorem box20986_6_gram12_run0_eq : (box20986_6_gram10_right.bind (run row20986Orientation.signs 14 0xa0b6b6a0b670a0b3a083703232b0a3b8b385b593b5736072b3707640)) = box20986_6_gram12_run0 := by decide +kernel

private theorem box20986_6_gram12_run : box20986_6_gram10_right.bind (run row20986Orientation.signs 14 0xa0b6b6a0b670a0b3a083703232b0a3b8b385b593b5736072b3707640) = box20986_6_gram12_run0 :=
  box20986_6_gram12_run0_eq

def box20986_6_gram12 : Tree 12 := .close 14 0xa0b6b6a0b670a0b3a083703232b0a3b8b385b593b5736072b3707640
private theorem box20986_6_gram12_checked : box20986_6_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box20986_6_gram12_run (by decide +kernel)

def box20986_6_gram10 : Tree 12 := .split 3 0xa0b8b672b270 0 7 (104818199841423) box20986_6_gram11 box20986_6_gram12
private theorem box20986_6_gram10_checked : box20986_6_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box20986_6_gram10_run box20986_6_gram10_left_eq box20986_6_gram10_right_eq box20986_6_gram11_checked box20986_6_gram12_checked

private def box20986_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram9_right.bind (run row20986Orientation.signs 4 0xb672b270b640b340))).map Grid.toRows)
private def box20986_6_gram13_run0 : Option (Grid 12) := box20986_6_gram13_run0Rows.map Grid.ofRows
private theorem box20986_6_gram13_run0_eq : (box20986_6_gram9_right.bind (run row20986Orientation.signs 4 0xb672b270b640b340)) = box20986_6_gram13_run0 := by decide +kernel

private theorem box20986_6_gram13_run : box20986_6_gram9_right.bind (run row20986Orientation.signs 4 0xb672b270b640b340) = box20986_6_gram13_run0 :=
  box20986_6_gram13_run0_eq

private def box20986_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram13_run0 0 0 0 7 (104818199841423) false).map Grid.toRows)
private def box20986_6_gram13_left : Option (Grid 12) := box20986_6_gram13_leftRows.map Grid.ofRows
private theorem box20986_6_gram13_left_eq : splitChild? row20986Orientation.signs box20986_6_gram13_run0 0 0 0 7 (104818199841423) false = box20986_6_gram13_left := by decide +kernel

private def box20986_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram13_run0 0 0 0 7 (104818199841423) true).map Grid.toRows)
private def box20986_6_gram13_right : Option (Grid 12) := box20986_6_gram13_rightRows.map Grid.ofRows
private theorem box20986_6_gram13_right_eq : splitChild? row20986Orientation.signs box20986_6_gram13_run0 0 0 0 7 (104818199841423) true = box20986_6_gram13_right := by decide +kernel

private def box20986_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram13_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130))).map Grid.toRows)
private def box20986_6_gram14_run0 : Option (Grid 12) := box20986_6_gram14_run0Rows.map Grid.ofRows
private theorem box20986_6_gram14_run0_eq : (box20986_6_gram13_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130)) = box20986_6_gram14_run0 := by decide +kernel

private theorem box20986_6_gram14_run : box20986_6_gram13_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130) = box20986_6_gram14_run0 :=
  box20986_6_gram14_run0_eq

def box20986_6_gram14 : Tree 12 := .close 7 0x73b887537541b370734071407130
private theorem box20986_6_gram14_checked : box20986_6_gram14.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram14_run (by decide +kernel)

private def box20986_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram13_right.bind (run row20986Orientation.signs 32 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130b320a1b99173b27097b8a1b887538253b3827532703287b182b0b670b27032707140b130b32073648253703287b0b27032706340614060727032327076407320))).map Grid.toRows)
private def box20986_6_gram15_run0 : Option (Grid 12) := box20986_6_gram15_run0Rows.map Grid.ofRows
private theorem box20986_6_gram15_run0_eq : (box20986_6_gram13_right.bind (run row20986Orientation.signs 32 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130b320a1b99173b27097b8a1b887538253b3827532703287b182b0b670b27032707140b130b32073648253703287b0b27032706340614060727032327076407320)) = box20986_6_gram15_run0 := by decide +kernel

private def box20986_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram15_run0.bind (run row20986Orientation.signs 28 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130))).map Grid.toRows)
private def box20986_6_gram15_run32 : Option (Grid 12) := box20986_6_gram15_run32Rows.map Grid.ofRows
private theorem box20986_6_gram15_run32_eq : (box20986_6_gram15_run0.bind (run row20986Orientation.signs 28 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130)) = box20986_6_gram15_run32 := by decide +kernel

private theorem box20986_6_gram15_run : box20986_6_gram13_right.bind (run row20986Orientation.signs 60 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130b320a1b99173b27097b8a1b887538253b3827532703287b182b0b670b27032707140b130b32073648253703287b0b27032706340614060727032327076407320) = box20986_6_gram15_run32 :=
  run_from_eq row20986Orientation.signs 32 28 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130b320a1b99173b27097b8a1b887538253b3827532703287b182b0b670b27032707140b130b32073648253703287b0b27032706340614060727032327076407320 box20986_6_gram15_run0_eq (box20986_6_gram15_run32_eq)

def box20986_6_gram15 : Tree 12 := .close 60 0xb1a5a195b185b5938573b382753287b1a5b182b1b571b2703270b1607140a1b891b8b1a8a1b67032b6a1b670b1602130a1b8b6a13270b130b320a1b99173b27097b8a1b887538253b3827532703287b182b0b670b27032707140b130b32073648253703287b0b27032706340614060727032327076407320
private theorem box20986_6_gram15_checked : box20986_6_gram15.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box20986_6_gram15_run (by decide +kernel)

def box20986_6_gram13 : Tree 12 := .split 4 0xb672b270b640b340 0 7 (104818199841423) box20986_6_gram14 box20986_6_gram15
private theorem box20986_6_gram13_checked : box20986_6_gram13.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram13_run box20986_6_gram13_left_eq box20986_6_gram13_right_eq box20986_6_gram14_checked box20986_6_gram15_checked

def box20986_6_gram9 : Tree 12 := .split 0 0x0 0 11 (124089043844279) box20986_6_gram10 box20986_6_gram13
private theorem box20986_6_gram9_checked : box20986_6_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram9_run box20986_6_gram9_left_eq box20986_6_gram9_right_eq box20986_6_gram10_checked box20986_6_gram13_checked

def box20986_6_gram7 : Tree 12 := .split 0 0x0 0 7 (80440053941638) box20986_6_gram8 box20986_6_gram9
private theorem box20986_6_gram7_checked : box20986_6_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box20986_6_gram7_run box20986_6_gram7_left_eq box20986_6_gram7_right_eq box20986_6_gram8_checked box20986_6_gram9_checked

private theorem box20986_6_gram16_run : box20986_6_gram6_right.bind (run row20986Orientation.signs 0 0x0) = box20986_6_gram6_right :=
  run_from_zero row20986Orientation.signs 0 box20986_6_gram6_right

private def box20986_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_right 0 0 0 7 (80440053941638) false).map Grid.toRows)
private def box20986_6_gram16_left : Option (Grid 12) := box20986_6_gram16_leftRows.map Grid.ofRows
private theorem box20986_6_gram16_left_eq : splitChild? row20986Orientation.signs box20986_6_gram6_right 0 0 0 7 (80440053941638) false = box20986_6_gram16_left := by decide +kernel

private def box20986_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram6_right 0 0 0 7 (80440053941638) true).map Grid.toRows)
private def box20986_6_gram16_right : Option (Grid 12) := box20986_6_gram16_rightRows.map Grid.ofRows
private theorem box20986_6_gram16_right_eq : splitChild? row20986Orientation.signs box20986_6_gram6_right 0 0 0 7 (80440053941638) true = box20986_6_gram16_right := by decide +kernel

private def box20986_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram16_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_6_gram17_run0 : Option (Grid 12) := box20986_6_gram17_run0Rows.map Grid.ofRows
private theorem box20986_6_gram17_run0_eq : (box20986_6_gram16_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_6_gram17_run0 := by decide +kernel

private theorem box20986_6_gram17_run : box20986_6_gram16_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_6_gram17_run0 :=
  box20986_6_gram17_run0_eq

def box20986_6_gram17 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_6_gram17_checked : box20986_6_gram17.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram17_run (by decide +kernel)

private theorem box20986_6_gram18_run : box20986_6_gram16_right.bind (run row20986Orientation.signs 0 0x0) = box20986_6_gram16_right :=
  run_from_zero row20986Orientation.signs 0 box20986_6_gram16_right

private def box20986_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram16_right 0 0 0 11 (180669671838475) false).map Grid.toRows)
private def box20986_6_gram18_left : Option (Grid 12) := box20986_6_gram18_leftRows.map Grid.ofRows
private theorem box20986_6_gram18_left_eq : splitChild? row20986Orientation.signs box20986_6_gram16_right 0 0 0 11 (180669671838475) false = box20986_6_gram18_left := by decide +kernel

private def box20986_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram16_right 0 0 0 11 (180669671838475) true).map Grid.toRows)
private def box20986_6_gram18_right : Option (Grid 12) := box20986_6_gram18_rightRows.map Grid.ofRows
private theorem box20986_6_gram18_right_eq : splitChild? row20986Orientation.signs box20986_6_gram16_right 0 0 0 11 (180669671838475) true = box20986_6_gram18_right := by decide +kernel

private def box20986_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram18_left.bind (run row20986Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20986_6_gram19_run0 : Option (Grid 12) := box20986_6_gram19_run0Rows.map Grid.ofRows
private theorem box20986_6_gram19_run0_eq : (box20986_6_gram18_left.bind (run row20986Orientation.signs 2 0xb672b270)) = box20986_6_gram19_run0 := by decide +kernel

private theorem box20986_6_gram19_run : box20986_6_gram18_left.bind (run row20986Orientation.signs 2 0xb672b270) = box20986_6_gram19_run0 :=
  box20986_6_gram19_run0_eq

private def box20986_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram19_run0 0 0 0 7 (104818199841423) false).map Grid.toRows)
private def box20986_6_gram19_left : Option (Grid 12) := box20986_6_gram19_leftRows.map Grid.ofRows
private theorem box20986_6_gram19_left_eq : splitChild? row20986Orientation.signs box20986_6_gram19_run0 0 0 0 7 (104818199841423) false = box20986_6_gram19_left := by decide +kernel

private def box20986_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_6_gram19_run0 0 0 0 7 (104818199841423) true).map Grid.toRows)
private def box20986_6_gram19_right : Option (Grid 12) := box20986_6_gram19_rightRows.map Grid.ofRows
private theorem box20986_6_gram19_right_eq : splitChild? row20986Orientation.signs box20986_6_gram19_run0 0 0 0 7 (104818199841423) true = box20986_6_gram19_right := by decide +kernel

private def box20986_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram19_left.bind (run row20986Orientation.signs 9 0xb0755074b58353717541b370734071407130))).map Grid.toRows)
private def box20986_6_gram20_run0 : Option (Grid 12) := box20986_6_gram20_run0Rows.map Grid.ofRows
private theorem box20986_6_gram20_run0_eq : (box20986_6_gram19_left.bind (run row20986Orientation.signs 9 0xb0755074b58353717541b370734071407130)) = box20986_6_gram20_run0 := by decide +kernel

private theorem box20986_6_gram20_run : box20986_6_gram19_left.bind (run row20986Orientation.signs 9 0xb0755074b58353717541b370734071407130) = box20986_6_gram20_run0 :=
  box20986_6_gram20_run0_eq

def box20986_6_gram20 : Tree 12 := .close 9 0xb0755074b58353717541b370734071407130
private theorem box20986_6_gram20_checked : box20986_6_gram20.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box20986_6_gram20_run (by decide +kernel)

private def box20986_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram19_right.bind (run row20986Orientation.signs 32 0xb531b13053b8b3a8a3b6b1a6a1b5a195b385b5939173a543a143b670b13097b8b3a893a891b5a395a584a463875387b17140b130a3b87364b57363406140b32087536072b2707640))).map Grid.toRows)
private def box20986_6_gram21_run0 : Option (Grid 12) := box20986_6_gram21_run0Rows.map Grid.ofRows
private theorem box20986_6_gram21_run0_eq : (box20986_6_gram19_right.bind (run row20986Orientation.signs 32 0xb531b13053b8b3a8a3b6b1a6a1b5a195b385b5939173a543a143b670b13097b8b3a893a891b5a395a584a463875387b17140b130a3b87364b57363406140b32087536072b2707640)) = box20986_6_gram21_run0 := by decide +kernel

private def box20986_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram21_run0.bind (run row20986Orientation.signs 4 0xb531b13053b8b3a8))).map Grid.toRows)
private def box20986_6_gram21_run32 : Option (Grid 12) := box20986_6_gram21_run32Rows.map Grid.ofRows
private theorem box20986_6_gram21_run32_eq : (box20986_6_gram21_run0.bind (run row20986Orientation.signs 4 0xb531b13053b8b3a8)) = box20986_6_gram21_run32 := by decide +kernel

private theorem box20986_6_gram21_run : box20986_6_gram19_right.bind (run row20986Orientation.signs 36 0xb531b13053b8b3a8a3b6b1a6a1b5a195b385b5939173a543a143b670b13097b8b3a893a891b5a395a584a463875387b17140b130a3b87364b57363406140b32087536072b2707640) = box20986_6_gram21_run32 :=
  run_from_eq row20986Orientation.signs 32 4 0xb531b13053b8b3a8a3b6b1a6a1b5a195b385b5939173a543a143b670b13097b8b3a893a891b5a395a584a463875387b17140b130a3b87364b57363406140b32087536072b2707640 box20986_6_gram21_run0_eq (box20986_6_gram21_run32_eq)

def box20986_6_gram21 : Tree 12 := .close 36 0xb531b13053b8b3a8a3b6b1a6a1b5a195b385b5939173a543a143b670b13097b8b3a893a891b5a395a584a463875387b17140b130a3b87364b57363406140b32087536072b2707640
private theorem box20986_6_gram21_checked : box20986_6_gram21.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box20986_6_gram21_run (by decide +kernel)

def box20986_6_gram19 : Tree 12 := .split 2 0xb672b270 0 7 (104818199841423) box20986_6_gram20 box20986_6_gram21
private theorem box20986_6_gram19_checked : box20986_6_gram19.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box20986_6_gram19_run box20986_6_gram19_left_eq box20986_6_gram19_right_eq box20986_6_gram20_checked box20986_6_gram21_checked

private def box20986_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_6_gram18_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5b185a593a583b672b532b251b230b130b320a3b893b853b8b385b593b532b251b230b130b320))).map Grid.toRows)
private def box20986_6_gram22_run0 : Option (Grid 12) := box20986_6_gram22_run0Rows.map Grid.ofRows
private theorem box20986_6_gram22_run0_eq : (box20986_6_gram18_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5b185a593a583b672b532b251b230b130b320a3b893b853b8b385b593b532b251b230b130b320)) = box20986_6_gram22_run0 := by decide +kernel

private theorem box20986_6_gram22_run : box20986_6_gram18_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5b185a593a583b672b532b251b230b130b320a3b893b853b8b385b593b532b251b230b130b320) = box20986_6_gram22_run0 :=
  box20986_6_gram22_run0_eq

def box20986_6_gram22 : Tree 12 := .close 21 0xb1a6a1b5b185a593a583b672b532b251b230b130b320a3b893b853b8b385b593b532b251b230b130b320
private theorem box20986_6_gram22_checked : box20986_6_gram22.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box20986_6_gram22_run (by decide +kernel)

def box20986_6_gram18 : Tree 12 := .split 0 0x0 0 11 (180669671838475) box20986_6_gram19 box20986_6_gram22
private theorem box20986_6_gram18_checked : box20986_6_gram18.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram18_run box20986_6_gram18_left_eq box20986_6_gram18_right_eq box20986_6_gram19_checked box20986_6_gram22_checked

def box20986_6_gram16 : Tree 12 := .split 0 0x0 0 7 (80440053941638) box20986_6_gram17 box20986_6_gram18
private theorem box20986_6_gram16_checked : box20986_6_gram16.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram16_run box20986_6_gram16_left_eq box20986_6_gram16_right_eq box20986_6_gram17_checked box20986_6_gram18_checked

def box20986_6_gram6 : Tree 12 := .split 17 0x21303210215370325021213032107364215321303210215376422130321021533210 0 11 (152379357841377) box20986_6_gram7 box20986_6_gram16
private theorem box20986_6_gram6_checked : box20986_6_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_6_gram6_run box20986_6_gram6_left_eq box20986_6_gram6_right_eq box20986_6_gram7_checked box20986_6_gram16_checked

def box20986_6_gram0 : Tree 12 := .split 18 0x82302130b083804384535481845354815471b4758475b375b17542537153215363406310 0 11 (95798729847181) box20986_6_gram1 box20986_6_gram6
private theorem box20986_6_gram0_checked : box20986_6_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_6_start = true :=
  Tree.checkToFrom_split_eq box20986_6_gram0_run box20986_6_gram0_left_eq box20986_6_gram0_right_eq box20986_6_gram1_checked box20986_6_gram6_checked

def box20986_6 : CoherenceTree 12 := .box box20986_6_gram0

theorem box20986_6_checked : box20986_6.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box20986_6_gram0)
    box20986_6_start_eq box20986_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
