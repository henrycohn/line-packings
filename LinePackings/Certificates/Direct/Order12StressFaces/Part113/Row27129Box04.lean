module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27129_4_start : Option (Grid 12) := box27129_4_startRows.map Grid.ofRows
private theorem box27129_4_start_eq : (some (angleStart row27129Pattern row27129Cuts (205265626766245, 205635062673177))) = box27129_4_start := by decide +kernel

private def box27129_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041))).map Grid.toRows)
private def box27129_4_gram0_run0 : Option (Grid 12) := box27129_4_gram0_run0Rows.map Grid.ofRows
private theorem box27129_4_gram0_run0_eq : (box27129_4_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041)) = box27129_4_gram0_run0 := by decide +kernel

private theorem box27129_4_gram0_run : box27129_4_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041) = box27129_4_gram0_run0 :=
  box27129_4_gram0_run0_eq

private def box27129_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram0_run0 0 0 0 6 (111770001300543) false).map Grid.toRows)
private def box27129_4_gram0_left : Option (Grid 12) := box27129_4_gram0_leftRows.map Grid.ofRows
private theorem box27129_4_gram0_left_eq : splitChild? row27129Orientation.signs box27129_4_gram0_run0 0 0 0 6 (111770001300543) false = box27129_4_gram0_left := by decide +kernel

private def box27129_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram0_run0 0 0 0 6 (111770001300543) true).map Grid.toRows)
private def box27129_4_gram0_right : Option (Grid 12) := box27129_4_gram0_rightRows.map Grid.ofRows
private theorem box27129_4_gram0_right_eq : splitChild? row27129Orientation.signs box27129_4_gram0_run0 0 0 0 6 (111770001300543) true = box27129_4_gram0_right := by decide +kernel

private theorem box27129_4_gram1_run : box27129_4_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_4_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_4_gram0_left

private def box27129_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram0_left 0 0 4 6 (-118672753043192) false).map Grid.toRows)
private def box27129_4_gram1_left : Option (Grid 12) := box27129_4_gram1_leftRows.map Grid.ofRows
private theorem box27129_4_gram1_left_eq : splitChild? row27129Orientation.signs box27129_4_gram0_left 0 0 4 6 (-118672753043192) false = box27129_4_gram1_left := by decide +kernel

private def box27129_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram0_left 0 0 4 6 (-118672753043192) true).map Grid.toRows)
private def box27129_4_gram1_right : Option (Grid 12) := box27129_4_gram1_rightRows.map Grid.ofRows
private theorem box27129_4_gram1_right_eq : splitChild? row27129Orientation.signs box27129_4_gram0_left 0 0 4 6 (-118672753043192) true = box27129_4_gram1_right := by decide +kernel

private def box27129_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_4_gram2_run0 : Option (Grid 12) := box27129_4_gram2_run0Rows.map Grid.ofRows
private theorem box27129_4_gram2_run0_eq : (box27129_4_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_4_gram2_run0 := by decide +kernel

private theorem box27129_4_gram2_run : box27129_4_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_4_gram2_run0 :=
  box27129_4_gram2_run0_eq

private def box27129_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram2_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27129_4_gram2_left : Option (Grid 12) := box27129_4_gram2_leftRows.map Grid.ofRows
private theorem box27129_4_gram2_left_eq : splitChild? row27129Orientation.signs box27129_4_gram2_run0 0 0 0 6 (64837470614226) false = box27129_4_gram2_left := by decide +kernel

private def box27129_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram2_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27129_4_gram2_right : Option (Grid 12) := box27129_4_gram2_rightRows.map Grid.ofRows
private theorem box27129_4_gram2_right_eq : splitChild? row27129Orientation.signs box27129_4_gram2_run0 0 0 0 6 (64837470614226) true = box27129_4_gram2_right := by decide +kernel

private def box27129_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram2_left.bind (run row27129Orientation.signs 5 0xa06464a0a09690616190))).map Grid.toRows)
private def box27129_4_gram3_run0 : Option (Grid 12) := box27129_4_gram3_run0Rows.map Grid.ofRows
private theorem box27129_4_gram3_run0_eq : (box27129_4_gram2_left.bind (run row27129Orientation.signs 5 0xa06464a0a09690616190)) = box27129_4_gram3_run0 := by decide +kernel

private theorem box27129_4_gram3_run : box27129_4_gram2_left.bind (run row27129Orientation.signs 5 0xa06464a0a09690616190) = box27129_4_gram3_run0 :=
  box27129_4_gram3_run0_eq

def box27129_4_gram3 : Tree 12 := .close 5 0xa06464a0a09690616190
private theorem box27129_4_gram3_checked : box27129_4_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram3_run (by decide +kernel)

private theorem box27129_4_gram4_run : box27129_4_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_4_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_4_gram2_right

private def box27129_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram2_right 0 0 4 6 (-162153907858185) false).map Grid.toRows)
private def box27129_4_gram4_left : Option (Grid 12) := box27129_4_gram4_leftRows.map Grid.ofRows
private theorem box27129_4_gram4_left_eq : splitChild? row27129Orientation.signs box27129_4_gram2_right 0 0 4 6 (-162153907858185) false = box27129_4_gram4_left := by decide +kernel

private def box27129_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram2_right 0 0 4 6 (-162153907858185) true).map Grid.toRows)
private def box27129_4_gram4_right : Option (Grid 12) := box27129_4_gram4_rightRows.map Grid.ofRows
private theorem box27129_4_gram4_right_eq : splitChild? row27129Orientation.signs box27129_4_gram2_right 0 0 4 6 (-162153907858185) true = box27129_4_gram4_right := by decide +kernel

private def box27129_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964))).map Grid.toRows)
private def box27129_4_gram5_run0 : Option (Grid 12) := box27129_4_gram5_run0Rows.map Grid.ofRows
private theorem box27129_4_gram5_run0_eq : (box27129_4_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964)) = box27129_4_gram5_run0 := by decide +kernel

private theorem box27129_4_gram5_run : box27129_4_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964) = box27129_4_gram5_run0 :=
  box27129_4_gram5_run0_eq

private def box27129_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram5_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27129_4_gram5_left : Option (Grid 12) := box27129_4_gram5_leftRows.map Grid.ofRows
private theorem box27129_4_gram5_left_eq : splitChild? row27129Orientation.signs box27129_4_gram5_run0 0 0 0 6 (88303735957384) false = box27129_4_gram5_left := by decide +kernel

private def box27129_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram5_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27129_4_gram5_right : Option (Grid 12) := box27129_4_gram5_rightRows.map Grid.ofRows
private theorem box27129_4_gram5_right_eq : splitChild? row27129Orientation.signs box27129_4_gram5_run0 0 0 0 6 (88303735957384) true = box27129_4_gram5_right := by decide +kernel

private def box27129_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_4_gram6_run0 : Option (Grid 12) := box27129_4_gram6_run0Rows.map Grid.ofRows
private theorem box27129_4_gram6_run0_eq : (box27129_4_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_4_gram6_run0 := by decide +kernel

private theorem box27129_4_gram6_run : box27129_4_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_4_gram6_run0 :=
  box27129_4_gram6_run0_eq

def box27129_4_gram6 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_4_gram6_checked : box27129_4_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram6_run (by decide +kernel)

private def box27129_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram5_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_4_gram7_run0 : Option (Grid 12) := box27129_4_gram7_run0Rows.map Grid.ofRows
private theorem box27129_4_gram7_run0_eq : (box27129_4_gram5_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_4_gram7_run0 := by decide +kernel

private theorem box27129_4_gram7_run : box27129_4_gram5_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_4_gram7_run0 :=
  box27129_4_gram7_run0_eq

private def box27129_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram7_run0 0 0 4 6 (-184667571982228) false).map Grid.toRows)
private def box27129_4_gram7_left : Option (Grid 12) := box27129_4_gram7_leftRows.map Grid.ofRows
private theorem box27129_4_gram7_left_eq : splitChild? row27129Orientation.signs box27129_4_gram7_run0 0 0 4 6 (-184667571982228) false = box27129_4_gram7_left := by decide +kernel

private def box27129_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram7_run0 0 0 4 6 (-184667571982228) true).map Grid.toRows)
private def box27129_4_gram7_right : Option (Grid 12) := box27129_4_gram7_rightRows.map Grid.ofRows
private theorem box27129_4_gram7_right_eq : splitChild? row27129Orientation.signs box27129_4_gram7_run0 0 0 4 6 (-184667571982228) true = box27129_4_gram7_right := by decide +kernel

private def box27129_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram7_left.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_4_gram8_run0 : Option (Grid 12) := box27129_4_gram8_run0Rows.map Grid.ofRows
private theorem box27129_4_gram8_run0_eq : (box27129_4_gram7_left.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_4_gram8_run0 := by decide +kernel

private theorem box27129_4_gram8_run : box27129_4_gram7_left.bind (run row27129Orientation.signs 2 0x60949064) = box27129_4_gram8_run0 :=
  box27129_4_gram8_run0_eq

def box27129_4_gram8 : Tree 12 := .close 2 0x60949064
private theorem box27129_4_gram8_checked : box27129_4_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram8_run (by decide +kernel)

private def box27129_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram7_right.bind (run row27129Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27129_4_gram9_run0 : Option (Grid 12) := box27129_4_gram9_run0Rows.map Grid.ofRows
private theorem box27129_4_gram9_run0_eq : (box27129_4_gram7_right.bind (run row27129Orientation.signs 1 0x9064)) = box27129_4_gram9_run0 := by decide +kernel

private theorem box27129_4_gram9_run : box27129_4_gram7_right.bind (run row27129Orientation.signs 1 0x9064) = box27129_4_gram9_run0 :=
  box27129_4_gram9_run0_eq

def box27129_4_gram9 : Tree 12 := .close 1 0x9064
private theorem box27129_4_gram9_checked : box27129_4_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram9_run (by decide +kernel)

def box27129_4_gram7 : Tree 12 := .split 3 0x906161406120 4 6 (-184667571982228) box27129_4_gram8 box27129_4_gram9
private theorem box27129_4_gram7_checked : box27129_4_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27129_4_gram7_run box27129_4_gram7_left_eq box27129_4_gram7_right_eq box27129_4_gram8_checked box27129_4_gram9_checked

def box27129_4_gram5 : Tree 12 := .split 3 0x61a4a194a964 0 6 (88303735957384) box27129_4_gram6 box27129_4_gram7
private theorem box27129_4_gram5_checked : box27129_4_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram5_run box27129_4_gram5_left_eq box27129_4_gram5_right_eq box27129_4_gram6_checked box27129_4_gram7_checked

private def box27129_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064))).map Grid.toRows)
private def box27129_4_gram10_run0 : Option (Grid 12) := box27129_4_gram10_run0Rows.map Grid.ofRows
private theorem box27129_4_gram10_run0_eq : (box27129_4_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064)) = box27129_4_gram10_run0 := by decide +kernel

private theorem box27129_4_gram10_run : box27129_4_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064) = box27129_4_gram10_run0 :=
  box27129_4_gram10_run0_eq

def box27129_4_gram10 : Tree 12 := .close 4 0xa09690a4a964a064
private theorem box27129_4_gram10_checked : box27129_4_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram10_run (by decide +kernel)

def box27129_4_gram4 : Tree 12 := .split 0 0x0 4 6 (-162153907858185) box27129_4_gram5 box27129_4_gram10
private theorem box27129_4_gram4_checked : box27129_4_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_4_gram4_run box27129_4_gram4_left_eq box27129_4_gram4_right_eq box27129_4_gram5_checked box27129_4_gram10_checked

def box27129_4_gram2 : Tree 12 := .split 1 0x61a4 0 6 (64837470614226) box27129_4_gram3 box27129_4_gram4
private theorem box27129_4_gram2_checked : box27129_4_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram2_run box27129_4_gram2_left_eq box27129_4_gram2_right_eq box27129_4_gram3_checked box27129_4_gram4_checked

private def box27129_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_4_gram11_run0 : Option (Grid 12) := box27129_4_gram11_run0Rows.map Grid.ofRows
private theorem box27129_4_gram11_run0_eq : (box27129_4_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_4_gram11_run0 := by decide +kernel

private theorem box27129_4_gram11_run : box27129_4_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_4_gram11_run0 :=
  box27129_4_gram11_run0_eq

def box27129_4_gram11 : Tree 12 := .close 3 0x506450415460
private theorem box27129_4_gram11_checked : box27129_4_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram11_run (by decide +kernel)

def box27129_4_gram1 : Tree 12 := .split 0 0x0 4 6 (-118672753043192) box27129_4_gram2 box27129_4_gram11
private theorem box27129_4_gram1_checked : box27129_4_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram1_run box27129_4_gram1_left_eq box27129_4_gram1_right_eq box27129_4_gram2_checked box27129_4_gram11_checked

private def box27129_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram0_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_4_gram12_run0 : Option (Grid 12) := box27129_4_gram12_run0Rows.map Grid.ofRows
private theorem box27129_4_gram12_run0_eq : (box27129_4_gram0_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_4_gram12_run0 := by decide +kernel

private theorem box27129_4_gram12_run : box27129_4_gram0_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_4_gram12_run0 :=
  box27129_4_gram12_run0_eq

private def box27129_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram12_run0 0 0 4 6 (-118672753043192) false).map Grid.toRows)
private def box27129_4_gram12_left : Option (Grid 12) := box27129_4_gram12_leftRows.map Grid.ofRows
private theorem box27129_4_gram12_left_eq : splitChild? row27129Orientation.signs box27129_4_gram12_run0 0 0 4 6 (-118672753043192) false = box27129_4_gram12_left := by decide +kernel

private def box27129_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram12_run0 0 0 4 6 (-118672753043192) true).map Grid.toRows)
private def box27129_4_gram12_right : Option (Grid 12) := box27129_4_gram12_rightRows.map Grid.ofRows
private theorem box27129_4_gram12_right_eq : splitChild? row27129Orientation.signs box27129_4_gram12_run0 0 0 4 6 (-118672753043192) true = box27129_4_gram12_right := by decide +kernel

private theorem box27129_4_gram13_run : box27129_4_gram12_left.bind (run row27129Orientation.signs 0 0x0) = box27129_4_gram12_left :=
  run_from_zero row27129Orientation.signs 0 box27129_4_gram12_left

private def box27129_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram12_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27129_4_gram13_left : Option (Grid 12) := box27129_4_gram13_leftRows.map Grid.ofRows
private theorem box27129_4_gram13_left_eq : splitChild? row27129Orientation.signs box27129_4_gram12_left 0 0 0 6 (158702531986860) false = box27129_4_gram13_left := by decide +kernel

private def box27129_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram12_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27129_4_gram13_right : Option (Grid 12) := box27129_4_gram13_rightRows.map Grid.ofRows
private theorem box27129_4_gram13_right_eq : splitChild? row27129Orientation.signs box27129_4_gram12_left 0 0 0 6 (158702531986860) true = box27129_4_gram13_right := by decide +kernel

private theorem box27129_4_gram14_run : box27129_4_gram13_left.bind (run row27129Orientation.signs 0 0x0) = box27129_4_gram13_left :=
  run_from_zero row27129Orientation.signs 0 box27129_4_gram13_left

private def box27129_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram13_left 0 0 4 6 (-162153907858185) false).map Grid.toRows)
private def box27129_4_gram14_left : Option (Grid 12) := box27129_4_gram14_leftRows.map Grid.ofRows
private theorem box27129_4_gram14_left_eq : splitChild? row27129Orientation.signs box27129_4_gram13_left 0 0 4 6 (-162153907858185) false = box27129_4_gram14_left := by decide +kernel

private def box27129_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram13_left 0 0 4 6 (-162153907858185) true).map Grid.toRows)
private def box27129_4_gram14_right : Option (Grid 12) := box27129_4_gram14_rightRows.map Grid.ofRows
private theorem box27129_4_gram14_right_eq : splitChild? row27129Orientation.signs box27129_4_gram13_left 0 0 4 6 (-162153907858185) true = box27129_4_gram14_right := by decide +kernel

private def box27129_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram14_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_4_gram15_run0 : Option (Grid 12) := box27129_4_gram15_run0Rows.map Grid.ofRows
private theorem box27129_4_gram15_run0_eq : (box27129_4_gram14_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_4_gram15_run0 := by decide +kernel

private theorem box27129_4_gram15_run : box27129_4_gram14_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_4_gram15_run0 :=
  box27129_4_gram15_run0_eq

private def box27129_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram15_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27129_4_gram15_left : Option (Grid 12) := box27129_4_gram15_leftRows.map Grid.ofRows
private theorem box27129_4_gram15_left_eq : splitChild? row27129Orientation.signs box27129_4_gram15_run0 0 0 0 6 (135236266643701) false = box27129_4_gram15_left := by decide +kernel

private def box27129_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram15_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27129_4_gram15_right : Option (Grid 12) := box27129_4_gram15_rightRows.map Grid.ofRows
private theorem box27129_4_gram15_right_eq : splitChild? row27129Orientation.signs box27129_4_gram15_run0 0 0 0 6 (135236266643701) true = box27129_4_gram15_right := by decide +kernel

private def box27129_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram15_left.bind (run row27129Orientation.signs 32 0x40755074754270425261506154a061502140423061205410521042a632a660a4639450a3a053a062506142319321a290619063103210a2964296a053a062a29192619061506121606140))).map Grid.toRows)
private def box27129_4_gram16_run0 : Option (Grid 12) := box27129_4_gram16_run0Rows.map Grid.ofRows
private theorem box27129_4_gram16_run0_eq : (box27129_4_gram15_left.bind (run row27129Orientation.signs 32 0x40755074754270425261506154a061502140423061205410521042a632a660a4639450a3a053a062506142319321a290619063103210a2964296a053a062a29192619061506121606140)) = box27129_4_gram16_run0 := by decide +kernel

private def box27129_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram16_run0.bind (run row27129Orientation.signs 5 0x40755074754270425261))).map Grid.toRows)
private def box27129_4_gram16_run32 : Option (Grid 12) := box27129_4_gram16_run32Rows.map Grid.ofRows
private theorem box27129_4_gram16_run32_eq : (box27129_4_gram16_run0.bind (run row27129Orientation.signs 5 0x40755074754270425261)) = box27129_4_gram16_run32 := by decide +kernel

private theorem box27129_4_gram16_run : box27129_4_gram15_left.bind (run row27129Orientation.signs 37 0x40755074754270425261506154a061502140423061205410521042a632a660a4639450a3a053a062506142319321a290619063103210a2964296a053a062a29192619061506121606140) = box27129_4_gram16_run32 :=
  run_from_eq row27129Orientation.signs 32 5 0x40755074754270425261506154a061502140423061205410521042a632a660a4639450a3a053a062506142319321a290619063103210a2964296a053a062a29192619061506121606140 box27129_4_gram16_run0_eq (box27129_4_gram16_run32_eq)

def box27129_4_gram16 : Tree 12 := .close 37 0x40755074754270425261506154a061502140423061205410521042a632a660a4639450a3a053a062506142319321a290619063103210a2964296a053a062a29192619061506121606140
private theorem box27129_4_gram16_checked : box27129_4_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram16_run (by decide +kernel)

private def box27129_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram15_right.bind (run row27129Orientation.signs 19 0x32404230321042a632a66394a290429093409310a0629062a291926190614260216061406120))).map Grid.toRows)
private def box27129_4_gram17_run0 : Option (Grid 12) := box27129_4_gram17_run0Rows.map Grid.ofRows
private theorem box27129_4_gram17_run0_eq : (box27129_4_gram15_right.bind (run row27129Orientation.signs 19 0x32404230321042a632a66394a290429093409310a0629062a291926190614260216061406120)) = box27129_4_gram17_run0 := by decide +kernel

private theorem box27129_4_gram17_run : box27129_4_gram15_right.bind (run row27129Orientation.signs 19 0x32404230321042a632a66394a290429093409310a0629062a291926190614260216061406120) = box27129_4_gram17_run0 :=
  box27129_4_gram17_run0_eq

def box27129_4_gram17 : Tree 12 := .close 19 0x32404230321042a632a66394a290429093409310a0629062a291926190614260216061406120
private theorem box27129_4_gram17_checked : box27129_4_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram17_run (by decide +kernel)

def box27129_4_gram15 : Tree 12 := .split 1 0xa964 0 6 (135236266643701) box27129_4_gram16 box27129_4_gram17
private theorem box27129_4_gram15_checked : box27129_4_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram15_run box27129_4_gram15_left_eq box27129_4_gram15_right_eq box27129_4_gram16_checked box27129_4_gram17_checked

private def box27129_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram14_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_4_gram18_run0 : Option (Grid 12) := box27129_4_gram18_run0Rows.map Grid.ofRows
private theorem box27129_4_gram18_run0_eq : (box27129_4_gram14_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_4_gram18_run0 := by decide +kernel

private theorem box27129_4_gram18_run : box27129_4_gram14_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_4_gram18_run0 :=
  box27129_4_gram18_run0_eq

private def box27129_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram18_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27129_4_gram18_left : Option (Grid 12) := box27129_4_gram18_leftRows.map Grid.ofRows
private theorem box27129_4_gram18_left_eq : splitChild? row27129Orientation.signs box27129_4_gram18_run0 0 0 0 6 (135236266643701) false = box27129_4_gram18_left := by decide +kernel

private def box27129_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram18_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27129_4_gram18_right : Option (Grid 12) := box27129_4_gram18_rightRows.map Grid.ofRows
private theorem box27129_4_gram18_right_eq : splitChild? row27129Orientation.signs box27129_4_gram18_run0 0 0 0 6 (135236266643701) true = box27129_4_gram18_right := by decide +kernel

private def box27129_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140))).map Grid.toRows)
private def box27129_4_gram19_run0 : Option (Grid 12) := box27129_4_gram19_run0Rows.map Grid.ofRows
private theorem box27129_4_gram19_run0_eq : (box27129_4_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140)) = box27129_4_gram19_run0 := by decide +kernel

private theorem box27129_4_gram19_run : box27129_4_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140) = box27129_4_gram19_run0 :=
  box27129_4_gram19_run0_eq

def box27129_4_gram19 : Tree 12 := .close 8 0x60a4a064a05350415460a09650616140
private theorem box27129_4_gram19_checked : box27129_4_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram19_run (by decide +kernel)

private def box27129_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram18_right.bind (run row27129Orientation.signs 10 0x9061904191606120219690629261216061406120))).map Grid.toRows)
private def box27129_4_gram20_run0 : Option (Grid 12) := box27129_4_gram20_run0Rows.map Grid.ofRows
private theorem box27129_4_gram20_run0_eq : (box27129_4_gram18_right.bind (run row27129Orientation.signs 10 0x9061904191606120219690629261216061406120)) = box27129_4_gram20_run0 := by decide +kernel

private theorem box27129_4_gram20_run : box27129_4_gram18_right.bind (run row27129Orientation.signs 10 0x9061904191606120219690629261216061406120) = box27129_4_gram20_run0 :=
  box27129_4_gram20_run0_eq

def box27129_4_gram20 : Tree 12 := .close 10 0x9061904191606120219690629261216061406120
private theorem box27129_4_gram20_checked : box27129_4_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram20_run (by decide +kernel)

def box27129_4_gram18 : Tree 12 := .split 1 0xa964 0 6 (135236266643701) box27129_4_gram19 box27129_4_gram20
private theorem box27129_4_gram18_checked : box27129_4_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27129_4_gram18_run box27129_4_gram18_left_eq box27129_4_gram18_right_eq box27129_4_gram19_checked box27129_4_gram20_checked

def box27129_4_gram14 : Tree 12 := .split 0 0x0 4 6 (-162153907858185) box27129_4_gram15 box27129_4_gram18
private theorem box27129_4_gram14_checked : box27129_4_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram14_run box27129_4_gram14_left_eq box27129_4_gram14_right_eq box27129_4_gram15_checked box27129_4_gram18_checked

private def box27129_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram13_right.bind (run row27129Orientation.signs 14 0x61202196926595615261612052102196926121606195956161406120))).map Grid.toRows)
private def box27129_4_gram21_run0 : Option (Grid 12) := box27129_4_gram21_run0Rows.map Grid.ofRows
private theorem box27129_4_gram21_run0_eq : (box27129_4_gram13_right.bind (run row27129Orientation.signs 14 0x61202196926595615261612052102196926121606195956161406120)) = box27129_4_gram21_run0 := by decide +kernel

private theorem box27129_4_gram21_run : box27129_4_gram13_right.bind (run row27129Orientation.signs 14 0x61202196926595615261612052102196926121606195956161406120) = box27129_4_gram21_run0 :=
  box27129_4_gram21_run0_eq

def box27129_4_gram21 : Tree 12 := .close 14 0x61202196926595615261612052102196926121606195956161406120
private theorem box27129_4_gram21_checked : box27129_4_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram21_run (by decide +kernel)

def box27129_4_gram13 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27129_4_gram14 box27129_4_gram21
private theorem box27129_4_gram13_checked : box27129_4_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_4_gram13_run box27129_4_gram13_left_eq box27129_4_gram13_right_eq box27129_4_gram14_checked box27129_4_gram21_checked

private def box27129_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706276a4a9646495))).map Grid.toRows)
private def box27129_4_gram22_run0 : Option (Grid 12) := box27129_4_gram22_run0Rows.map Grid.ofRows
private theorem box27129_4_gram22_run0_eq : (box27129_4_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706276a4a9646495)) = box27129_4_gram22_run0 := by decide +kernel

private theorem box27129_4_gram22_run : box27129_4_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706276a4a9646495) = box27129_4_gram22_run0 :=
  box27129_4_gram22_run0_eq

private def box27129_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram22_run0 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27129_4_gram22_left : Option (Grid 12) := box27129_4_gram22_leftRows.map Grid.ofRows
private theorem box27129_4_gram22_left_eq : splitChild? row27129Orientation.signs box27129_4_gram22_run0 0 0 0 6 (158702531986860) false = box27129_4_gram22_left := by decide +kernel

private def box27129_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_4_gram22_run0 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27129_4_gram22_right : Option (Grid 12) := box27129_4_gram22_rightRows.map Grid.ofRows
private theorem box27129_4_gram22_right_eq : splitChild? row27129Orientation.signs box27129_4_gram22_run0 0 0 0 6 (158702531986860) true = box27129_4_gram22_right := by decide +kernel

private def box27129_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram22_left.bind (run row27129Orientation.signs 5 0x70a6a096607270627640))).map Grid.toRows)
private def box27129_4_gram23_run0 : Option (Grid 12) := box27129_4_gram23_run0Rows.map Grid.ofRows
private theorem box27129_4_gram23_run0_eq : (box27129_4_gram22_left.bind (run row27129Orientation.signs 5 0x70a6a096607270627640)) = box27129_4_gram23_run0 := by decide +kernel

private theorem box27129_4_gram23_run : box27129_4_gram22_left.bind (run row27129Orientation.signs 5 0x70a6a096607270627640) = box27129_4_gram23_run0 :=
  box27129_4_gram23_run0_eq

def box27129_4_gram23 : Tree 12 := .close 5 0x70a6a096607270627640
private theorem box27129_4_gram23_checked : box27129_4_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27129_4_gram23_run (by decide +kernel)

private def box27129_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_4_gram22_right.bind (run row27129Orientation.signs 26 0x20a7a296a276a076a96470646472a072706276424231216042306120921032104296219661959062956192612160619595616120))).map Grid.toRows)
private def box27129_4_gram24_run0 : Option (Grid 12) := box27129_4_gram24_run0Rows.map Grid.ofRows
private theorem box27129_4_gram24_run0_eq : (box27129_4_gram22_right.bind (run row27129Orientation.signs 26 0x20a7a296a276a076a96470646472a072706276424231216042306120921032104296219661959062956192612160619595616120)) = box27129_4_gram24_run0 := by decide +kernel

private theorem box27129_4_gram24_run : box27129_4_gram22_right.bind (run row27129Orientation.signs 26 0x20a7a296a276a076a96470646472a072706276424231216042306120921032104296219661959062956192612160619595616120) = box27129_4_gram24_run0 :=
  box27129_4_gram24_run0_eq

def box27129_4_gram24 : Tree 12 := .close 26 0x20a7a296a276a076a96470646472a072706276424231216042306120921032104296219661959062956192612160619595616120
private theorem box27129_4_gram24_checked : box27129_4_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_4_gram24_run (by decide +kernel)

def box27129_4_gram22 : Tree 12 := .split 6 0x619595a3706276a4a9646495 0 6 (158702531986860) box27129_4_gram23 box27129_4_gram24
private theorem box27129_4_gram22_checked : box27129_4_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_4_gram22_run box27129_4_gram22_left_eq box27129_4_gram22_right_eq box27129_4_gram23_checked box27129_4_gram24_checked

def box27129_4_gram12 : Tree 12 := .split 1 0x6120 4 6 (-118672753043192) box27129_4_gram13 box27129_4_gram22
private theorem box27129_4_gram12_checked : box27129_4_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_4_gram12_run box27129_4_gram12_left_eq box27129_4_gram12_right_eq box27129_4_gram13_checked box27129_4_gram22_checked

def box27129_4_gram0 : Tree 12 := .split 5 0x54a350a3a153a0439041 0 6 (111770001300543) box27129_4_gram1 box27129_4_gram12
private theorem box27129_4_gram0_checked : box27129_4_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_4_start = true :=
  Tree.checkToFrom_split_eq box27129_4_gram0_run box27129_4_gram0_left_eq box27129_4_gram0_right_eq box27129_4_gram1_checked box27129_4_gram12_checked

def box27129_4 : CoherenceTree 12 := .box box27129_4_gram0

theorem box27129_4_checked : box27129_4.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27129_4_gram0)
    box27129_4_start_eq box27129_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
