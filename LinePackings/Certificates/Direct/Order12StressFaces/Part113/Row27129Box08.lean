module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27129_8_start : Option (Grid 12) := box27129_8_startRows.map Grid.ofRows
private theorem box27129_8_start_eq : (some (angleStart row27129Pattern row27129Cuts (206743370393976, 207112806300908))) = box27129_8_start := by decide +kernel

private def box27129_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_start.bind (run row27129Orientation.signs 13 0x3210213032102130321061b56495b19554a350a3a153a0439041))).map Grid.toRows)
private def box27129_8_gram0_run0 : Option (Grid 12) := box27129_8_gram0_run0Rows.map Grid.ofRows
private theorem box27129_8_gram0_run0_eq : (box27129_8_start.bind (run row27129Orientation.signs 13 0x3210213032102130321061b56495b19554a350a3a153a0439041)) = box27129_8_gram0_run0 := by decide +kernel

private theorem box27129_8_gram0_run : box27129_8_start.bind (run row27129Orientation.signs 13 0x3210213032102130321061b56495b19554a350a3a153a0439041) = box27129_8_gram0_run0 :=
  box27129_8_gram0_run0_eq

private def box27129_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram0_run0 0 0 0 6 (114671920349500) false).map Grid.toRows)
private def box27129_8_gram0_left : Option (Grid 12) := box27129_8_gram0_leftRows.map Grid.ofRows
private theorem box27129_8_gram0_left_eq : splitChild? row27129Orientation.signs box27129_8_gram0_run0 0 0 0 6 (114671920349500) false = box27129_8_gram0_left := by decide +kernel

private def box27129_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram0_run0 0 0 0 6 (114671920349500) true).map Grid.toRows)
private def box27129_8_gram0_right : Option (Grid 12) := box27129_8_gram0_rightRows.map Grid.ofRows
private theorem box27129_8_gram0_right_eq : splitChild? row27129Orientation.signs box27129_8_gram0_run0 0 0 0 6 (114671920349500) true = box27129_8_gram0_right := by decide +kernel

private theorem box27129_8_gram1_run : box27129_8_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_8_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_8_gram0_left

private def box27129_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram0_left 0 0 4 6 (-123950781345937) false).map Grid.toRows)
private def box27129_8_gram1_left : Option (Grid 12) := box27129_8_gram1_leftRows.map Grid.ofRows
private theorem box27129_8_gram1_left_eq : splitChild? row27129Orientation.signs box27129_8_gram0_left 0 0 4 6 (-123950781345937) false = box27129_8_gram1_left := by decide +kernel

private def box27129_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram0_left 0 0 4 6 (-123950781345937) true).map Grid.toRows)
private def box27129_8_gram1_right : Option (Grid 12) := box27129_8_gram1_rightRows.map Grid.ofRows
private theorem box27129_8_gram1_right_eq : splitChild? row27129Orientation.signs box27129_8_gram0_left 0 0 4 6 (-123950781345937) true = box27129_8_gram1_right := by decide +kernel

private def box27129_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_8_gram2_run0 : Option (Grid 12) := box27129_8_gram2_run0Rows.map Grid.ofRows
private theorem box27129_8_gram2_run0_eq : (box27129_8_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_8_gram2_run0 := by decide +kernel

private theorem box27129_8_gram2_run : box27129_8_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_8_gram2_run0 :=
  box27129_8_gram2_run0_eq

private def box27129_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram2_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27129_8_gram2_left : Option (Grid 12) := box27129_8_gram2_leftRows.map Grid.ofRows
private theorem box27129_8_gram2_left_eq : splitChild? row27129Orientation.signs box27129_8_gram2_run0 0 0 0 6 (68451477373796) false = box27129_8_gram2_left := by decide +kernel

private def box27129_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram2_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27129_8_gram2_right : Option (Grid 12) := box27129_8_gram2_rightRows.map Grid.ofRows
private theorem box27129_8_gram2_right_eq : splitChild? row27129Orientation.signs box27129_8_gram2_run0 0 0 0 6 (68451477373796) true = box27129_8_gram2_right := by decide +kernel

private def box27129_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram2_left.bind (run row27129Orientation.signs 9 0x60a4a06464a0a09660a490616190a0969061))).map Grid.toRows)
private def box27129_8_gram3_run0 : Option (Grid 12) := box27129_8_gram3_run0Rows.map Grid.ofRows
private theorem box27129_8_gram3_run0_eq : (box27129_8_gram2_left.bind (run row27129Orientation.signs 9 0x60a4a06464a0a09660a490616190a0969061)) = box27129_8_gram3_run0 := by decide +kernel

private theorem box27129_8_gram3_run : box27129_8_gram2_left.bind (run row27129Orientation.signs 9 0x60a4a06464a0a09660a490616190a0969061) = box27129_8_gram3_run0 :=
  box27129_8_gram3_run0_eq

def box27129_8_gram3 : Tree 12 := .close 9 0x60a4a06464a0a09660a490616190a0969061
private theorem box27129_8_gram3_checked : box27129_8_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram3_run (by decide +kernel)

private theorem box27129_8_gram4_run : box27129_8_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_8_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_8_gram2_right

private def box27129_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram2_right 0 0 4 6 (-165531793823423) false).map Grid.toRows)
private def box27129_8_gram4_left : Option (Grid 12) := box27129_8_gram4_leftRows.map Grid.ofRows
private theorem box27129_8_gram4_left_eq : splitChild? row27129Orientation.signs box27129_8_gram2_right 0 0 4 6 (-165531793823423) false = box27129_8_gram4_left := by decide +kernel

private def box27129_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram2_right 0 0 4 6 (-165531793823423) true).map Grid.toRows)
private def box27129_8_gram4_right : Option (Grid 12) := box27129_8_gram4_rightRows.map Grid.ofRows
private theorem box27129_8_gram4_right_eq : splitChild? row27129Orientation.signs box27129_8_gram2_right 0 0 4 6 (-165531793823423) true = box27129_8_gram4_right := by decide +kernel

private def box27129_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram4_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_8_gram5_run0 : Option (Grid 12) := box27129_8_gram5_run0Rows.map Grid.ofRows
private theorem box27129_8_gram5_run0_eq : (box27129_8_gram4_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_8_gram5_run0 := by decide +kernel

private theorem box27129_8_gram5_run : box27129_8_gram4_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_8_gram5_run0 :=
  box27129_8_gram5_run0_eq

private def box27129_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram5_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27129_8_gram5_left : Option (Grid 12) := box27129_8_gram5_leftRows.map Grid.ofRows
private theorem box27129_8_gram5_left_eq : splitChild? row27129Orientation.signs box27129_8_gram5_run0 0 0 0 6 (91561698861648) false = box27129_8_gram5_left := by decide +kernel

private def box27129_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram5_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27129_8_gram5_right : Option (Grid 12) := box27129_8_gram5_rightRows.map Grid.ofRows
private theorem box27129_8_gram5_right_eq : splitChild? row27129Orientation.signs box27129_8_gram5_run0 0 0 0 6 (91561698861648) true = box27129_8_gram5_right := by decide +kernel

private def box27129_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram5_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064))).map Grid.toRows)
private def box27129_8_gram6_run0 : Option (Grid 12) := box27129_8_gram6_run0Rows.map Grid.ofRows
private theorem box27129_8_gram6_run0_eq : (box27129_8_gram5_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064)) = box27129_8_gram6_run0 := by decide +kernel

private theorem box27129_8_gram6_run : box27129_8_gram5_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064) = box27129_8_gram6_run0 :=
  box27129_8_gram6_run0_eq

def box27129_8_gram6 : Tree 12 := .close 4 0x40a6a096a0649064
private theorem box27129_8_gram6_checked : box27129_8_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram6_run (by decide +kernel)

private def box27129_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram5_right.bind (run row27129Orientation.signs 7 0x9061619090616190906161406120))).map Grid.toRows)
private def box27129_8_gram7_run0 : Option (Grid 12) := box27129_8_gram7_run0Rows.map Grid.ofRows
private theorem box27129_8_gram7_run0_eq : (box27129_8_gram5_right.bind (run row27129Orientation.signs 7 0x9061619090616190906161406120)) = box27129_8_gram7_run0 := by decide +kernel

private theorem box27129_8_gram7_run : box27129_8_gram5_right.bind (run row27129Orientation.signs 7 0x9061619090616190906161406120) = box27129_8_gram7_run0 :=
  box27129_8_gram7_run0_eq

private def box27129_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram7_run0 0 0 4 6 (-186322300062166) false).map Grid.toRows)
private def box27129_8_gram7_left : Option (Grid 12) := box27129_8_gram7_leftRows.map Grid.ofRows
private theorem box27129_8_gram7_left_eq : splitChild? row27129Orientation.signs box27129_8_gram7_run0 0 0 4 6 (-186322300062166) false = box27129_8_gram7_left := by decide +kernel

private def box27129_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram7_run0 0 0 4 6 (-186322300062166) true).map Grid.toRows)
private def box27129_8_gram7_right : Option (Grid 12) := box27129_8_gram7_rightRows.map Grid.ofRows
private theorem box27129_8_gram7_right_eq : splitChild? row27129Orientation.signs box27129_8_gram7_run0 0 0 4 6 (-186322300062166) true = box27129_8_gram7_right := by decide +kernel

private def box27129_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram7_left.bind (run row27129Orientation.signs 29 0x60a4a064a062a29192612140a13042a6a0624231a290216061306310321092619061216061306394a062631042a6a29693a4a964926121606140))).map Grid.toRows)
private def box27129_8_gram8_run0 : Option (Grid 12) := box27129_8_gram8_run0Rows.map Grid.ofRows
private theorem box27129_8_gram8_run0_eq : (box27129_8_gram7_left.bind (run row27129Orientation.signs 29 0x60a4a064a062a29192612140a13042a6a0624231a290216061306310321092619061216061306394a062631042a6a29693a4a964926121606140)) = box27129_8_gram8_run0 := by decide +kernel

private theorem box27129_8_gram8_run : box27129_8_gram7_left.bind (run row27129Orientation.signs 29 0x60a4a064a062a29192612140a13042a6a0624231a290216061306310321092619061216061306394a062631042a6a29693a4a964926121606140) = box27129_8_gram8_run0 :=
  box27129_8_gram8_run0_eq

def box27129_8_gram8 : Tree 12 := .close 29 0x60a4a064a062a29192612140a13042a6a0624231a290216061306310321092619061216061306394a062631042a6a29693a4a964926121606140
private theorem box27129_8_gram8_checked : box27129_8_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram8_run (by decide +kernel)

private def box27129_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram7_right.bind (run row27129Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27129_8_gram9_run0 : Option (Grid 12) := box27129_8_gram9_run0Rows.map Grid.ofRows
private theorem box27129_8_gram9_run0_eq : (box27129_8_gram7_right.bind (run row27129Orientation.signs 1 0x9064)) = box27129_8_gram9_run0 := by decide +kernel

private theorem box27129_8_gram9_run : box27129_8_gram7_right.bind (run row27129Orientation.signs 1 0x9064) = box27129_8_gram9_run0 :=
  box27129_8_gram9_run0_eq

def box27129_8_gram9 : Tree 12 := .close 1 0x9064
private theorem box27129_8_gram9_checked : box27129_8_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram9_run (by decide +kernel)

def box27129_8_gram7 : Tree 12 := .split 7 0x9061619090616190906161406120 4 6 (-186322300062166) box27129_8_gram8 box27129_8_gram9
private theorem box27129_8_gram7_checked : box27129_8_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27129_8_gram7_run box27129_8_gram7_left_eq box27129_8_gram7_right_eq box27129_8_gram8_checked box27129_8_gram9_checked

def box27129_8_gram5 : Tree 12 := .split 1 0xa964 0 6 (91561698861648) box27129_8_gram6 box27129_8_gram7
private theorem box27129_8_gram5_checked : box27129_8_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram5_run box27129_8_gram5_left_eq box27129_8_gram5_right_eq box27129_8_gram6_checked box27129_8_gram7_checked

private def box27129_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram4_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064))).map Grid.toRows)
private def box27129_8_gram10_run0 : Option (Grid 12) := box27129_8_gram10_run0Rows.map Grid.ofRows
private theorem box27129_8_gram10_run0_eq : (box27129_8_gram4_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064)) = box27129_8_gram10_run0 := by decide +kernel

private theorem box27129_8_gram10_run : box27129_8_gram4_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064) = box27129_8_gram10_run0 :=
  box27129_8_gram10_run0_eq

def box27129_8_gram10 : Tree 12 := .close 4 0xa096a964a0649064
private theorem box27129_8_gram10_checked : box27129_8_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram10_run (by decide +kernel)

def box27129_8_gram4 : Tree 12 := .split 0 0x0 4 6 (-165531793823423) box27129_8_gram5 box27129_8_gram10
private theorem box27129_8_gram4_checked : box27129_8_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_8_gram4_run box27129_8_gram4_left_eq box27129_8_gram4_right_eq box27129_8_gram5_checked box27129_8_gram10_checked

def box27129_8_gram2 : Tree 12 := .split 1 0x61a4 0 6 (68451477373796) box27129_8_gram3 box27129_8_gram4
private theorem box27129_8_gram2_checked : box27129_8_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram2_run box27129_8_gram2_left_eq box27129_8_gram2_right_eq box27129_8_gram3_checked box27129_8_gram4_checked

private def box27129_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram1_right.bind (run row27129Orientation.signs 6 0x406550645041541054965064))).map Grid.toRows)
private def box27129_8_gram11_run0 : Option (Grid 12) := box27129_8_gram11_run0Rows.map Grid.ofRows
private theorem box27129_8_gram11_run0_eq : (box27129_8_gram1_right.bind (run row27129Orientation.signs 6 0x406550645041541054965064)) = box27129_8_gram11_run0 := by decide +kernel

private theorem box27129_8_gram11_run : box27129_8_gram1_right.bind (run row27129Orientation.signs 6 0x406550645041541054965064) = box27129_8_gram11_run0 :=
  box27129_8_gram11_run0_eq

def box27129_8_gram11 : Tree 12 := .close 6 0x406550645041541054965064
private theorem box27129_8_gram11_checked : box27129_8_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram11_run (by decide +kernel)

def box27129_8_gram1 : Tree 12 := .split 0 0x0 4 6 (-123950781345937) box27129_8_gram2 box27129_8_gram11
private theorem box27129_8_gram1_checked : box27129_8_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram1_run box27129_8_gram1_left_eq box27129_8_gram1_right_eq box27129_8_gram2_checked box27129_8_gram11_checked

private def box27129_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram0_right.bind (run row27129Orientation.signs 11 0x61959561619595616195956161959561619595616120))).map Grid.toRows)
private def box27129_8_gram12_run0 : Option (Grid 12) := box27129_8_gram12_run0Rows.map Grid.ofRows
private theorem box27129_8_gram12_run0_eq : (box27129_8_gram0_right.bind (run row27129Orientation.signs 11 0x61959561619595616195956161959561619595616120)) = box27129_8_gram12_run0 := by decide +kernel

private theorem box27129_8_gram12_run : box27129_8_gram0_right.bind (run row27129Orientation.signs 11 0x61959561619595616195956161959561619595616120) = box27129_8_gram12_run0 :=
  box27129_8_gram12_run0_eq

private def box27129_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram12_run0 0 0 4 6 (-123950781345937) false).map Grid.toRows)
private def box27129_8_gram12_left : Option (Grid 12) := box27129_8_gram12_leftRows.map Grid.ofRows
private theorem box27129_8_gram12_left_eq : splitChild? row27129Orientation.signs box27129_8_gram12_run0 0 0 4 6 (-123950781345937) false = box27129_8_gram12_left := by decide +kernel

private def box27129_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram12_run0 0 0 4 6 (-123950781345937) true).map Grid.toRows)
private def box27129_8_gram12_right : Option (Grid 12) := box27129_8_gram12_rightRows.map Grid.ofRows
private theorem box27129_8_gram12_right_eq : splitChild? row27129Orientation.signs box27129_8_gram12_run0 0 0 4 6 (-123950781345937) true = box27129_8_gram12_right := by decide +kernel

private def box27129_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram12_left.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161959561))).map Grid.toRows)
private def box27129_8_gram13_run0 : Option (Grid 12) := box27129_8_gram13_run0Rows.map Grid.ofRows
private theorem box27129_8_gram13_run0_eq : (box27129_8_gram12_left.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161959561)) = box27129_8_gram13_run0 := by decide +kernel

private theorem box27129_8_gram13_run : box27129_8_gram12_left.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161959561) = box27129_8_gram13_run0 :=
  box27129_8_gram13_run0_eq

private def box27129_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram13_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27129_8_gram13_left : Option (Grid 12) := box27129_8_gram13_leftRows.map Grid.ofRows
private theorem box27129_8_gram13_left_eq : splitChild? row27129Orientation.signs box27129_8_gram13_run0 0 0 0 6 (160892363325204) false = box27129_8_gram13_left := by decide +kernel

private def box27129_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram13_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27129_8_gram13_right : Option (Grid 12) := box27129_8_gram13_rightRows.map Grid.ofRows
private theorem box27129_8_gram13_right_eq : splitChild? row27129Orientation.signs box27129_8_gram13_run0 0 0 0 6 (160892363325204) true = box27129_8_gram13_right := by decide +kernel

private theorem box27129_8_gram14_run : box27129_8_gram13_left.bind (run row27129Orientation.signs 0 0x0) = box27129_8_gram13_left :=
  run_from_zero row27129Orientation.signs 0 box27129_8_gram13_left

private def box27129_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram13_left 0 0 4 6 (-165531793823423) false).map Grid.toRows)
private def box27129_8_gram14_left : Option (Grid 12) := box27129_8_gram14_leftRows.map Grid.ofRows
private theorem box27129_8_gram14_left_eq : splitChild? row27129Orientation.signs box27129_8_gram13_left 0 0 4 6 (-165531793823423) false = box27129_8_gram14_left := by decide +kernel

private def box27129_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram13_left 0 0 4 6 (-165531793823423) true).map Grid.toRows)
private def box27129_8_gram14_right : Option (Grid 12) := box27129_8_gram14_rightRows.map Grid.ofRows
private theorem box27129_8_gram14_right_eq : splitChild? row27129Orientation.signs box27129_8_gram13_left 0 0 4 6 (-165531793823423) true = box27129_8_gram14_right := by decide +kernel

private def box27129_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram14_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_8_gram15_run0 : Option (Grid 12) := box27129_8_gram15_run0Rows.map Grid.ofRows
private theorem box27129_8_gram15_run0_eq : (box27129_8_gram14_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_8_gram15_run0 := by decide +kernel

private theorem box27129_8_gram15_run : box27129_8_gram14_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_8_gram15_run0 :=
  box27129_8_gram15_run0_eq

private def box27129_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram15_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27129_8_gram15_left : Option (Grid 12) := box27129_8_gram15_leftRows.map Grid.ofRows
private theorem box27129_8_gram15_left_eq : splitChild? row27129Orientation.signs box27129_8_gram15_run0 0 0 0 6 (137782141837352) false = box27129_8_gram15_left := by decide +kernel

private def box27129_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram15_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27129_8_gram15_right : Option (Grid 12) := box27129_8_gram15_rightRows.map Grid.ofRows
private theorem box27129_8_gram15_right_eq : splitChild? row27129Orientation.signs box27129_8_gram15_run0 0 0 0 6 (137782141837352) true = box27129_8_gram15_right := by decide +kernel

private def box27129_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram15_left.bind (run row27129Orientation.signs 21 0x32404230321042a63241a240214042a6a0624231a290a0623210a2964296a05392619061506121606140))).map Grid.toRows)
private def box27129_8_gram16_run0 : Option (Grid 12) := box27129_8_gram16_run0Rows.map Grid.ofRows
private theorem box27129_8_gram16_run0_eq : (box27129_8_gram15_left.bind (run row27129Orientation.signs 21 0x32404230321042a63241a240214042a6a0624231a290a0623210a2964296a05392619061506121606140)) = box27129_8_gram16_run0 := by decide +kernel

private theorem box27129_8_gram16_run : box27129_8_gram15_left.bind (run row27129Orientation.signs 21 0x32404230321042a63241a240214042a6a0624231a290a0623210a2964296a05392619061506121606140) = box27129_8_gram16_run0 :=
  box27129_8_gram16_run0_eq

def box27129_8_gram16 : Tree 12 := .close 21 0x32404230321042a63241a240214042a6a0624231a290a0623210a2964296a05392619061506121606140
private theorem box27129_8_gram16_checked : box27129_8_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram16_run (by decide +kernel)

private def box27129_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram15_right.bind (run row27129Orientation.signs 31 0x74525261652154a021404230321052a742a632a66394a062a29042907540934093106310a053a06290627062a29154619261906150614260216061406120))).map Grid.toRows)
private def box27129_8_gram17_run0 : Option (Grid 12) := box27129_8_gram17_run0Rows.map Grid.ofRows
private theorem box27129_8_gram17_run0_eq : (box27129_8_gram15_right.bind (run row27129Orientation.signs 31 0x74525261652154a021404230321052a742a632a66394a062a29042907540934093106310a053a06290627062a29154619261906150614260216061406120)) = box27129_8_gram17_run0 := by decide +kernel

private theorem box27129_8_gram17_run : box27129_8_gram15_right.bind (run row27129Orientation.signs 31 0x74525261652154a021404230321052a742a632a66394a062a29042907540934093106310a053a06290627062a29154619261906150614260216061406120) = box27129_8_gram17_run0 :=
  box27129_8_gram17_run0_eq

def box27129_8_gram17 : Tree 12 := .close 31 0x74525261652154a021404230321052a742a632a66394a062a29042907540934093106310a053a06290627062a29154619261906150614260216061406120
private theorem box27129_8_gram17_checked : box27129_8_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram17_run (by decide +kernel)

def box27129_8_gram15 : Tree 12 := .split 1 0xa964 0 6 (137782141837352) box27129_8_gram16 box27129_8_gram17
private theorem box27129_8_gram15_checked : box27129_8_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram15_run box27129_8_gram15_left_eq box27129_8_gram15_right_eq box27129_8_gram16_checked box27129_8_gram17_checked

private def box27129_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram14_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_8_gram18_run0 : Option (Grid 12) := box27129_8_gram18_run0Rows.map Grid.ofRows
private theorem box27129_8_gram18_run0_eq : (box27129_8_gram14_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_8_gram18_run0 := by decide +kernel

private theorem box27129_8_gram18_run : box27129_8_gram14_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_8_gram18_run0 :=
  box27129_8_gram18_run0_eq

private def box27129_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram18_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27129_8_gram18_left : Option (Grid 12) := box27129_8_gram18_leftRows.map Grid.ofRows
private theorem box27129_8_gram18_left_eq : splitChild? row27129Orientation.signs box27129_8_gram18_run0 0 0 0 6 (137782141837352) false = box27129_8_gram18_left := by decide +kernel

private def box27129_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram18_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27129_8_gram18_right : Option (Grid 12) := box27129_8_gram18_rightRows.map Grid.ofRows
private theorem box27129_8_gram18_right_eq : splitChild? row27129Orientation.signs box27129_8_gram18_run0 0 0 0 6 (137782141837352) true = box27129_8_gram18_right := by decide +kernel

private def box27129_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram18_left.bind (run row27129Orientation.signs 15 0x916091406140612090a660a4a064a0535041546050616190a09690616140))).map Grid.toRows)
private def box27129_8_gram19_run0 : Option (Grid 12) := box27129_8_gram19_run0Rows.map Grid.ofRows
private theorem box27129_8_gram19_run0_eq : (box27129_8_gram18_left.bind (run row27129Orientation.signs 15 0x916091406140612090a660a4a064a0535041546050616190a09690616140)) = box27129_8_gram19_run0 := by decide +kernel

private theorem box27129_8_gram19_run : box27129_8_gram18_left.bind (run row27129Orientation.signs 15 0x916091406140612090a660a4a064a0535041546050616190a09690616140) = box27129_8_gram19_run0 :=
  box27129_8_gram19_run0_eq

def box27129_8_gram19 : Tree 12 := .close 15 0x916091406140612090a660a4a064a0535041546050616190a09690616140
private theorem box27129_8_gram19_checked : box27129_8_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram19_run (by decide +kernel)

private def box27129_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram18_right.bind (run row27129Orientation.signs 20 0x312032a621966394a294926142319321619063406310321042969062926190614260216061406120))).map Grid.toRows)
private def box27129_8_gram20_run0 : Option (Grid 12) := box27129_8_gram20_run0Rows.map Grid.ofRows
private theorem box27129_8_gram20_run0_eq : (box27129_8_gram18_right.bind (run row27129Orientation.signs 20 0x312032a621966394a294926142319321619063406310321042969062926190614260216061406120)) = box27129_8_gram20_run0 := by decide +kernel

private theorem box27129_8_gram20_run : box27129_8_gram18_right.bind (run row27129Orientation.signs 20 0x312032a621966394a294926142319321619063406310321042969062926190614260216061406120) = box27129_8_gram20_run0 :=
  box27129_8_gram20_run0_eq

def box27129_8_gram20 : Tree 12 := .close 20 0x312032a621966394a294926142319321619063406310321042969062926190614260216061406120
private theorem box27129_8_gram20_checked : box27129_8_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram20_run (by decide +kernel)

def box27129_8_gram18 : Tree 12 := .split 1 0xa964 0 6 (137782141837352) box27129_8_gram19 box27129_8_gram20
private theorem box27129_8_gram18_checked : box27129_8_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27129_8_gram18_run box27129_8_gram18_left_eq box27129_8_gram18_right_eq box27129_8_gram19_checked box27129_8_gram20_checked

def box27129_8_gram14 : Tree 12 := .split 0 0x0 4 6 (-165531793823423) box27129_8_gram15 box27129_8_gram18
private theorem box27129_8_gram14_checked : box27129_8_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram14_run box27129_8_gram14_left_eq box27129_8_gram14_right_eq box27129_8_gram15_checked box27129_8_gram18_checked

private def box27129_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram13_right.bind (run row27129Orientation.signs 9 0x912021969062926190612160619595616120))).map Grid.toRows)
private def box27129_8_gram21_run0 : Option (Grid 12) := box27129_8_gram21_run0Rows.map Grid.ofRows
private theorem box27129_8_gram21_run0_eq : (box27129_8_gram13_right.bind (run row27129Orientation.signs 9 0x912021969062926190612160619595616120)) = box27129_8_gram21_run0 := by decide +kernel

private theorem box27129_8_gram21_run : box27129_8_gram13_right.bind (run row27129Orientation.signs 9 0x912021969062926190612160619595616120) = box27129_8_gram21_run0 :=
  box27129_8_gram21_run0_eq

def box27129_8_gram21 : Tree 12 := .close 9 0x912021969062926190612160619595616120
private theorem box27129_8_gram21_checked : box27129_8_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram21_run (by decide +kernel)

def box27129_8_gram13 : Tree 12 := .split 12 0x619595616195956161959561619595616195956161959561 0 6 (160892363325204) box27129_8_gram14 box27129_8_gram21
private theorem box27129_8_gram13_checked : box27129_8_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_8_gram13_run box27129_8_gram13_left_eq box27129_8_gram13_right_eq box27129_8_gram14_checked box27129_8_gram21_checked

private def box27129_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram12_right.bind (run row27129Orientation.signs 9 0x5210619595a37062504197a6549676a4a964))).map Grid.toRows)
private def box27129_8_gram22_run0 : Option (Grid 12) := box27129_8_gram22_run0Rows.map Grid.ofRows
private theorem box27129_8_gram22_run0_eq : (box27129_8_gram12_right.bind (run row27129Orientation.signs 9 0x5210619595a37062504197a6549676a4a964)) = box27129_8_gram22_run0 := by decide +kernel

private theorem box27129_8_gram22_run : box27129_8_gram12_right.bind (run row27129Orientation.signs 9 0x5210619595a37062504197a6549676a4a964) = box27129_8_gram22_run0 :=
  box27129_8_gram22_run0_eq

private def box27129_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram22_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27129_8_gram22_left : Option (Grid 12) := box27129_8_gram22_leftRows.map Grid.ofRows
private theorem box27129_8_gram22_left_eq : splitChild? row27129Orientation.signs box27129_8_gram22_run0 0 0 0 6 (160892363325204) false = box27129_8_gram22_left := by decide +kernel

private def box27129_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_8_gram22_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27129_8_gram22_right : Option (Grid 12) := box27129_8_gram22_rightRows.map Grid.ofRows
private theorem box27129_8_gram22_right_eq : splitChild? row27129Orientation.signs box27129_8_gram22_run0 0 0 0 6 (160892363325204) true = box27129_8_gram22_right := by decide +kernel

private def box27129_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram22_left.bind (run row27129Orientation.signs 15 0x7642423142703270746021607620612060a7a09690749764607270627640))).map Grid.toRows)
private def box27129_8_gram23_run0 : Option (Grid 12) := box27129_8_gram23_run0Rows.map Grid.ofRows
private theorem box27129_8_gram23_run0_eq : (box27129_8_gram22_left.bind (run row27129Orientation.signs 15 0x7642423142703270746021607620612060a7a09690749764607270627640)) = box27129_8_gram23_run0 := by decide +kernel

private theorem box27129_8_gram23_run : box27129_8_gram22_left.bind (run row27129Orientation.signs 15 0x7642423142703270746021607620612060a7a09690749764607270627640) = box27129_8_gram23_run0 :=
  box27129_8_gram23_run0_eq

def box27129_8_gram23 : Tree 12 := .close 15 0x7642423142703270746021607620612060a7a09690749764607270627640
private theorem box27129_8_gram23_checked : box27129_8_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27129_8_gram23_run (by decide +kernel)

private def box27129_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_8_gram22_right.bind (run row27129Orientation.signs 23 0x31202196926532656354637265919561526121607340612052103210219661959265706295615261216063406120))).map Grid.toRows)
private def box27129_8_gram24_run0 : Option (Grid 12) := box27129_8_gram24_run0Rows.map Grid.ofRows
private theorem box27129_8_gram24_run0_eq : (box27129_8_gram22_right.bind (run row27129Orientation.signs 23 0x31202196926532656354637265919561526121607340612052103210219661959265706295615261216063406120)) = box27129_8_gram24_run0 := by decide +kernel

private theorem box27129_8_gram24_run : box27129_8_gram22_right.bind (run row27129Orientation.signs 23 0x31202196926532656354637265919561526121607340612052103210219661959265706295615261216063406120) = box27129_8_gram24_run0 :=
  box27129_8_gram24_run0_eq

def box27129_8_gram24 : Tree 12 := .close 23 0x31202196926532656354637265919561526121607340612052103210219661959265706295615261216063406120
private theorem box27129_8_gram24_checked : box27129_8_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_8_gram24_run (by decide +kernel)

def box27129_8_gram22 : Tree 12 := .split 9 0x5210619595a37062504197a6549676a4a964 0 6 (160892363325204) box27129_8_gram23 box27129_8_gram24
private theorem box27129_8_gram22_checked : box27129_8_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_8_gram22_run box27129_8_gram22_left_eq box27129_8_gram22_right_eq box27129_8_gram23_checked box27129_8_gram24_checked

def box27129_8_gram12 : Tree 12 := .split 11 0x61959561619595616195956161959561619595616120 4 6 (-123950781345937) box27129_8_gram13 box27129_8_gram22
private theorem box27129_8_gram12_checked : box27129_8_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_8_gram12_run box27129_8_gram12_left_eq box27129_8_gram12_right_eq box27129_8_gram13_checked box27129_8_gram22_checked

def box27129_8_gram0 : Tree 12 := .split 13 0x3210213032102130321061b56495b19554a350a3a153a0439041 0 6 (114671920349500) box27129_8_gram1 box27129_8_gram12
private theorem box27129_8_gram0_checked : box27129_8_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_8_start = true :=
  Tree.checkToFrom_split_eq box27129_8_gram0_run box27129_8_gram0_left_eq box27129_8_gram0_right_eq box27129_8_gram1_checked box27129_8_gram12_checked

def box27129_8 : CoherenceTree 12 := .box box27129_8_gram0

theorem box27129_8_checked : box27129_8.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27129_8_gram0)
    box27129_8_start_eq box27129_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
