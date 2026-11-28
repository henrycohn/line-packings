module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_13_gram207_run : box19941_13_gram155_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram155_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram155_right

private def box19941_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_right 0 0 3 11 (-67047317874558) false).map Grid.toRows)
private def box19941_13_gram207_left : Option (Grid 12) := box19941_13_gram207_leftRows.map Grid.ofRows
private theorem box19941_13_gram207_left_eq : splitChild? row19941Orientation.signs box19941_13_gram155_right 0 0 3 11 (-67047317874558) false = box19941_13_gram207_left := by decide +kernel

private def box19941_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_right 0 0 3 11 (-67047317874558) true).map Grid.toRows)
private def box19941_13_gram207_right : Option (Grid 12) := box19941_13_gram207_rightRows.map Grid.ofRows
private theorem box19941_13_gram207_right_eq : splitChild? row19941Orientation.signs box19941_13_gram155_right 0 0 3 11 (-67047317874558) true = box19941_13_gram207_right := by decide +kernel

private theorem box19941_13_gram208_run : box19941_13_gram207_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram207_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram207_left

private def box19941_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram207_left 0 0 4 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram208_left : Option (Grid 12) := box19941_13_gram208_leftRows.map Grid.ofRows
private theorem box19941_13_gram208_left_eq : splitChild? row19941Orientation.signs box19941_13_gram207_left 0 0 4 11 (159931728949547) false = box19941_13_gram208_left := by decide +kernel

private def box19941_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram207_left 0 0 4 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram208_right : Option (Grid 12) := box19941_13_gram208_rightRows.map Grid.ofRows
private theorem box19941_13_gram208_right_eq : splitChild? row19941Orientation.signs box19941_13_gram207_left 0 0 4 11 (159931728949547) true = box19941_13_gram208_right := by decide +kernel

private theorem box19941_13_gram209_run : box19941_13_gram208_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram208_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram208_left

private def box19941_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram208_left 0 0 1 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram209_left : Option (Grid 12) := box19941_13_gram209_leftRows.map Grid.ofRows
private theorem box19941_13_gram209_left_eq : splitChild? row19941Orientation.signs box19941_13_gram208_left 0 0 1 11 (67047317874557) false = box19941_13_gram209_left := by decide +kernel

private def box19941_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram208_left 0 0 1 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram209_right : Option (Grid 12) := box19941_13_gram209_rightRows.map Grid.ofRows
private theorem box19941_13_gram209_right_eq : splitChild? row19941Orientation.signs box19941_13_gram208_left 0 0 1 11 (67047317874557) true = box19941_13_gram209_right := by decide +kernel

private theorem box19941_13_gram210_run : box19941_13_gram209_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram209_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram209_left

private def box19941_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram209_left 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram210_left : Option (Grid 12) := box19941_13_gram210_leftRows.map Grid.ofRows
private theorem box19941_13_gram210_left_eq : splitChild? row19941Orientation.signs box19941_13_gram209_left 0 0 1 11 (43826215105809) false = box19941_13_gram210_left := by decide +kernel

private def box19941_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram209_left 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram210_right : Option (Grid 12) := box19941_13_gram210_rightRows.map Grid.ofRows
private theorem box19941_13_gram210_right_eq : splitChild? row19941Orientation.signs box19941_13_gram209_left 0 0 1 11 (43826215105809) true = box19941_13_gram210_right := by decide +kernel

private def box19941_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram210_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031))).map Grid.toRows)
private def box19941_13_gram211_run0 : Option (Grid 12) := box19941_13_gram211_run0Rows.map Grid.ofRows
private theorem box19941_13_gram211_run0_eq : (box19941_13_gram210_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031)) = box19941_13_gram211_run0 := by decide +kernel

private theorem box19941_13_gram211_run : box19941_13_gram210_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031) = box19941_13_gram211_run0 :=
  box19941_13_gram211_run0_eq

def box19941_13_gram211 : Tree 12 := .close 5 0x10b3b052b253b231b031
private theorem box19941_13_gram211_checked : box19941_13_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram211_run (by decide +kernel)

private def box19941_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram210_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_13_gram212_run0 : Option (Grid 12) := box19941_13_gram212_run0Rows.map Grid.ofRows
private theorem box19941_13_gram212_run0_eq : (box19941_13_gram210_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_13_gram212_run0 := by decide +kernel

private theorem box19941_13_gram212_run : box19941_13_gram210_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_13_gram212_run0 :=
  box19941_13_gram212_run0_eq

private def box19941_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram212_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram212_left : Option (Grid 12) := box19941_13_gram212_leftRows.map Grid.ofRows
private theorem box19941_13_gram212_left_eq : splitChild? row19941Orientation.signs box19941_13_gram212_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram212_left := by decide +kernel

private def box19941_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram212_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram212_right : Option (Grid 12) := box19941_13_gram212_rightRows.map Grid.ofRows
private theorem box19941_13_gram212_right_eq : splitChild? row19941Orientation.signs box19941_13_gram212_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram212_right := by decide +kernel

private theorem box19941_13_gram213_run : box19941_13_gram212_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram212_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram212_left

private def box19941_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram212_left 0 0 4 11 (136710626180799) false).map Grid.toRows)
private def box19941_13_gram213_left : Option (Grid 12) := box19941_13_gram213_leftRows.map Grid.ofRows
private theorem box19941_13_gram213_left_eq : splitChild? row19941Orientation.signs box19941_13_gram212_left 0 0 4 11 (136710626180799) false = box19941_13_gram213_left := by decide +kernel

private def box19941_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram212_left 0 0 4 11 (136710626180799) true).map Grid.toRows)
private def box19941_13_gram213_right : Option (Grid 12) := box19941_13_gram213_rightRows.map Grid.ofRows
private theorem box19941_13_gram213_right_eq : splitChild? row19941Orientation.signs box19941_13_gram212_left 0 0 4 11 (136710626180799) true = box19941_13_gram213_right := by decide +kernel

private def box19941_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram213_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_13_gram214_run0 : Option (Grid 12) := box19941_13_gram214_run0Rows.map Grid.ofRows
private theorem box19941_13_gram214_run0_eq : (box19941_13_gram213_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_13_gram214_run0 := by decide +kernel

private theorem box19941_13_gram214_run : box19941_13_gram213_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_13_gram214_run0 :=
  box19941_13_gram214_run0_eq

def box19941_13_gram214 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_13_gram214_checked : box19941_13_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram214_run (by decide +kernel)

private def box19941_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram213_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_13_gram215_run0 : Option (Grid 12) := box19941_13_gram215_run0Rows.map Grid.ofRows
private theorem box19941_13_gram215_run0_eq : (box19941_13_gram213_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_13_gram215_run0 := by decide +kernel

private theorem box19941_13_gram215_run : box19941_13_gram213_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_13_gram215_run0 :=
  box19941_13_gram215_run0_eq

def box19941_13_gram215 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_13_gram215_checked : box19941_13_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram215_run (by decide +kernel)

def box19941_13_gram213 : Tree 12 := .split 0 0x0 4 11 (136710626180799) box19941_13_gram214 box19941_13_gram215
private theorem box19941_13_gram213_checked : box19941_13_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram213_run box19941_13_gram213_left_eq box19941_13_gram213_right_eq box19941_13_gram214_checked box19941_13_gram215_checked

private def box19941_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram212_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram216_run0 : Option (Grid 12) := box19941_13_gram216_run0Rows.map Grid.ofRows
private theorem box19941_13_gram216_run0_eq : (box19941_13_gram212_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram216_run0 := by decide +kernel

private theorem box19941_13_gram216_run : box19941_13_gram212_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram216_run0 :=
  box19941_13_gram216_run0_eq

def box19941_13_gram216 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram216_checked : box19941_13_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram212_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram216_run (by decide +kernel)

def box19941_13_gram212 : Tree 12 := .split 1 0xb051 3 11 (-90268420643306) box19941_13_gram213 box19941_13_gram216
private theorem box19941_13_gram212_checked : box19941_13_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram212_run box19941_13_gram212_left_eq box19941_13_gram212_right_eq box19941_13_gram213_checked box19941_13_gram216_checked

def box19941_13_gram210 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram211 box19941_13_gram212
private theorem box19941_13_gram210_checked : box19941_13_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram210_run box19941_13_gram210_left_eq box19941_13_gram210_right_eq box19941_13_gram211_checked box19941_13_gram212_checked

private def box19941_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram209_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_13_gram217_run0 : Option (Grid 12) := box19941_13_gram217_run0Rows.map Grid.ofRows
private theorem box19941_13_gram217_run0_eq : (box19941_13_gram209_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_13_gram217_run0 := by decide +kernel

private theorem box19941_13_gram217_run : box19941_13_gram209_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_13_gram217_run0 :=
  box19941_13_gram217_run0_eq

private def box19941_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram217_run0 0 0 1 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram217_left : Option (Grid 12) := box19941_13_gram217_leftRows.map Grid.ofRows
private theorem box19941_13_gram217_left_eq : splitChild? row19941Orientation.signs box19941_13_gram217_run0 0 0 1 11 (90268420643304) false = box19941_13_gram217_left := by decide +kernel

private def box19941_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram217_run0 0 0 1 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram217_right : Option (Grid 12) := box19941_13_gram217_rightRows.map Grid.ofRows
private theorem box19941_13_gram217_right_eq : splitChild? row19941Orientation.signs box19941_13_gram217_run0 0 0 1 11 (90268420643304) true = box19941_13_gram217_right := by decide +kernel

private def box19941_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram217_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_13_gram218_run0 : Option (Grid 12) := box19941_13_gram218_run0Rows.map Grid.ofRows
private theorem box19941_13_gram218_run0_eq : (box19941_13_gram217_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_13_gram218_run0 := by decide +kernel

private theorem box19941_13_gram218_run : box19941_13_gram217_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_13_gram218_run0 :=
  box19941_13_gram218_run0_eq

private def box19941_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram218_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram218_left : Option (Grid 12) := box19941_13_gram218_leftRows.map Grid.ofRows
private theorem box19941_13_gram218_left_eq : splitChild? row19941Orientation.signs box19941_13_gram218_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram218_left := by decide +kernel

private def box19941_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram218_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram218_right : Option (Grid 12) := box19941_13_gram218_rightRows.map Grid.ofRows
private theorem box19941_13_gram218_right_eq : splitChild? row19941Orientation.signs box19941_13_gram218_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram218_right := by decide +kernel

private def box19941_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram218_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_13_gram219_run0 : Option (Grid 12) := box19941_13_gram219_run0Rows.map Grid.ofRows
private theorem box19941_13_gram219_run0_eq : (box19941_13_gram218_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_13_gram219_run0 := by decide +kernel

private theorem box19941_13_gram219_run : box19941_13_gram218_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_13_gram219_run0 :=
  box19941_13_gram219_run0_eq

def box19941_13_gram219 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_13_gram219_checked : box19941_13_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram219_run (by decide +kernel)

private def box19941_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram218_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_13_gram220_run0 : Option (Grid 12) := box19941_13_gram220_run0Rows.map Grid.ofRows
private theorem box19941_13_gram220_run0_eq : (box19941_13_gram218_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_13_gram220_run0 := by decide +kernel

private theorem box19941_13_gram220_run : box19941_13_gram218_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_13_gram220_run0 :=
  box19941_13_gram220_run0_eq

def box19941_13_gram220 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_13_gram220_checked : box19941_13_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram220_run (by decide +kernel)

def box19941_13_gram218 : Tree 12 := .split 1 0xa1b4 3 11 (-90268420643306) box19941_13_gram219 box19941_13_gram220
private theorem box19941_13_gram218_checked : box19941_13_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram218_run box19941_13_gram218_left_eq box19941_13_gram218_right_eq box19941_13_gram219_checked box19941_13_gram220_checked

private def box19941_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram217_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251))).map Grid.toRows)
private def box19941_13_gram221_run0 : Option (Grid 12) := box19941_13_gram221_run0Rows.map Grid.ofRows
private theorem box19941_13_gram221_run0_eq : (box19941_13_gram217_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251)) = box19941_13_gram221_run0 := by decide +kernel

private theorem box19941_13_gram221_run : box19941_13_gram217_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251) = box19941_13_gram221_run0 :=
  box19941_13_gram221_run0_eq

private def box19941_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram221_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram221_left : Option (Grid 12) := box19941_13_gram221_leftRows.map Grid.ofRows
private theorem box19941_13_gram221_left_eq : splitChild? row19941Orientation.signs box19941_13_gram221_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram221_left := by decide +kernel

private def box19941_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram221_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram221_right : Option (Grid 12) := box19941_13_gram221_rightRows.map Grid.ofRows
private theorem box19941_13_gram221_right_eq : splitChild? row19941Orientation.signs box19941_13_gram221_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram221_right := by decide +kernel

private def box19941_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram221_left.bind (run row19941Orientation.signs 8 0xb47171bab7a474b1b74174ba71bab731))).map Grid.toRows)
private def box19941_13_gram222_run0 : Option (Grid 12) := box19941_13_gram222_run0Rows.map Grid.ofRows
private theorem box19941_13_gram222_run0_eq : (box19941_13_gram221_left.bind (run row19941Orientation.signs 8 0xb47171bab7a474b1b74174ba71bab731)) = box19941_13_gram222_run0 := by decide +kernel

private theorem box19941_13_gram222_run : box19941_13_gram221_left.bind (run row19941Orientation.signs 8 0xb47171bab7a474b1b74174ba71bab731) = box19941_13_gram222_run0 :=
  box19941_13_gram222_run0_eq

def box19941_13_gram222 : Tree 12 := .close 8 0xb47171bab7a474b1b74174ba71bab731
private theorem box19941_13_gram222_checked : box19941_13_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram221_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram222_run (by decide +kernel)

private def box19941_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram221_right.bind (run row19941Orientation.signs 22 0xb3a7a365a5b353626532b721a321723021306320321021b5b253536260526532a2b150212130321021b5b253))).map Grid.toRows)
private def box19941_13_gram223_run0 : Option (Grid 12) := box19941_13_gram223_run0Rows.map Grid.ofRows
private theorem box19941_13_gram223_run0_eq : (box19941_13_gram221_right.bind (run row19941Orientation.signs 22 0xb3a7a365a5b353626532b721a321723021306320321021b5b253536260526532a2b150212130321021b5b253)) = box19941_13_gram223_run0 := by decide +kernel

private theorem box19941_13_gram223_run : box19941_13_gram221_right.bind (run row19941Orientation.signs 22 0xb3a7a365a5b353626532b721a321723021306320321021b5b253536260526532a2b150212130321021b5b253) = box19941_13_gram223_run0 :=
  box19941_13_gram223_run0_eq

def box19941_13_gram223 : Tree 12 := .close 22 0xb3a7a365a5b353626532b721a321723021306320321021b5b253536260526532a2b150212130321021b5b253
private theorem box19941_13_gram223_checked : box19941_13_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram223_run (by decide +kernel)

def box19941_13_gram221 : Tree 12 := .split 3 0xa2b5a5b1b251 3 11 (-90268420643306) box19941_13_gram222 box19941_13_gram223
private theorem box19941_13_gram221_checked : box19941_13_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram217_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram221_run box19941_13_gram221_left_eq box19941_13_gram221_right_eq box19941_13_gram222_checked box19941_13_gram223_checked

def box19941_13_gram217 : Tree 12 := .split 1 0xa1b4 1 11 (90268420643304) box19941_13_gram218 box19941_13_gram221
private theorem box19941_13_gram217_checked : box19941_13_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram209_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram217_run box19941_13_gram217_left_eq box19941_13_gram217_right_eq box19941_13_gram218_checked box19941_13_gram221_checked

def box19941_13_gram209 : Tree 12 := .split 0 0x0 1 11 (67047317874557) box19941_13_gram210 box19941_13_gram217
private theorem box19941_13_gram209_checked : box19941_13_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram209_run box19941_13_gram209_left_eq box19941_13_gram209_right_eq box19941_13_gram210_checked box19941_13_gram217_checked

private def box19941_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram208_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4))).map Grid.toRows)
private def box19941_13_gram224_run0 : Option (Grid 12) := box19941_13_gram224_run0Rows.map Grid.ofRows
private theorem box19941_13_gram224_run0_eq : (box19941_13_gram208_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4)) = box19941_13_gram224_run0 := by decide +kernel

private theorem box19941_13_gram224_run : box19941_13_gram208_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4) = box19941_13_gram224_run0 :=
  box19941_13_gram224_run0_eq

private def box19941_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram224_run0 0 0 1 11 (70527206282840) false).map Grid.toRows)
private def box19941_13_gram224_left : Option (Grid 12) := box19941_13_gram224_leftRows.map Grid.ofRows
private theorem box19941_13_gram224_left_eq : splitChild? row19941Orientation.signs box19941_13_gram224_run0 0 0 1 11 (70527206282840) false = box19941_13_gram224_left := by decide +kernel

private def box19941_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram224_run0 0 0 1 11 (70527206282840) true).map Grid.toRows)
private def box19941_13_gram224_right : Option (Grid 12) := box19941_13_gram224_rightRows.map Grid.ofRows
private theorem box19941_13_gram224_right_eq : splitChild? row19941Orientation.signs box19941_13_gram224_run0 0 0 1 11 (70527206282840) true = box19941_13_gram224_right := by decide +kernel

private def box19941_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram224_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_13_gram225_run0 : Option (Grid 12) := box19941_13_gram225_run0Rows.map Grid.ofRows
private theorem box19941_13_gram225_run0_eq : (box19941_13_gram224_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_13_gram225_run0 := by decide +kernel

private theorem box19941_13_gram225_run : box19941_13_gram224_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_13_gram225_run0 :=
  box19941_13_gram225_run0_eq

private def box19941_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram225_run0 0 0 4 11 (183152831718295) false).map Grid.toRows)
private def box19941_13_gram225_left : Option (Grid 12) := box19941_13_gram225_leftRows.map Grid.ofRows
private theorem box19941_13_gram225_left_eq : splitChild? row19941Orientation.signs box19941_13_gram225_run0 0 0 4 11 (183152831718295) false = box19941_13_gram225_left := by decide +kernel

private def box19941_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram225_run0 0 0 4 11 (183152831718295) true).map Grid.toRows)
private def box19941_13_gram225_right : Option (Grid 12) := box19941_13_gram225_rightRows.map Grid.ofRows
private theorem box19941_13_gram225_right_eq : splitChild? row19941Orientation.signs box19941_13_gram225_run0 0 0 4 11 (183152831718295) true = box19941_13_gram225_right := by decide +kernel

private def box19941_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram225_left.bind (run row19941Orientation.signs 12 0x10b3b07370b1b041b17575b4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_13_gram226_run0 : Option (Grid 12) := box19941_13_gram226_run0Rows.map Grid.ofRows
private theorem box19941_13_gram226_run0_eq : (box19941_13_gram225_left.bind (run row19941Orientation.signs 12 0x10b3b07370b1b041b17575b4745175ba74bab7a1a5b4a1b4)) = box19941_13_gram226_run0 := by decide +kernel

private theorem box19941_13_gram226_run : box19941_13_gram225_left.bind (run row19941Orientation.signs 12 0x10b3b07370b1b041b17575b4745175ba74bab7a1a5b4a1b4) = box19941_13_gram226_run0 :=
  box19941_13_gram226_run0_eq

def box19941_13_gram226 : Tree 12 := .close 12 0x10b3b07370b1b041b17575b4745175ba74bab7a1a5b4a1b4
private theorem box19941_13_gram226_checked : box19941_13_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram226_run (by decide +kernel)

private def box19941_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram225_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_13_gram227_run0 : Option (Grid 12) := box19941_13_gram227_run0Rows.map Grid.ofRows
private theorem box19941_13_gram227_run0_eq : (box19941_13_gram225_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_13_gram227_run0 := by decide +kernel

private theorem box19941_13_gram227_run : box19941_13_gram225_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_13_gram227_run0 :=
  box19941_13_gram227_run0_eq

def box19941_13_gram227 : Tree 12 := .close 1 0xb084
private theorem box19941_13_gram227_checked : box19941_13_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram227_run (by decide +kernel)

def box19941_13_gram225 : Tree 12 := .split 1 0x54b1 4 11 (183152831718295) box19941_13_gram226 box19941_13_gram227
private theorem box19941_13_gram225_checked : box19941_13_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram225_run box19941_13_gram225_left_eq box19941_13_gram225_right_eq box19941_13_gram226_checked box19941_13_gram227_checked

private def box19941_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram224_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_13_gram228_run0 : Option (Grid 12) := box19941_13_gram228_run0Rows.map Grid.ofRows
private theorem box19941_13_gram228_run0_eq : (box19941_13_gram224_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_13_gram228_run0 := by decide +kernel

private theorem box19941_13_gram228_run : box19941_13_gram224_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_13_gram228_run0 :=
  box19941_13_gram228_run0_eq

private def box19941_13_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram228_run0 0 0 4 11 (183152831718295) false).map Grid.toRows)
private def box19941_13_gram228_left : Option (Grid 12) := box19941_13_gram228_leftRows.map Grid.ofRows
private theorem box19941_13_gram228_left_eq : splitChild? row19941Orientation.signs box19941_13_gram228_run0 0 0 4 11 (183152831718295) false = box19941_13_gram228_left := by decide +kernel

private def box19941_13_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram228_run0 0 0 4 11 (183152831718295) true).map Grid.toRows)
private def box19941_13_gram228_right : Option (Grid 12) := box19941_13_gram228_rightRows.map Grid.ofRows
private theorem box19941_13_gram228_right_eq : splitChild? row19941Orientation.signs box19941_13_gram228_run0 0 0 4 11 (183152831718295) true = box19941_13_gram228_right := by decide +kernel

private def box19941_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram228_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_13_gram229_run0 : Option (Grid 12) := box19941_13_gram229_run0Rows.map Grid.ofRows
private theorem box19941_13_gram229_run0_eq : (box19941_13_gram228_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_13_gram229_run0 := by decide +kernel

private theorem box19941_13_gram229_run : box19941_13_gram228_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_13_gram229_run0 :=
  box19941_13_gram229_run0_eq

private def box19941_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram229_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram229_left : Option (Grid 12) := box19941_13_gram229_leftRows.map Grid.ofRows
private theorem box19941_13_gram229_left_eq : splitChild? row19941Orientation.signs box19941_13_gram229_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram229_left := by decide +kernel

private def box19941_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram229_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram229_right : Option (Grid 12) := box19941_13_gram229_rightRows.map Grid.ofRows
private theorem box19941_13_gram229_right_eq : splitChild? row19941Orientation.signs box19941_13_gram229_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram229_right := by decide +kernel

private def box19941_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram229_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731))).map Grid.toRows)
private def box19941_13_gram230_run0 : Option (Grid 12) := box19941_13_gram230_run0Rows.map Grid.ofRows
private theorem box19941_13_gram230_run0_eq : (box19941_13_gram229_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731)) = box19941_13_gram230_run0 := by decide +kernel

private theorem box19941_13_gram230_run : box19941_13_gram229_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731) = box19941_13_gram230_run0 :=
  box19941_13_gram230_run0_eq

def box19941_13_gram230 : Tree 12 := .close 6 0xa1b7b7a4b7a1b74174bab731
private theorem box19941_13_gram230_checked : box19941_13_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram229_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram230_run (by decide +kernel)

private def box19941_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram229_right.bind (run row19941Orientation.signs 19 0xb97393b2b7a19371b7419741321074ba71ba21b592b3b25353626532b7212130321021b5b253))).map Grid.toRows)
private def box19941_13_gram231_run0 : Option (Grid 12) := box19941_13_gram231_run0Rows.map Grid.ofRows
private theorem box19941_13_gram231_run0_eq : (box19941_13_gram229_right.bind (run row19941Orientation.signs 19 0xb97393b2b7a19371b7419741321074ba71ba21b592b3b25353626532b7212130321021b5b253)) = box19941_13_gram231_run0 := by decide +kernel

private theorem box19941_13_gram231_run : box19941_13_gram229_right.bind (run row19941Orientation.signs 19 0xb97393b2b7a19371b7419741321074ba71ba21b592b3b25353626532b7212130321021b5b253) = box19941_13_gram231_run0 :=
  box19941_13_gram231_run0_eq

def box19941_13_gram231 : Tree 12 := .close 19 0xb97393b2b7a19371b7419741321074ba71ba21b592b3b25353626532b7212130321021b5b253
private theorem box19941_13_gram231_checked : box19941_13_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram231_run (by decide +kernel)

def box19941_13_gram229 : Tree 12 := .split 2 0xa1b491b4 3 11 (-90268420643306) box19941_13_gram230 box19941_13_gram231
private theorem box19941_13_gram229_checked : box19941_13_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram229_run box19941_13_gram229_left_eq box19941_13_gram229_right_eq box19941_13_gram230_checked box19941_13_gram231_checked

private def box19941_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram228_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_13_gram232_run0 : Option (Grid 12) := box19941_13_gram232_run0Rows.map Grid.ofRows
private theorem box19941_13_gram232_run0_eq : (box19941_13_gram228_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_13_gram232_run0 := by decide +kernel

private theorem box19941_13_gram232_run : box19941_13_gram228_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_13_gram232_run0 :=
  box19941_13_gram232_run0_eq

def box19941_13_gram232 : Tree 12 := .close 1 0xb084
private theorem box19941_13_gram232_checked : box19941_13_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram232_run (by decide +kernel)

def box19941_13_gram228 : Tree 12 := .split 1 0xb251 4 11 (183152831718295) box19941_13_gram229 box19941_13_gram232
private theorem box19941_13_gram228_checked : box19941_13_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram228_run box19941_13_gram228_left_eq box19941_13_gram228_right_eq box19941_13_gram229_checked box19941_13_gram232_checked

def box19941_13_gram224 : Tree 12 := .split 2 0xb9a4b1a4 1 11 (70527206282840) box19941_13_gram225 box19941_13_gram228
private theorem box19941_13_gram224_checked : box19941_13_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram224_run box19941_13_gram224_left_eq box19941_13_gram224_right_eq box19941_13_gram225_checked box19941_13_gram228_checked

def box19941_13_gram208 : Tree 12 := .split 0 0x0 4 11 (159931728949547) box19941_13_gram209 box19941_13_gram224
private theorem box19941_13_gram208_checked : box19941_13_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram208_run box19941_13_gram208_left_eq box19941_13_gram208_right_eq box19941_13_gram209_checked box19941_13_gram224_checked

private def box19941_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram207_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_13_gram233_run0 : Option (Grid 12) := box19941_13_gram233_run0Rows.map Grid.ofRows
private theorem box19941_13_gram233_run0_eq : (box19941_13_gram207_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_13_gram233_run0 := by decide +kernel

private theorem box19941_13_gram233_run : box19941_13_gram207_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_13_gram233_run0 :=
  box19941_13_gram233_run0_eq

def box19941_13_gram233 : Tree 12 := .close 2 0xb253b231
private theorem box19941_13_gram233_checked : box19941_13_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram207_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram233_run (by decide +kernel)

def box19941_13_gram207 : Tree 12 := .split 0 0x0 3 11 (-67047317874558) box19941_13_gram208 box19941_13_gram233
theorem box19941_13_gram207_checked : box19941_13_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram207_run box19941_13_gram207_left_eq box19941_13_gram207_right_eq box19941_13_gram208_checked box19941_13_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
