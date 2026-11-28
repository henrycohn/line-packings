module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_6_gram210_run0 : Option (Grid 12) := box27034_6_gram210_run0Rows.map Grid.ofRows
private theorem box27034_6_gram210_run0_eq : (box27034_6_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_6_gram210_run0 := by decide +kernel

private theorem box27034_6_gram210_run : box27034_6_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_6_gram210_run0 :=
  box27034_6_gram210_run0_eq

private def box27034_6_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_run0 0 0 0 11 (64470224410968) false).map Grid.toRows)
private def box27034_6_gram210_left : Option (Grid 12) := box27034_6_gram210_leftRows.map Grid.ofRows
private theorem box27034_6_gram210_left_eq : splitChild? row27034Orientation.signs box27034_6_gram210_run0 0 0 0 11 (64470224410968) false = box27034_6_gram210_left := by decide +kernel

private def box27034_6_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_run0 0 0 0 11 (64470224410968) true).map Grid.toRows)
private def box27034_6_gram210_right : Option (Grid 12) := box27034_6_gram210_rightRows.map Grid.ofRows
private theorem box27034_6_gram210_right_eq : splitChild? row27034Orientation.signs box27034_6_gram210_run0 0 0 0 11 (64470224410968) true = box27034_6_gram210_right := by decide +kernel

private theorem box27034_6_gram211_run : box27034_6_gram210_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram210_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram210_left

private def box27034_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_left 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram211_left : Option (Grid 12) := box27034_6_gram211_leftRows.map Grid.ofRows
private theorem box27034_6_gram211_left_eq : splitChild? row27034Orientation.signs box27034_6_gram210_left 0 0 0 6 (159796477886776) false = box27034_6_gram211_left := by decide +kernel

private def box27034_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_left 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram211_right : Option (Grid 12) := box27034_6_gram211_rightRows.map Grid.ofRows
private theorem box27034_6_gram211_right_eq : splitChild? row27034Orientation.signs box27034_6_gram210_left 0 0 0 6 (159796477886776) true = box27034_6_gram211_right := by decide +kernel

private theorem box27034_6_gram212_run : box27034_6_gram211_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram211_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram211_left

private def box27034_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram211_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram212_left : Option (Grid 12) := box27034_6_gram212_leftRows.map Grid.ofRows
private theorem box27034_6_gram212_left_eq : splitChild? row27034Orientation.signs box27034_6_gram211_left 0 0 4 6 (-159796477886777) false = box27034_6_gram212_left := by decide +kernel

private def box27034_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram211_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram212_right : Option (Grid 12) := box27034_6_gram212_rightRows.map Grid.ofRows
private theorem box27034_6_gram212_right_eq : splitChild? row27034Orientation.signs box27034_6_gram211_left 0 0 4 6 (-159796477886777) true = box27034_6_gram212_right := by decide +kernel

private def box27034_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram212_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_6_gram213_run0 : Option (Grid 12) := box27034_6_gram213_run0Rows.map Grid.ofRows
private theorem box27034_6_gram213_run0_eq : (box27034_6_gram212_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_6_gram213_run0 := by decide +kernel

private theorem box27034_6_gram213_run : box27034_6_gram212_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_6_gram213_run0 :=
  box27034_6_gram213_run0_eq

private def box27034_6_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram213_run0 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram213_left : Option (Grid 12) := box27034_6_gram213_leftRows.map Grid.ofRows
private theorem box27034_6_gram213_left_eq : splitChild? row27034Orientation.signs box27034_6_gram213_run0 0 0 0 11 (40819606064955) false = box27034_6_gram213_left := by decide +kernel

private def box27034_6_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram213_run0 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram213_right : Option (Grid 12) := box27034_6_gram213_rightRows.map Grid.ofRows
private theorem box27034_6_gram213_right_eq : splitChild? row27034Orientation.signs box27034_6_gram213_run0 0 0 0 11 (40819606064955) true = box27034_6_gram213_right := by decide +kernel

private def box27034_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram213_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram214_run0 : Option (Grid 12) := box27034_6_gram214_run0Rows.map Grid.ofRows
private theorem box27034_6_gram214_run0_eq : (box27034_6_gram213_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram214_run0 := by decide +kernel

private theorem box27034_6_gram214_run : box27034_6_gram213_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram214_run0 :=
  box27034_6_gram214_run0_eq

private def box27034_6_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram214_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram214_left : Option (Grid 12) := box27034_6_gram214_leftRows.map Grid.ofRows
private theorem box27034_6_gram214_left_eq : splitChild? row27034Orientation.signs box27034_6_gram214_run0 0 0 0 6 (136507749586643) false = box27034_6_gram214_left := by decide +kernel

private def box27034_6_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram214_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram214_right : Option (Grid 12) := box27034_6_gram214_rightRows.map Grid.ofRows
private theorem box27034_6_gram214_right_eq : splitChild? row27034Orientation.signs box27034_6_gram214_run0 0 0 0 6 (136507749586643) true = box27034_6_gram214_right := by decide +kernel

private def box27034_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram214_left.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_6_gram215_run0 : Option (Grid 12) := box27034_6_gram215_run0Rows.map Grid.ofRows
private theorem box27034_6_gram215_run0_eq : (box27034_6_gram214_left.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_6_gram215_run0 := by decide +kernel

private theorem box27034_6_gram215_run : box27034_6_gram214_left.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_6_gram215_run0 :=
  box27034_6_gram215_run0_eq

private def box27034_6_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram215_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram215_left : Option (Grid 12) := box27034_6_gram215_leftRows.map Grid.ofRows
private theorem box27034_6_gram215_left_eq : splitChild? row27034Orientation.signs box27034_6_gram215_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram215_left := by decide +kernel

private def box27034_6_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram215_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram215_right : Option (Grid 12) := box27034_6_gram215_rightRows.map Grid.ofRows
private theorem box27034_6_gram215_right_eq : splitChild? row27034Orientation.signs box27034_6_gram215_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram215_right := by decide +kernel

private def box27034_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram215_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460))).map Grid.toRows)
private def box27034_6_gram216_run0 : Option (Grid 12) := box27034_6_gram216_run0Rows.map Grid.ofRows
private theorem box27034_6_gram216_run0_eq : (box27034_6_gram215_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460)) = box27034_6_gram216_run0 := by decide +kernel

private theorem box27034_6_gram216_run : box27034_6_gram215_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460) = box27034_6_gram216_run0 :=
  box27034_6_gram216_run0_eq

def box27034_6_gram216 : Tree 12 := .close 7 0xb940b410b094906292b6b964b460
private theorem box27034_6_gram216_checked : box27034_6_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram215_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram216_run (by decide +kernel)

private def box27034_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram215_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_6_gram217_run0 : Option (Grid 12) := box27034_6_gram217_run0Rows.map Grid.ofRows
private theorem box27034_6_gram217_run0_eq : (box27034_6_gram215_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_6_gram217_run0 := by decide +kernel

private theorem box27034_6_gram217_run : box27034_6_gram215_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_6_gram217_run0 :=
  box27034_6_gram217_run0_eq

def box27034_6_gram217 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_6_gram217_checked : box27034_6_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram215_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram217_run (by decide +kernel)

def box27034_6_gram215 : Tree 12 := .split 2 0x90b6b260 4 6 (-183085206186910) box27034_6_gram216 box27034_6_gram217
private theorem box27034_6_gram215_checked : box27034_6_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram214_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram215_run box27034_6_gram215_left_eq box27034_6_gram215_right_eq box27034_6_gram216_checked box27034_6_gram217_checked

private def box27034_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram214_right.bind (run row27034Orientation.signs 4 0x906290b6b460b260))).map Grid.toRows)
private def box27034_6_gram218_run0 : Option (Grid 12) := box27034_6_gram218_run0Rows.map Grid.ofRows
private theorem box27034_6_gram218_run0_eq : (box27034_6_gram214_right.bind (run row27034Orientation.signs 4 0x906290b6b460b260)) = box27034_6_gram218_run0 := by decide +kernel

private theorem box27034_6_gram218_run : box27034_6_gram214_right.bind (run row27034Orientation.signs 4 0x906290b6b460b260) = box27034_6_gram218_run0 :=
  box27034_6_gram218_run0_eq

private def box27034_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram218_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram218_left : Option (Grid 12) := box27034_6_gram218_leftRows.map Grid.ofRows
private theorem box27034_6_gram218_left_eq : splitChild? row27034Orientation.signs box27034_6_gram218_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram218_left := by decide +kernel

private def box27034_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram218_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram218_right : Option (Grid 12) := box27034_6_gram218_rightRows.map Grid.ofRows
private theorem box27034_6_gram218_right_eq : splitChild? row27034Orientation.signs box27034_6_gram218_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram218_right := by decide +kernel

private def box27034_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram218_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_6_gram219_run0 : Option (Grid 12) := box27034_6_gram219_run0Rows.map Grid.ofRows
private theorem box27034_6_gram219_run0_eq : (box27034_6_gram218_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_6_gram219_run0 := by decide +kernel

private theorem box27034_6_gram219_run : box27034_6_gram218_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_6_gram219_run0 :=
  box27034_6_gram219_run0_eq

def box27034_6_gram219 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_6_gram219_checked : box27034_6_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram218_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram219_run (by decide +kernel)

private def box27034_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram218_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964))).map Grid.toRows)
private def box27034_6_gram220_run0 : Option (Grid 12) := box27034_6_gram220_run0Rows.map Grid.ofRows
private theorem box27034_6_gram220_run0_eq : (box27034_6_gram218_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964)) = box27034_6_gram220_run0 := by decide +kernel

private theorem box27034_6_gram220_run : box27034_6_gram218_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964) = box27034_6_gram220_run0 :=
  box27034_6_gram220_run0_eq

def box27034_6_gram220 : Tree 12 := .close 6 0xb094906292b092b690b4b964
private theorem box27034_6_gram220_checked : box27034_6_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram218_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram220_run (by decide +kernel)

def box27034_6_gram218 : Tree 12 := .split 4 0x906290b6b460b260 4 6 (-183085206186910) box27034_6_gram219 box27034_6_gram220
private theorem box27034_6_gram218_checked : box27034_6_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram214_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram218_run box27034_6_gram218_left_eq box27034_6_gram218_right_eq box27034_6_gram219_checked box27034_6_gram220_checked

def box27034_6_gram214 : Tree 12 := .split 1 0xb410 0 6 (136507749586643) box27034_6_gram215 box27034_6_gram218
private theorem box27034_6_gram214_checked : box27034_6_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram214_run box27034_6_gram214_left_eq box27034_6_gram214_right_eq box27034_6_gram215_checked box27034_6_gram218_checked

private def box27034_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram213_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_6_gram221_run0 : Option (Grid 12) := box27034_6_gram221_run0Rows.map Grid.ofRows
private theorem box27034_6_gram221_run0_eq : (box27034_6_gram213_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_6_gram221_run0 := by decide +kernel

private theorem box27034_6_gram221_run : box27034_6_gram213_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_6_gram221_run0 :=
  box27034_6_gram221_run0_eq

private def box27034_6_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram221_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram221_left : Option (Grid 12) := box27034_6_gram221_leftRows.map Grid.ofRows
private theorem box27034_6_gram221_left_eq : splitChild? row27034Orientation.signs box27034_6_gram221_run0 0 0 0 6 (136507749586643) false = box27034_6_gram221_left := by decide +kernel

private def box27034_6_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram221_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram221_right : Option (Grid 12) := box27034_6_gram221_rightRows.map Grid.ofRows
private theorem box27034_6_gram221_right_eq : splitChild? row27034Orientation.signs box27034_6_gram221_run0 0 0 0 6 (136507749586643) true = box27034_6_gram221_right := by decide +kernel

private def box27034_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram221_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_6_gram222_run0 : Option (Grid 12) := box27034_6_gram222_run0Rows.map Grid.ofRows
private theorem box27034_6_gram222_run0_eq : (box27034_6_gram221_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_6_gram222_run0 := by decide +kernel

private theorem box27034_6_gram222_run : box27034_6_gram221_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_6_gram222_run0 :=
  box27034_6_gram222_run0_eq

private def box27034_6_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram222_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram222_left : Option (Grid 12) := box27034_6_gram222_leftRows.map Grid.ofRows
private theorem box27034_6_gram222_left_eq : splitChild? row27034Orientation.signs box27034_6_gram222_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram222_left := by decide +kernel

private def box27034_6_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram222_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram222_right : Option (Grid 12) := box27034_6_gram222_rightRows.map Grid.ofRows
private theorem box27034_6_gram222_right_eq : splitChild? row27034Orientation.signs box27034_6_gram222_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram222_right := by decide +kernel

private def box27034_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram222_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_6_gram223_run0 : Option (Grid 12) := box27034_6_gram223_run0Rows.map Grid.ofRows
private theorem box27034_6_gram223_run0_eq : (box27034_6_gram222_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140)) = box27034_6_gram223_run0 := by decide +kernel

private theorem box27034_6_gram223_run : box27034_6_gram222_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140) = box27034_6_gram223_run0 :=
  box27034_6_gram223_run0_eq

def box27034_6_gram223 : Tree 12 := .close 13 0x3194916292b090b4b963906321b0b140b4966394936463406140
private theorem box27034_6_gram223_checked : box27034_6_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram222_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram223_run (by decide +kernel)

private def box27034_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram222_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_6_gram224_run0 : Option (Grid 12) := box27034_6_gram224_run0Rows.map Grid.ofRows
private theorem box27034_6_gram224_run0_eq : (box27034_6_gram222_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_6_gram224_run0 := by decide +kernel

private theorem box27034_6_gram224_run : box27034_6_gram222_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_6_gram224_run0 :=
  box27034_6_gram224_run0_eq

def box27034_6_gram224 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_6_gram224_checked : box27034_6_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram222_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram224_run (by decide +kernel)

def box27034_6_gram222 : Tree 12 := .split 3 0x90b69062b260 4 6 (-183085206186910) box27034_6_gram223 box27034_6_gram224
private theorem box27034_6_gram222_checked : box27034_6_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram221_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram222_run box27034_6_gram222_left_eq box27034_6_gram222_right_eq box27034_6_gram223_checked box27034_6_gram224_checked

private def box27034_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram221_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b090b69062321092b6b963936421b0b2606340))).map Grid.toRows)
private def box27034_6_gram225_run0 : Option (Grid 12) := box27034_6_gram225_run0Rows.map Grid.ofRows
private theorem box27034_6_gram225_run0_eq : (box27034_6_gram221_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b090b69062321092b6b963936421b0b2606340)) = box27034_6_gram225_run0 := by decide +kernel

private theorem box27034_6_gram225_run : box27034_6_gram221_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b090b69062321092b6b963936421b0b2606340) = box27034_6_gram225_run0 :=
  box27034_6_gram225_run0_eq

def box27034_6_gram225 : Tree 12 := .close 19 0x3240429692b43241423121b0b140b420429692b090b69062321092b6b963936421b0b2606340
private theorem box27034_6_gram225_checked : box27034_6_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram221_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram225_run (by decide +kernel)

def box27034_6_gram221 : Tree 12 := .split 3 0xb310b140b410 0 6 (136507749586643) box27034_6_gram222 box27034_6_gram225
private theorem box27034_6_gram221_checked : box27034_6_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram213_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram221_run box27034_6_gram221_left_eq box27034_6_gram221_right_eq box27034_6_gram222_checked box27034_6_gram225_checked

def box27034_6_gram213 : Tree 12 := .split 2 0xb4966394 0 11 (40819606064955) box27034_6_gram214 box27034_6_gram221
private theorem box27034_6_gram213_checked : box27034_6_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram212_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram213_run box27034_6_gram213_left_eq box27034_6_gram213_right_eq box27034_6_gram214_checked box27034_6_gram221_checked

private theorem box27034_6_gram226_run : box27034_6_gram212_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram212_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram212_right

private def box27034_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram212_right 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram226_left : Option (Grid 12) := box27034_6_gram226_leftRows.map Grid.ofRows
private theorem box27034_6_gram226_left_eq : splitChild? row27034Orientation.signs box27034_6_gram212_right 0 0 0 11 (40819606064955) false = box27034_6_gram226_left := by decide +kernel

private def box27034_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram212_right 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram226_right : Option (Grid 12) := box27034_6_gram226_rightRows.map Grid.ofRows
private theorem box27034_6_gram226_right_eq : splitChild? row27034Orientation.signs box27034_6_gram212_right 0 0 0 11 (40819606064955) true = box27034_6_gram226_right := by decide +kernel

private def box27034_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram226_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram227_run0 : Option (Grid 12) := box27034_6_gram227_run0Rows.map Grid.ofRows
private theorem box27034_6_gram227_run0_eq : (box27034_6_gram226_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram227_run0 := by decide +kernel

private theorem box27034_6_gram227_run : box27034_6_gram226_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram227_run0 :=
  box27034_6_gram227_run0_eq

private def box27034_6_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram227_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram227_left : Option (Grid 12) := box27034_6_gram227_leftRows.map Grid.ofRows
private theorem box27034_6_gram227_left_eq : splitChild? row27034Orientation.signs box27034_6_gram227_run0 0 0 0 6 (136507749586643) false = box27034_6_gram227_left := by decide +kernel

private def box27034_6_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram227_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram227_right : Option (Grid 12) := box27034_6_gram227_rightRows.map Grid.ofRows
private theorem box27034_6_gram227_right_eq : splitChild? row27034Orientation.signs box27034_6_gram227_run0 0 0 0 6 (136507749586643) true = box27034_6_gram227_right := by decide +kernel

private def box27034_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram227_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_6_gram228_run0 : Option (Grid 12) := box27034_6_gram228_run0Rows.map Grid.ofRows
private theorem box27034_6_gram228_run0_eq : (box27034_6_gram227_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260)) = box27034_6_gram228_run0 := by decide +kernel

private theorem box27034_6_gram228_run : box27034_6_gram227_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260) = box27034_6_gram228_run0 :=
  box27034_6_gram228_run0_eq

def box27034_6_gram228 : Tree 12 := .close 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260
private theorem box27034_6_gram228_checked : box27034_6_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram227_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram228_run (by decide +kernel)

private def box27034_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram227_right.bind (run row27034Orientation.signs 17 0x429692b090629231903190639143936463403240631042b0b460b260216061406120))).map Grid.toRows)
private def box27034_6_gram229_run0 : Option (Grid 12) := box27034_6_gram229_run0Rows.map Grid.ofRows
private theorem box27034_6_gram229_run0_eq : (box27034_6_gram227_right.bind (run row27034Orientation.signs 17 0x429692b090629231903190639143936463403240631042b0b460b260216061406120)) = box27034_6_gram229_run0 := by decide +kernel

private theorem box27034_6_gram229_run : box27034_6_gram227_right.bind (run row27034Orientation.signs 17 0x429692b090629231903190639143936463403240631042b0b460b260216061406120) = box27034_6_gram229_run0 :=
  box27034_6_gram229_run0_eq

def box27034_6_gram229 : Tree 12 := .close 17 0x429692b090629231903190639143936463403240631042b0b460b260216061406120
private theorem box27034_6_gram229_checked : box27034_6_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram229_run (by decide +kernel)

def box27034_6_gram227 : Tree 12 := .split 1 0xb410 0 6 (136507749586643) box27034_6_gram228 box27034_6_gram229
private theorem box27034_6_gram227_checked : box27034_6_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram226_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram227_run box27034_6_gram227_left_eq box27034_6_gram227_right_eq box27034_6_gram228_checked box27034_6_gram229_checked

private def box27034_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram226_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram230_run0 : Option (Grid 12) := box27034_6_gram230_run0Rows.map Grid.ofRows
private theorem box27034_6_gram230_run0_eq : (box27034_6_gram226_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram230_run0 := by decide +kernel

private theorem box27034_6_gram230_run : box27034_6_gram226_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram230_run0 :=
  box27034_6_gram230_run0_eq

private def box27034_6_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram230_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram230_left : Option (Grid 12) := box27034_6_gram230_leftRows.map Grid.ofRows
private theorem box27034_6_gram230_left_eq : splitChild? row27034Orientation.signs box27034_6_gram230_run0 0 0 0 6 (136507749586643) false = box27034_6_gram230_left := by decide +kernel

private def box27034_6_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram230_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram230_right : Option (Grid 12) := box27034_6_gram230_rightRows.map Grid.ofRows
private theorem box27034_6_gram230_right_eq : splitChild? row27034Orientation.signs box27034_6_gram230_run0 0 0 0 6 (136507749586643) true = box27034_6_gram230_right := by decide +kernel

private def box27034_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram230_left.bind (run row27034Orientation.signs 12 0x429692b39364b34032406310b96442b0b460b26063406140))).map Grid.toRows)
private def box27034_6_gram231_run0 : Option (Grid 12) := box27034_6_gram231_run0Rows.map Grid.ofRows
private theorem box27034_6_gram231_run0_eq : (box27034_6_gram230_left.bind (run row27034Orientation.signs 12 0x429692b39364b34032406310b96442b0b460b26063406140)) = box27034_6_gram231_run0 := by decide +kernel

private theorem box27034_6_gram231_run : box27034_6_gram230_left.bind (run row27034Orientation.signs 12 0x429692b39364b34032406310b96442b0b460b26063406140) = box27034_6_gram231_run0 :=
  box27034_6_gram231_run0_eq

def box27034_6_gram231 : Tree 12 := .close 12 0x429692b39364b34032406310b96442b0b460b26063406140
private theorem box27034_6_gram231_checked : box27034_6_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram230_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram231_run (by decide +kernel)

private def box27034_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram230_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120))).map Grid.toRows)
private def box27034_6_gram232_run0 : Option (Grid 12) := box27034_6_gram232_run0Rows.map Grid.ofRows
private theorem box27034_6_gram232_run0_eq : (box27034_6_gram230_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120)) = box27034_6_gram232_run0 := by decide +kernel

private theorem box27034_6_gram232_run : box27034_6_gram230_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120) = box27034_6_gram232_run0 :=
  box27034_6_gram232_run0_eq

def box27034_6_gram232 : Tree 12 := .close 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120
private theorem box27034_6_gram232_checked : box27034_6_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram230_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram232_run (by decide +kernel)

def box27034_6_gram230 : Tree 12 := .split 1 0xb410 0 6 (136507749586643) box27034_6_gram231 box27034_6_gram232
private theorem box27034_6_gram230_checked : box27034_6_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram226_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram230_run box27034_6_gram230_left_eq box27034_6_gram230_right_eq box27034_6_gram231_checked box27034_6_gram232_checked

def box27034_6_gram226 : Tree 12 := .split 0 0x0 0 11 (40819606064955) box27034_6_gram227 box27034_6_gram230
private theorem box27034_6_gram226_checked : box27034_6_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram212_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram226_run box27034_6_gram226_left_eq box27034_6_gram226_right_eq box27034_6_gram227_checked box27034_6_gram230_checked

def box27034_6_gram212 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram213 box27034_6_gram226
private theorem box27034_6_gram212_checked : box27034_6_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram212_run box27034_6_gram212_left_eq box27034_6_gram212_right_eq box27034_6_gram213_checked box27034_6_gram226_checked

private def box27034_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram211_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram233_run0 : Option (Grid 12) := box27034_6_gram233_run0Rows.map Grid.ofRows
private theorem box27034_6_gram233_run0_eq : (box27034_6_gram211_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram233_run0 := by decide +kernel

private theorem box27034_6_gram233_run : box27034_6_gram211_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram233_run0 :=
  box27034_6_gram233_run0_eq

private def box27034_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram233_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram233_left : Option (Grid 12) := box27034_6_gram233_leftRows.map Grid.ofRows
private theorem box27034_6_gram233_left_eq : splitChild? row27034Orientation.signs box27034_6_gram233_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram233_left := by decide +kernel

private def box27034_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram233_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram233_right : Option (Grid 12) := box27034_6_gram233_rightRows.map Grid.ofRows
private theorem box27034_6_gram233_right_eq : splitChild? row27034Orientation.signs box27034_6_gram233_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram233_right := by decide +kernel

private def box27034_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram233_left.bind (run row27034Orientation.signs 32 0x423032104296329693646431423192b021b0b14061406310b963906360b2b0629062b261923121b0b1406310321093649164b2616431b4602160b1406140b310631060b2b062b2612160b14061406394b4604260))).map Grid.toRows)
private def box27034_6_gram234_run0 : Option (Grid 12) := box27034_6_gram234_run0Rows.map Grid.ofRows
private theorem box27034_6_gram234_run0_eq : (box27034_6_gram233_left.bind (run row27034Orientation.signs 32 0x423032104296329693646431423192b021b0b14061406310b963906360b2b0629062b261923121b0b1406310321093649164b2616431b4602160b1406140b310631060b2b062b2612160b14061406394b4604260)) = box27034_6_gram234_run0 := by decide +kernel

private def box27034_6_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram234_run0.bind (run row27034Orientation.signs 10 0x423032104296329693646431423192b021b0b140))).map Grid.toRows)
private def box27034_6_gram234_run32 : Option (Grid 12) := box27034_6_gram234_run32Rows.map Grid.ofRows
private theorem box27034_6_gram234_run32_eq : (box27034_6_gram234_run0.bind (run row27034Orientation.signs 10 0x423032104296329693646431423192b021b0b140)) = box27034_6_gram234_run32 := by decide +kernel

private theorem box27034_6_gram234_run : box27034_6_gram233_left.bind (run row27034Orientation.signs 42 0x423032104296329693646431423192b021b0b14061406310b963906360b2b0629062b261923121b0b1406310321093649164b2616431b4602160b1406140b310631060b2b062b2612160b14061406394b4604260) = box27034_6_gram234_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x423032104296329693646431423192b021b0b14061406310b963906360b2b0629062b261923121b0b1406310321093649164b2616431b4602160b1406140b310631060b2b062b2612160b14061406394b4604260 box27034_6_gram234_run0_eq (box27034_6_gram234_run32_eq)

def box27034_6_gram234 : Tree 12 := .close 42 0x423032104296329693646431423192b021b0b14061406310b963906360b2b0629062b261923121b0b1406310321093649164b2616431b4602160b1406140b310631060b2b062b2612160b14061406394b4604260
private theorem box27034_6_gram234_checked : box27034_6_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram233_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram234_run (by decide +kernel)

private theorem box27034_6_gram235_run : box27034_6_gram233_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram233_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram233_right

private def box27034_6_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram233_right 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram235_left : Option (Grid 12) := box27034_6_gram235_leftRows.map Grid.ofRows
private theorem box27034_6_gram235_left_eq : splitChild? row27034Orientation.signs box27034_6_gram233_right 0 0 0 6 (183085206186909) false = box27034_6_gram235_left := by decide +kernel

private def box27034_6_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram233_right 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram235_right : Option (Grid 12) := box27034_6_gram235_rightRows.map Grid.ofRows
private theorem box27034_6_gram235_right_eq : splitChild? row27034Orientation.signs box27034_6_gram233_right 0 0 0 6 (183085206186909) true = box27034_6_gram235_right := by decide +kernel

private def box27034_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram235_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_6_gram236_run0 : Option (Grid 12) := box27034_6_gram236_run0Rows.map Grid.ofRows
private theorem box27034_6_gram236_run0_eq : (box27034_6_gram235_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_6_gram236_run0 := by decide +kernel

private theorem box27034_6_gram236_run : box27034_6_gram235_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_6_gram236_run0 :=
  box27034_6_gram236_run0_eq

private def box27034_6_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram236_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram236_left : Option (Grid 12) := box27034_6_gram236_leftRows.map Grid.ofRows
private theorem box27034_6_gram236_left_eq : splitChild? row27034Orientation.signs box27034_6_gram236_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram236_left := by decide +kernel

private def box27034_6_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram236_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram236_right : Option (Grid 12) := box27034_6_gram236_rightRows.map Grid.ofRows
private theorem box27034_6_gram236_right_eq : splitChild? row27034Orientation.signs box27034_6_gram236_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram236_right := by decide +kernel

private def box27034_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram236_left.bind (run row27034Orientation.signs 11 0x32404296329692319143936432106394216063406140))).map Grid.toRows)
private def box27034_6_gram237_run0 : Option (Grid 12) := box27034_6_gram237_run0Rows.map Grid.ofRows
private theorem box27034_6_gram237_run0_eq : (box27034_6_gram236_left.bind (run row27034Orientation.signs 11 0x32404296329692319143936432106394216063406140)) = box27034_6_gram237_run0 := by decide +kernel

private theorem box27034_6_gram237_run : box27034_6_gram236_left.bind (run row27034Orientation.signs 11 0x32404296329692319143936432106394216063406140) = box27034_6_gram237_run0 :=
  box27034_6_gram237_run0_eq

def box27034_6_gram237 : Tree 12 := .close 11 0x32404296329692319143936432106394216063406140
private theorem box27034_6_gram237_checked : box27034_6_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram236_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram237_run (by decide +kernel)

private def box27034_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram236_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_6_gram238_run0 : Option (Grid 12) := box27034_6_gram238_run0Rows.map Grid.ofRows
private theorem box27034_6_gram238_run0_eq : (box27034_6_gram236_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140)) = box27034_6_gram238_run0 := by decide +kernel

private theorem box27034_6_gram238_run : box27034_6_gram236_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140) = box27034_6_gram238_run0 :=
  box27034_6_gram238_run0_eq

def box27034_6_gram238 : Tree 12 := .close 10 0x6420429692313210936491644260216063406140
private theorem box27034_6_gram238_checked : box27034_6_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram236_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram238_run (by decide +kernel)

def box27034_6_gram236 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-136507749586644) box27034_6_gram237 box27034_6_gram238
private theorem box27034_6_gram236_checked : box27034_6_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram235_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram236_run box27034_6_gram236_left_eq box27034_6_gram236_right_eq box27034_6_gram237_checked box27034_6_gram238_checked

private def box27034_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram235_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342b0b410b31063103210936460b2b162b06221b0b460b260b1406140631060b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_6_gram239_run0 : Option (Grid 12) := box27034_6_gram239_run0Rows.map Grid.ofRows
private theorem box27034_6_gram239_run0_eq : (box27034_6_gram235_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342b0b410b31063103210936460b2b162b06221b0b460b260b1406140631060b2b062b261b460b160216061406120)) = box27034_6_gram239_run0 := by decide +kernel

private theorem box27034_6_gram239_run : box27034_6_gram235_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342b0b410b31063103210936460b2b162b06221b0b460b260b1406140631060b2b062b261b460b160216061406120) = box27034_6_gram239_run0 :=
  box27034_6_gram239_run0_eq

def box27034_6_gram239 : Tree 12 := .close 27 0x429692b492b3b96342b0b410b31063103210936460b2b162b06221b0b460b260b1406140631060b2b062b261b460b160216061406120
private theorem box27034_6_gram239_checked : box27034_6_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram235_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram239_run (by decide +kernel)

def box27034_6_gram235 : Tree 12 := .split 0 0x0 0 6 (183085206186909) box27034_6_gram236 box27034_6_gram239
private theorem box27034_6_gram235_checked : box27034_6_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram235_run box27034_6_gram235_left_eq box27034_6_gram235_right_eq box27034_6_gram236_checked box27034_6_gram239_checked

def box27034_6_gram233 : Tree 12 := .split 1 0x6120 4 6 (-159796477886777) box27034_6_gram234 box27034_6_gram235
private theorem box27034_6_gram233_checked : box27034_6_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram211_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram233_run box27034_6_gram233_left_eq box27034_6_gram233_right_eq box27034_6_gram234_checked box27034_6_gram235_checked

def box27034_6_gram211 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27034_6_gram212 box27034_6_gram233
private theorem box27034_6_gram211_checked : box27034_6_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram210_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram211_run box27034_6_gram211_left_eq box27034_6_gram211_right_eq box27034_6_gram212_checked box27034_6_gram233_checked

private theorem box27034_6_gram240_run : box27034_6_gram210_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram210_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram210_right

private def box27034_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_right 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram240_left : Option (Grid 12) := box27034_6_gram240_leftRows.map Grid.ofRows
private theorem box27034_6_gram240_left_eq : splitChild? row27034Orientation.signs box27034_6_gram210_right 0 0 0 6 (159796477886776) false = box27034_6_gram240_left := by decide +kernel

private def box27034_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram210_right 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram240_right : Option (Grid 12) := box27034_6_gram240_rightRows.map Grid.ofRows
private theorem box27034_6_gram240_right_eq : splitChild? row27034Orientation.signs box27034_6_gram210_right 0 0 0 6 (159796477886776) true = box27034_6_gram240_right := by decide +kernel

private theorem box27034_6_gram241_run : box27034_6_gram240_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram240_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram240_left

private def box27034_6_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram240_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram241_left : Option (Grid 12) := box27034_6_gram241_leftRows.map Grid.ofRows
private theorem box27034_6_gram241_left_eq : splitChild? row27034Orientation.signs box27034_6_gram240_left 0 0 4 6 (-159796477886777) false = box27034_6_gram241_left := by decide +kernel

private def box27034_6_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram240_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram241_right : Option (Grid 12) := box27034_6_gram241_rightRows.map Grid.ofRows
private theorem box27034_6_gram241_right_eq : splitChild? row27034Orientation.signs box27034_6_gram240_left 0 0 4 6 (-159796477886777) true = box27034_6_gram241_right := by decide +kernel

private def box27034_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram241_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_6_gram242_run0 : Option (Grid 12) := box27034_6_gram242_run0Rows.map Grid.ofRows
private theorem box27034_6_gram242_run0_eq : (box27034_6_gram241_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_6_gram242_run0 := by decide +kernel

private theorem box27034_6_gram242_run : box27034_6_gram241_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_6_gram242_run0 :=
  box27034_6_gram242_run0_eq

private def box27034_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram242_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram242_left : Option (Grid 12) := box27034_6_gram242_leftRows.map Grid.ofRows
private theorem box27034_6_gram242_left_eq : splitChild? row27034Orientation.signs box27034_6_gram242_run0 0 0 0 11 (88120842756980) false = box27034_6_gram242_left := by decide +kernel

private def box27034_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram242_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram242_right : Option (Grid 12) := box27034_6_gram242_rightRows.map Grid.ofRows
private theorem box27034_6_gram242_right_eq : splitChild? row27034Orientation.signs box27034_6_gram242_run0 0 0 0 11 (88120842756980) true = box27034_6_gram242_right := by decide +kernel

private def box27034_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram242_left.bind (run row27034Orientation.signs 2 0xb310b140))).map Grid.toRows)
private def box27034_6_gram243_run0 : Option (Grid 12) := box27034_6_gram243_run0Rows.map Grid.ofRows
private theorem box27034_6_gram243_run0_eq : (box27034_6_gram242_left.bind (run row27034Orientation.signs 2 0xb310b140)) = box27034_6_gram243_run0 := by decide +kernel

private theorem box27034_6_gram243_run : box27034_6_gram242_left.bind (run row27034Orientation.signs 2 0xb310b140) = box27034_6_gram243_run0 :=
  box27034_6_gram243_run0_eq

private def box27034_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram243_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram243_left : Option (Grid 12) := box27034_6_gram243_leftRows.map Grid.ofRows
private theorem box27034_6_gram243_left_eq : splitChild? row27034Orientation.signs box27034_6_gram243_run0 0 0 0 6 (136507749586643) false = box27034_6_gram243_left := by decide +kernel

private def box27034_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram243_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram243_right : Option (Grid 12) := box27034_6_gram243_rightRows.map Grid.ofRows
private theorem box27034_6_gram243_right_eq : splitChild? row27034Orientation.signs box27034_6_gram243_run0 0 0 0 6 (136507749586643) true = box27034_6_gram243_right := by decide +kernel

private def box27034_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram243_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340))).map Grid.toRows)
private def box27034_6_gram244_run0 : Option (Grid 12) := box27034_6_gram244_run0Rows.map Grid.ofRows
private theorem box27034_6_gram244_run0_eq : (box27034_6_gram243_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340)) = box27034_6_gram244_run0 := by decide +kernel

private theorem box27034_6_gram244_run : box27034_6_gram243_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340) = box27034_6_gram244_run0 :=
  box27034_6_gram244_run0_eq

private def box27034_6_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram244_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram244_left : Option (Grid 12) := box27034_6_gram244_leftRows.map Grid.ofRows
private theorem box27034_6_gram244_left_eq : splitChild? row27034Orientation.signs box27034_6_gram244_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram244_left := by decide +kernel

private def box27034_6_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram244_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram244_right : Option (Grid 12) := box27034_6_gram244_rightRows.map Grid.ofRows
private theorem box27034_6_gram244_right_eq : splitChild? row27034Orientation.signs box27034_6_gram244_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram244_right := by decide +kernel

private def box27034_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram244_left.bind (run row27034Orientation.signs 13 0x3240429692b3b963324142314296936492b3b963639493646340))).map Grid.toRows)
private def box27034_6_gram245_run0 : Option (Grid 12) := box27034_6_gram245_run0Rows.map Grid.ofRows
private theorem box27034_6_gram245_run0_eq : (box27034_6_gram244_left.bind (run row27034Orientation.signs 13 0x3240429692b3b963324142314296936492b3b963639493646340)) = box27034_6_gram245_run0 := by decide +kernel

private theorem box27034_6_gram245_run : box27034_6_gram244_left.bind (run row27034Orientation.signs 13 0x3240429692b3b963324142314296936492b3b963639493646340) = box27034_6_gram245_run0 :=
  box27034_6_gram245_run0_eq

def box27034_6_gram245 : Tree 12 := .close 13 0x3240429692b3b963324142314296936492b3b963639493646340
private theorem box27034_6_gram245_checked : box27034_6_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram244_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram245_run (by decide +kernel)

private def box27034_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram244_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340))).map Grid.toRows)
private def box27034_6_gram246_run0 : Option (Grid 12) := box27034_6_gram246_run0Rows.map Grid.ofRows
private theorem box27034_6_gram246_run0_eq : (box27034_6_gram244_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340)) = box27034_6_gram246_run0 := by decide +kernel

private theorem box27034_6_gram246_run : box27034_6_gram244_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340) = box27034_6_gram246_run0 :=
  box27034_6_gram246_run0_eq

def box27034_6_gram246 : Tree 12 := .close 9 0xb094b96490639062b46092b6b963b4636340
private theorem box27034_6_gram246_checked : box27034_6_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram244_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram246_run (by decide +kernel)

def box27034_6_gram244 : Tree 12 := .split 5 0x3210936421b0b2606340 4 6 (-183085206186910) box27034_6_gram245 box27034_6_gram246
private theorem box27034_6_gram244_checked : box27034_6_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram243_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram244_run box27034_6_gram244_left_eq box27034_6_gram244_right_eq box27034_6_gram245_checked box27034_6_gram246_checked

private def box27034_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram243_right.bind (run row27034Orientation.signs 7 0x92b3b9633210936421b0b2606340))).map Grid.toRows)
private def box27034_6_gram247_run0 : Option (Grid 12) := box27034_6_gram247_run0Rows.map Grid.ofRows
private theorem box27034_6_gram247_run0_eq : (box27034_6_gram243_right.bind (run row27034Orientation.signs 7 0x92b3b9633210936421b0b2606340)) = box27034_6_gram247_run0 := by decide +kernel

private theorem box27034_6_gram247_run : box27034_6_gram243_right.bind (run row27034Orientation.signs 7 0x92b3b9633210936421b0b2606340) = box27034_6_gram247_run0 :=
  box27034_6_gram247_run0_eq

private def box27034_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram247_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram247_left : Option (Grid 12) := box27034_6_gram247_leftRows.map Grid.ofRows
private theorem box27034_6_gram247_left_eq : splitChild? row27034Orientation.signs box27034_6_gram247_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram247_left := by decide +kernel

private def box27034_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram247_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram247_right : Option (Grid 12) := box27034_6_gram247_rightRows.map Grid.ofRows
private theorem box27034_6_gram247_right_eq : splitChild? row27034Orientation.signs box27034_6_gram247_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram247_right := by decide +kernel

private def box27034_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram247_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340))).map Grid.toRows)
private def box27034_6_gram248_run0 : Option (Grid 12) := box27034_6_gram248_run0Rows.map Grid.ofRows
private theorem box27034_6_gram248_run0_eq : (box27034_6_gram247_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340)) = box27034_6_gram248_run0 := by decide +kernel

private theorem box27034_6_gram248_run : box27034_6_gram247_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340) = box27034_6_gram248_run0 :=
  box27034_6_gram248_run0_eq

def box27034_6_gram248 : Tree 12 := .close 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340
private theorem box27034_6_gram248_checked : box27034_6_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram247_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram248_run (by decide +kernel)

private def box27034_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram247_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364))).map Grid.toRows)
private def box27034_6_gram249_run0 : Option (Grid 12) := box27034_6_gram249_run0Rows.map Grid.ofRows
private theorem box27034_6_gram249_run0_eq : (box27034_6_gram247_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364)) = box27034_6_gram249_run0 := by decide +kernel

private theorem box27034_6_gram249_run : box27034_6_gram247_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364) = box27034_6_gram249_run0 :=
  box27034_6_gram249_run0_eq

def box27034_6_gram249 : Tree 12 := .close 5 0x429692b3b96342319364
private theorem box27034_6_gram249_checked : box27034_6_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram249_run (by decide +kernel)

def box27034_6_gram247 : Tree 12 := .split 7 0x92b3b9633210936421b0b2606340 4 6 (-183085206186910) box27034_6_gram248 box27034_6_gram249
private theorem box27034_6_gram247_checked : box27034_6_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram243_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram247_run box27034_6_gram247_left_eq box27034_6_gram247_right_eq box27034_6_gram248_checked box27034_6_gram249_checked

def box27034_6_gram243 : Tree 12 := .split 2 0xb310b140 0 6 (136507749586643) box27034_6_gram244 box27034_6_gram247
private theorem box27034_6_gram243_checked : box27034_6_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram243_run box27034_6_gram243_left_eq box27034_6_gram243_right_eq box27034_6_gram244_checked box27034_6_gram247_checked

private def box27034_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram242_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_6_gram250_run0 : Option (Grid 12) := box27034_6_gram250_run0Rows.map Grid.ofRows
private theorem box27034_6_gram250_run0_eq : (box27034_6_gram242_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_6_gram250_run0 := by decide +kernel

private theorem box27034_6_gram250_run : box27034_6_gram242_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_6_gram250_run0 :=
  box27034_6_gram250_run0_eq

private def box27034_6_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram250_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram250_left : Option (Grid 12) := box27034_6_gram250_leftRows.map Grid.ofRows
private theorem box27034_6_gram250_left_eq : splitChild? row27034Orientation.signs box27034_6_gram250_run0 0 0 0 6 (136507749586643) false = box27034_6_gram250_left := by decide +kernel

private def box27034_6_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram250_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram250_right : Option (Grid 12) := box27034_6_gram250_rightRows.map Grid.ofRows
private theorem box27034_6_gram250_right_eq : splitChild? row27034Orientation.signs box27034_6_gram250_run0 0 0 0 6 (136507749586643) true = box27034_6_gram250_right := by decide +kernel

private def box27034_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram250_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_6_gram251_run0 : Option (Grid 12) := box27034_6_gram251_run0Rows.map Grid.ofRows
private theorem box27034_6_gram251_run0_eq : (box27034_6_gram250_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340)) = box27034_6_gram251_run0 := by decide +kernel

private theorem box27034_6_gram251_run : box27034_6_gram250_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340) = box27034_6_gram251_run0 :=
  box27034_6_gram251_run0_eq

private def box27034_6_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram251_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram251_left : Option (Grid 12) := box27034_6_gram251_leftRows.map Grid.ofRows
private theorem box27034_6_gram251_left_eq : splitChild? row27034Orientation.signs box27034_6_gram251_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram251_left := by decide +kernel

private def box27034_6_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram251_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram251_right : Option (Grid 12) := box27034_6_gram251_rightRows.map Grid.ofRows
private theorem box27034_6_gram251_right_eq : splitChild? row27034Orientation.signs box27034_6_gram251_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram251_right := by decide +kernel

private def box27034_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram251_left.bind (run row27034Orientation.signs 13 0x43213240429692b492b3b963b49642966394936492b3b9636340))).map Grid.toRows)
private def box27034_6_gram252_run0 : Option (Grid 12) := box27034_6_gram252_run0Rows.map Grid.ofRows
private theorem box27034_6_gram252_run0_eq : (box27034_6_gram251_left.bind (run row27034Orientation.signs 13 0x43213240429692b492b3b963b49642966394936492b3b9636340)) = box27034_6_gram252_run0 := by decide +kernel

private theorem box27034_6_gram252_run : box27034_6_gram251_left.bind (run row27034Orientation.signs 13 0x43213240429692b492b3b963b49642966394936492b3b9636340) = box27034_6_gram252_run0 :=
  box27034_6_gram252_run0_eq

def box27034_6_gram252 : Tree 12 := .close 13 0x43213240429692b492b3b963b49642966394936492b3b9636340
private theorem box27034_6_gram252_checked : box27034_6_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram251_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram252_run (by decide +kernel)

private def box27034_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram251_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340))).map Grid.toRows)
private def box27034_6_gram253_run0 : Option (Grid 12) := box27034_6_gram253_run0Rows.map Grid.ofRows
private theorem box27034_6_gram253_run0_eq : (box27034_6_gram251_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340)) = box27034_6_gram253_run0 := by decide +kernel

private theorem box27034_6_gram253_run : box27034_6_gram251_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340) = box27034_6_gram253_run0 :=
  box27034_6_gram253_run0_eq

def box27034_6_gram253 : Tree 12 := .close 6 0x6240429692b3b96342606340
private theorem box27034_6_gram253_checked : box27034_6_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram251_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram253_run (by decide +kernel)

def box27034_6_gram251 : Tree 12 := .split 9 0x4231b410b310321021b0b1209364b2606340 4 6 (-183085206186910) box27034_6_gram252 box27034_6_gram253
private theorem box27034_6_gram251_checked : box27034_6_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram250_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram251_run box27034_6_gram251_left_eq box27034_6_gram251_right_eq box27034_6_gram252_checked box27034_6_gram253_checked

private def box27034_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram250_right.bind (run row27034Orientation.signs 20 0x32403210429692b4324142312140b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_6_gram254_run0 : Option (Grid 12) := box27034_6_gram254_run0Rows.map Grid.ofRows
private theorem box27034_6_gram254_run0_eq : (box27034_6_gram250_right.bind (run row27034Orientation.signs 20 0x32403210429692b4324142312140b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_6_gram254_run0 := by decide +kernel

private theorem box27034_6_gram254_run : box27034_6_gram250_right.bind (run row27034Orientation.signs 20 0x32403210429692b4324142312140b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_6_gram254_run0 :=
  box27034_6_gram254_run0_eq

def box27034_6_gram254 : Tree 12 := .close 20 0x32403210429692b4324142312140b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_6_gram254_checked : box27034_6_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram250_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram254_run (by decide +kernel)

def box27034_6_gram250 : Tree 12 := .split 1 0xb140 0 6 (136507749586643) box27034_6_gram251 box27034_6_gram254
private theorem box27034_6_gram250_checked : box27034_6_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram242_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram250_run box27034_6_gram250_left_eq box27034_6_gram250_right_eq box27034_6_gram251_checked box27034_6_gram254_checked

def box27034_6_gram242 : Tree 12 := .split 3 0xb49642966394 0 11 (88120842756980) box27034_6_gram243 box27034_6_gram250
private theorem box27034_6_gram242_checked : box27034_6_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram241_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram242_run box27034_6_gram242_left_eq box27034_6_gram242_right_eq box27034_6_gram243_checked box27034_6_gram250_checked

private theorem box27034_6_gram255_run : box27034_6_gram241_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram241_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram241_right

private def box27034_6_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram241_right 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram255_left : Option (Grid 12) := box27034_6_gram255_leftRows.map Grid.ofRows
private theorem box27034_6_gram255_left_eq : splitChild? row27034Orientation.signs box27034_6_gram241_right 0 0 0 11 (88120842756980) false = box27034_6_gram255_left := by decide +kernel

private def box27034_6_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram241_right 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram255_right : Option (Grid 12) := box27034_6_gram255_rightRows.map Grid.ofRows
private theorem box27034_6_gram255_right_eq : splitChild? row27034Orientation.signs box27034_6_gram241_right 0 0 0 11 (88120842756980) true = box27034_6_gram255_right := by decide +kernel

private def box27034_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram255_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram256_run0 : Option (Grid 12) := box27034_6_gram256_run0Rows.map Grid.ofRows
private theorem box27034_6_gram256_run0_eq : (box27034_6_gram255_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram256_run0 := by decide +kernel

private theorem box27034_6_gram256_run : box27034_6_gram255_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram256_run0 :=
  box27034_6_gram256_run0_eq

private def box27034_6_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram256_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram256_left : Option (Grid 12) := box27034_6_gram256_leftRows.map Grid.ofRows
private theorem box27034_6_gram256_left_eq : splitChild? row27034Orientation.signs box27034_6_gram256_run0 0 0 0 6 (136507749586643) false = box27034_6_gram256_left := by decide +kernel

private def box27034_6_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram256_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram256_right : Option (Grid 12) := box27034_6_gram256_rightRows.map Grid.ofRows
private theorem box27034_6_gram256_right_eq : splitChild? row27034Orientation.signs box27034_6_gram256_run0 0 0 0 6 (136507749586643) true = box27034_6_gram256_right := by decide +kernel

private def box27034_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram256_left.bind (run row27034Orientation.signs 3 0x93646310b260))).map Grid.toRows)
private def box27034_6_gram257_run0 : Option (Grid 12) := box27034_6_gram257_run0Rows.map Grid.ofRows
private theorem box27034_6_gram257_run0_eq : (box27034_6_gram256_left.bind (run row27034Orientation.signs 3 0x93646310b260)) = box27034_6_gram257_run0 := by decide +kernel

private theorem box27034_6_gram257_run : box27034_6_gram256_left.bind (run row27034Orientation.signs 3 0x93646310b260) = box27034_6_gram257_run0 :=
  box27034_6_gram257_run0_eq

private def box27034_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram257_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram257_left : Option (Grid 12) := box27034_6_gram257_leftRows.map Grid.ofRows
private theorem box27034_6_gram257_left_eq : splitChild? row27034Orientation.signs box27034_6_gram257_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram257_left := by decide +kernel

private def box27034_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram257_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram257_right : Option (Grid 12) := box27034_6_gram257_rightRows.map Grid.ofRows
private theorem box27034_6_gram257_right_eq : splitChild? row27034Orientation.signs box27034_6_gram257_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram257_right := by decide +kernel

private def box27034_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram257_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_6_gram258_run0 : Option (Grid 12) := box27034_6_gram258_run0Rows.map Grid.ofRows
private theorem box27034_6_gram258_run0_eq : (box27034_6_gram257_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_6_gram258_run0 := by decide +kernel

private theorem box27034_6_gram258_run : box27034_6_gram257_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_6_gram258_run0 :=
  box27034_6_gram258_run0_eq

def box27034_6_gram258 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_6_gram258_checked : box27034_6_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram257_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram258_run (by decide +kernel)

private def box27034_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram257_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340))).map Grid.toRows)
private def box27034_6_gram259_run0 : Option (Grid 12) := box27034_6_gram259_run0Rows.map Grid.ofRows
private theorem box27034_6_gram259_run0_eq : (box27034_6_gram257_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340)) = box27034_6_gram259_run0 := by decide +kernel

private theorem box27034_6_gram259_run : box27034_6_gram257_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340) = box27034_6_gram259_run0 :=
  box27034_6_gram259_run0_eq

def box27034_6_gram259 : Tree 12 := .close 9 0x209692b490b4b9649264906342b0b4606340
private theorem box27034_6_gram259_checked : box27034_6_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram257_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram259_run (by decide +kernel)

def box27034_6_gram257 : Tree 12 := .split 3 0x93646310b260 4 6 (-136507749586644) box27034_6_gram258 box27034_6_gram259
private theorem box27034_6_gram257_checked : box27034_6_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram256_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram257_run box27034_6_gram257_left_eq box27034_6_gram257_right_eq box27034_6_gram258_checked box27034_6_gram259_checked

private def box27034_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram256_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_6_gram260_run0 : Option (Grid 12) := box27034_6_gram260_run0Rows.map Grid.ofRows
private theorem box27034_6_gram260_run0_eq : (box27034_6_gram256_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120)) = box27034_6_gram260_run0 := by decide +kernel

private theorem box27034_6_gram260_run : box27034_6_gram256_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120) = box27034_6_gram260_run0 :=
  box27034_6_gram260_run0_eq

def box27034_6_gram260 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120
private theorem box27034_6_gram260_checked : box27034_6_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram256_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram260_run (by decide +kernel)

def box27034_6_gram256 : Tree 12 := .split 1 0xb410 0 6 (136507749586643) box27034_6_gram257 box27034_6_gram260
private theorem box27034_6_gram256_checked : box27034_6_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram255_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram256_run box27034_6_gram256_left_eq box27034_6_gram256_right_eq box27034_6_gram257_checked box27034_6_gram260_checked

private theorem box27034_6_gram261_run : box27034_6_gram255_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram255_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram255_right

private def box27034_6_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram255_right 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram261_left : Option (Grid 12) := box27034_6_gram261_leftRows.map Grid.ofRows
private theorem box27034_6_gram261_left_eq : splitChild? row27034Orientation.signs box27034_6_gram255_right 0 0 0 6 (136507749586643) false = box27034_6_gram261_left := by decide +kernel

private def box27034_6_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram255_right 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram261_right : Option (Grid 12) := box27034_6_gram261_rightRows.map Grid.ofRows
private theorem box27034_6_gram261_right_eq : splitChild? row27034Orientation.signs box27034_6_gram255_right 0 0 0 6 (136507749586643) true = box27034_6_gram261_right := by decide +kernel

private def box27034_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram261_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_6_gram262_run0 : Option (Grid 12) := box27034_6_gram262_run0Rows.map Grid.ofRows
private theorem box27034_6_gram262_run0_eq : (box27034_6_gram261_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140)) = box27034_6_gram262_run0 := by decide +kernel

private theorem box27034_6_gram262_run : box27034_6_gram261_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140) = box27034_6_gram262_run0 :=
  box27034_6_gram262_run0_eq

private def box27034_6_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram262_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram262_left : Option (Grid 12) := box27034_6_gram262_leftRows.map Grid.ofRows
private theorem box27034_6_gram262_left_eq : splitChild? row27034Orientation.signs box27034_6_gram262_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram262_left := by decide +kernel

private def box27034_6_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram262_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram262_right : Option (Grid 12) := box27034_6_gram262_rightRows.map Grid.ofRows
private theorem box27034_6_gram262_right_eq : splitChild? row27034Orientation.signs box27034_6_gram262_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram262_right := by decide +kernel

private def box27034_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram262_left.bind (run row27034Orientation.signs 9 0xb094b9649043906292b6b496b9649364b460))).map Grid.toRows)
private def box27034_6_gram263_run0 : Option (Grid 12) := box27034_6_gram263_run0Rows.map Grid.ofRows
private theorem box27034_6_gram263_run0_eq : (box27034_6_gram262_left.bind (run row27034Orientation.signs 9 0xb094b9649043906292b6b496b9649364b460)) = box27034_6_gram263_run0 := by decide +kernel

private theorem box27034_6_gram263_run : box27034_6_gram262_left.bind (run row27034Orientation.signs 9 0xb094b9649043906292b6b496b9649364b460) = box27034_6_gram263_run0 :=
  box27034_6_gram263_run0_eq

def box27034_6_gram263 : Tree 12 := .close 9 0xb094b9649043906292b6b496b9649364b460
private theorem box27034_6_gram263_checked : box27034_6_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram262_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram263_run (by decide +kernel)

private def box27034_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram262_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140))).map Grid.toRows)
private def box27034_6_gram264_run0 : Option (Grid 12) := box27034_6_gram264_run0Rows.map Grid.ofRows
private theorem box27034_6_gram264_run0_eq : (box27034_6_gram262_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140)) = box27034_6_gram264_run0 := by decide +kernel

private theorem box27034_6_gram264_run : box27034_6_gram262_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140) = box27034_6_gram264_run0 :=
  box27034_6_gram264_run0_eq

def box27034_6_gram264 : Tree 12 := .close 12 0xb294b964926492b3b963b32142b0b460b160216063406140
private theorem box27034_6_gram264_checked : box27034_6_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram262_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram264_run (by decide +kernel)

def box27034_6_gram262 : Tree 12 := .split 9 0xb4109364b1206310321021b0b26063406140 4 6 (-136507749586644) box27034_6_gram263 box27034_6_gram264
private theorem box27034_6_gram262_checked : box27034_6_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram261_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram262_run box27034_6_gram262_left_eq box27034_6_gram262_right_eq box27034_6_gram263_checked box27034_6_gram264_checked

private def box27034_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram261_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120))).map Grid.toRows)
private def box27034_6_gram265_run0 : Option (Grid 12) := box27034_6_gram265_run0Rows.map Grid.ofRows
private theorem box27034_6_gram265_run0_eq : (box27034_6_gram261_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120)) = box27034_6_gram265_run0 := by decide +kernel

private theorem box27034_6_gram265_run : box27034_6_gram261_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120) = box27034_6_gram265_run0 :=
  box27034_6_gram265_run0_eq

def box27034_6_gram265 : Tree 12 := .close 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120
private theorem box27034_6_gram265_checked : box27034_6_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram261_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram265_run (by decide +kernel)

def box27034_6_gram261 : Tree 12 := .split 0 0x0 0 6 (136507749586643) box27034_6_gram262 box27034_6_gram265
private theorem box27034_6_gram261_checked : box27034_6_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram255_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram261_run box27034_6_gram261_left_eq box27034_6_gram261_right_eq box27034_6_gram262_checked box27034_6_gram265_checked

def box27034_6_gram255 : Tree 12 := .split 0 0x0 0 11 (88120842756980) box27034_6_gram256 box27034_6_gram261
private theorem box27034_6_gram255_checked : box27034_6_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram241_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram255_run box27034_6_gram255_left_eq box27034_6_gram255_right_eq box27034_6_gram256_checked box27034_6_gram261_checked

def box27034_6_gram241 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram242 box27034_6_gram255
private theorem box27034_6_gram241_checked : box27034_6_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram241_run box27034_6_gram241_left_eq box27034_6_gram241_right_eq box27034_6_gram242_checked box27034_6_gram255_checked

private def box27034_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram240_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram266_run0 : Option (Grid 12) := box27034_6_gram266_run0Rows.map Grid.ofRows
private theorem box27034_6_gram266_run0_eq : (box27034_6_gram240_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram266_run0 := by decide +kernel

private theorem box27034_6_gram266_run : box27034_6_gram240_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram266_run0 :=
  box27034_6_gram266_run0_eq

private def box27034_6_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram266_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram266_left : Option (Grid 12) := box27034_6_gram266_leftRows.map Grid.ofRows
private theorem box27034_6_gram266_left_eq : splitChild? row27034Orientation.signs box27034_6_gram266_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram266_left := by decide +kernel

private def box27034_6_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram266_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram266_right : Option (Grid 12) := box27034_6_gram266_rightRows.map Grid.ofRows
private theorem box27034_6_gram266_right_eq : splitChild? row27034Orientation.signs box27034_6_gram266_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram266_right := by decide +kernel

private def box27034_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram266_left.bind (run row27034Orientation.signs 12 0x614093646031614060316140643160316310b49663946140))).map Grid.toRows)
private def box27034_6_gram267_run0 : Option (Grid 12) := box27034_6_gram267_run0Rows.map Grid.ofRows
private theorem box27034_6_gram267_run0_eq : (box27034_6_gram266_left.bind (run row27034Orientation.signs 12 0x614093646031614060316140643160316310b49663946140)) = box27034_6_gram267_run0 := by decide +kernel

private theorem box27034_6_gram267_run : box27034_6_gram266_left.bind (run row27034Orientation.signs 12 0x614093646031614060316140643160316310b49663946140) = box27034_6_gram267_run0 :=
  box27034_6_gram267_run0_eq

private def box27034_6_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram267_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram267_left : Option (Grid 12) := box27034_6_gram267_leftRows.map Grid.ofRows
private theorem box27034_6_gram267_left_eq : splitChild? row27034Orientation.signs box27034_6_gram267_run0 0 0 0 11 (88120842756980) false = box27034_6_gram267_left := by decide +kernel

private def box27034_6_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram267_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram267_right : Option (Grid 12) := box27034_6_gram267_rightRows.map Grid.ofRows
private theorem box27034_6_gram267_right_eq : splitChild? row27034Orientation.signs box27034_6_gram267_run0 0 0 0 11 (88120842756980) true = box27034_6_gram267_right := by decide +kernel

private def box27034_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram267_left.bind (run row27034Orientation.signs 31 0x324032104296329693646431423192b021b0614063103210b96390639062b261602121b0b14092b642969364b963b261643121b0b460b260b140b3106310))).map Grid.toRows)
private def box27034_6_gram268_run0 : Option (Grid 12) := box27034_6_gram268_run0Rows.map Grid.ofRows
private theorem box27034_6_gram268_run0_eq : (box27034_6_gram267_left.bind (run row27034Orientation.signs 31 0x324032104296329693646431423192b021b0614063103210b96390639062b261602121b0b14092b642969364b963b261643121b0b460b260b140b3106310)) = box27034_6_gram268_run0 := by decide +kernel

private theorem box27034_6_gram268_run : box27034_6_gram267_left.bind (run row27034Orientation.signs 31 0x324032104296329693646431423192b021b0614063103210b96390639062b261602121b0b14092b642969364b963b261643121b0b460b260b140b3106310) = box27034_6_gram268_run0 :=
  box27034_6_gram268_run0_eq

def box27034_6_gram268 : Tree 12 := .close 31 0x324032104296329693646431423192b021b0614063103210b96390639062b261602121b0b14092b642969364b963b261643121b0b460b260b140b3106310
private theorem box27034_6_gram268_checked : box27034_6_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram268_run (by decide +kernel)

private def box27034_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram267_right.bind (run row27034Orientation.signs 32 0x3240321042963241643192b0614021406310429692b3b9639063906264314231602121b0b2606140b1206310321092b642969364b9636431602121b0b260b140b3106310))).map Grid.toRows)
private def box27034_6_gram269_run0 : Option (Grid 12) := box27034_6_gram269_run0Rows.map Grid.ofRows
private theorem box27034_6_gram269_run0_eq : (box27034_6_gram267_right.bind (run row27034Orientation.signs 32 0x3240321042963241643192b0614021406310429692b3b9639063906264314231602121b0b2606140b1206310321092b642969364b9636431602121b0b260b140b3106310)) = box27034_6_gram269_run0 := by decide +kernel

private def box27034_6_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram269_run0.bind (run row27034Orientation.signs 2 0x32403210))).map Grid.toRows)
private def box27034_6_gram269_run32 : Option (Grid 12) := box27034_6_gram269_run32Rows.map Grid.ofRows
private theorem box27034_6_gram269_run32_eq : (box27034_6_gram269_run0.bind (run row27034Orientation.signs 2 0x32403210)) = box27034_6_gram269_run32 := by decide +kernel

private theorem box27034_6_gram269_run : box27034_6_gram267_right.bind (run row27034Orientation.signs 34 0x3240321042963241643192b0614021406310429692b3b9639063906264314231602121b0b2606140b1206310321092b642969364b9636431602121b0b260b140b3106310) = box27034_6_gram269_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x3240321042963241643192b0614021406310429692b3b9639063906264314231602121b0b2606140b1206310321092b642969364b9636431602121b0b260b140b3106310 box27034_6_gram269_run0_eq (box27034_6_gram269_run32_eq)

def box27034_6_gram269 : Tree 12 := .close 34 0x3240321042963241643192b0614021406310429692b3b9639063906264314231602121b0b2606140b1206310321092b642969364b9636431602121b0b260b140b3106310
private theorem box27034_6_gram269_checked : box27034_6_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram267_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram269_run (by decide +kernel)

def box27034_6_gram267 : Tree 12 := .split 12 0x614093646031614060316140643160316310b49663946140 0 11 (88120842756980) box27034_6_gram268 box27034_6_gram269
private theorem box27034_6_gram267_checked : box27034_6_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram266_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram267_run box27034_6_gram267_left_eq box27034_6_gram267_right_eq box27034_6_gram268_checked box27034_6_gram269_checked

private theorem box27034_6_gram270_run : box27034_6_gram266_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram266_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram266_right

private def box27034_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram266_right 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram270_left : Option (Grid 12) := box27034_6_gram270_leftRows.map Grid.ofRows
private theorem box27034_6_gram270_left_eq : splitChild? row27034Orientation.signs box27034_6_gram266_right 0 0 0 11 (88120842756980) false = box27034_6_gram270_left := by decide +kernel

private def box27034_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram266_right 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram270_right : Option (Grid 12) := box27034_6_gram270_rightRows.map Grid.ofRows
private theorem box27034_6_gram270_right_eq : splitChild? row27034Orientation.signs box27034_6_gram266_right 0 0 0 11 (88120842756980) true = box27034_6_gram270_right := by decide +kernel

private def box27034_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram270_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_6_gram271_run0 : Option (Grid 12) := box27034_6_gram271_run0Rows.map Grid.ofRows
private theorem box27034_6_gram271_run0_eq : (box27034_6_gram270_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_6_gram271_run0 := by decide +kernel

private theorem box27034_6_gram271_run : box27034_6_gram270_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_6_gram271_run0 :=
  box27034_6_gram271_run0_eq

private def box27034_6_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram271_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram271_left : Option (Grid 12) := box27034_6_gram271_leftRows.map Grid.ofRows
private theorem box27034_6_gram271_left_eq : splitChild? row27034Orientation.signs box27034_6_gram271_run0 0 0 0 6 (183085206186909) false = box27034_6_gram271_left := by decide +kernel

private def box27034_6_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram271_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram271_right : Option (Grid 12) := box27034_6_gram271_rightRows.map Grid.ofRows
private theorem box27034_6_gram271_right_eq : splitChild? row27034Orientation.signs box27034_6_gram271_run0 0 0 0 6 (183085206186909) true = box27034_6_gram271_right := by decide +kernel

private def box27034_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram271_left.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_6_gram272_run0 : Option (Grid 12) := box27034_6_gram272_run0Rows.map Grid.ofRows
private theorem box27034_6_gram272_run0_eq : (box27034_6_gram271_left.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_6_gram272_run0 := by decide +kernel

private theorem box27034_6_gram272_run : box27034_6_gram271_left.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_6_gram272_run0 :=
  box27034_6_gram272_run0_eq

private def box27034_6_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram272_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram272_left : Option (Grid 12) := box27034_6_gram272_leftRows.map Grid.ofRows
private theorem box27034_6_gram272_left_eq : splitChild? row27034Orientation.signs box27034_6_gram272_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram272_left := by decide +kernel

private def box27034_6_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram272_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram272_right : Option (Grid 12) := box27034_6_gram272_rightRows.map Grid.ofRows
private theorem box27034_6_gram272_right_eq : splitChild? row27034Orientation.signs box27034_6_gram272_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram272_right := by decide +kernel

private def box27034_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram272_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_6_gram273_run0 : Option (Grid 12) := box27034_6_gram273_run0Rows.map Grid.ofRows
private theorem box27034_6_gram273_run0_eq : (box27034_6_gram272_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_6_gram273_run0 := by decide +kernel

private theorem box27034_6_gram273_run : box27034_6_gram272_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_6_gram273_run0 :=
  box27034_6_gram273_run0_eq

def box27034_6_gram273 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_6_gram273_checked : box27034_6_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram273_run (by decide +kernel)

private def box27034_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram272_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340))).map Grid.toRows)
private def box27034_6_gram274_run0 : Option (Grid 12) := box27034_6_gram274_run0Rows.map Grid.ofRows
private theorem box27034_6_gram274_run0_eq : (box27034_6_gram272_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340)) = box27034_6_gram274_run0 := by decide +kernel

private theorem box27034_6_gram274_run : box27034_6_gram272_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340) = box27034_6_gram274_run0 :=
  box27034_6_gram274_run0_eq

def box27034_6_gram274 : Tree 12 := .close 8 0x429692b3b96342b0b4609364b4636340
private theorem box27034_6_gram274_checked : box27034_6_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram274_run (by decide +kernel)

def box27034_6_gram272 : Tree 12 := .split 2 0xb310b260 4 6 (-136507749586644) box27034_6_gram273 box27034_6_gram274
private theorem box27034_6_gram272_checked : box27034_6_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram272_run box27034_6_gram272_left_eq box27034_6_gram272_right_eq box27034_6_gram273_checked box27034_6_gram274_checked

private def box27034_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram271_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120))).map Grid.toRows)
private def box27034_6_gram275_run0 : Option (Grid 12) := box27034_6_gram275_run0Rows.map Grid.ofRows
private theorem box27034_6_gram275_run0_eq : (box27034_6_gram271_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120)) = box27034_6_gram275_run0 := by decide +kernel

private theorem box27034_6_gram275_run : box27034_6_gram271_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120) = box27034_6_gram275_run0 :=
  box27034_6_gram275_run0_eq

private def box27034_6_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram275_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram275_left : Option (Grid 12) := box27034_6_gram275_leftRows.map Grid.ofRows
private theorem box27034_6_gram275_left_eq : splitChild? row27034Orientation.signs box27034_6_gram275_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram275_left := by decide +kernel

private def box27034_6_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram275_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram275_right : Option (Grid 12) := box27034_6_gram275_rightRows.map Grid.ofRows
private theorem box27034_6_gram275_right_eq : splitChild? row27034Orientation.signs box27034_6_gram275_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram275_right := by decide +kernel

private def box27034_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram275_left.bind (run row27034Orientation.signs 10 0x6493936232619231639493649164634163406140))).map Grid.toRows)
private def box27034_6_gram276_run0 : Option (Grid 12) := box27034_6_gram276_run0Rows.map Grid.ofRows
private theorem box27034_6_gram276_run0_eq : (box27034_6_gram275_left.bind (run row27034Orientation.signs 10 0x6493936232619231639493649164634163406140)) = box27034_6_gram276_run0 := by decide +kernel

private theorem box27034_6_gram276_run : box27034_6_gram275_left.bind (run row27034Orientation.signs 10 0x6493936232619231639493649164634163406140) = box27034_6_gram276_run0 :=
  box27034_6_gram276_run0_eq

def box27034_6_gram276 : Tree 12 := .close 10 0x6493936232619231639493649164634163406140
private theorem box27034_6_gram276_checked : box27034_6_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram275_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram276_run (by decide +kernel)

private def box27034_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram275_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_6_gram277_run0 : Option (Grid 12) := box27034_6_gram277_run0Rows.map Grid.ofRows
private theorem box27034_6_gram277_run0_eq : (box27034_6_gram275_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_6_gram277_run0 := by decide +kernel

private theorem box27034_6_gram277_run : box27034_6_gram275_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_6_gram277_run0 :=
  box27034_6_gram277_run0_eq

def box27034_6_gram277 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_6_gram277_checked : box27034_6_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram275_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram277_run (by decide +kernel)

def box27034_6_gram275 : Tree 12 := .split 7 0x4231321021b0b260b140b4606120 4 6 (-136507749586644) box27034_6_gram276 box27034_6_gram277
private theorem box27034_6_gram275_checked : box27034_6_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram271_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram275_run box27034_6_gram275_left_eq box27034_6_gram275_right_eq box27034_6_gram276_checked box27034_6_gram277_checked

def box27034_6_gram271 : Tree 12 := .split 3 0x421021b0b260 0 6 (183085206186909) box27034_6_gram272 box27034_6_gram275
private theorem box27034_6_gram271_checked : box27034_6_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram271_run box27034_6_gram271_left_eq box27034_6_gram271_right_eq box27034_6_gram272_checked box27034_6_gram275_checked

private def box27034_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram270_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram278_run0 : Option (Grid 12) := box27034_6_gram278_run0Rows.map Grid.ofRows
private theorem box27034_6_gram278_run0_eq : (box27034_6_gram270_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram278_run0 := by decide +kernel

private theorem box27034_6_gram278_run : box27034_6_gram270_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram278_run0 :=
  box27034_6_gram278_run0_eq

private def box27034_6_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram278_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram278_left : Option (Grid 12) := box27034_6_gram278_leftRows.map Grid.ofRows
private theorem box27034_6_gram278_left_eq : splitChild? row27034Orientation.signs box27034_6_gram278_run0 0 0 0 6 (183085206186909) false = box27034_6_gram278_left := by decide +kernel

private def box27034_6_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram278_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram278_right : Option (Grid 12) := box27034_6_gram278_rightRows.map Grid.ofRows
private theorem box27034_6_gram278_right_eq : splitChild? row27034Orientation.signs box27034_6_gram278_run0 0 0 0 6 (183085206186909) true = box27034_6_gram278_right := by decide +kernel

private def box27034_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram278_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_6_gram279_run0 : Option (Grid 12) := box27034_6_gram279_run0Rows.map Grid.ofRows
private theorem box27034_6_gram279_run0_eq : (box27034_6_gram278_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340)) = box27034_6_gram279_run0 := by decide +kernel

private theorem box27034_6_gram279_run : box27034_6_gram278_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340) = box27034_6_gram279_run0 :=
  box27034_6_gram279_run0_eq

private def box27034_6_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram279_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram279_left : Option (Grid 12) := box27034_6_gram279_leftRows.map Grid.ofRows
private theorem box27034_6_gram279_left_eq : splitChild? row27034Orientation.signs box27034_6_gram279_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram279_left := by decide +kernel

private def box27034_6_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram279_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram279_right : Option (Grid 12) := box27034_6_gram279_rightRows.map Grid.ofRows
private theorem box27034_6_gram279_right_eq : splitChild? row27034Orientation.signs box27034_6_gram279_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram279_right := by decide +kernel

private def box27034_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram279_left.bind (run row27034Orientation.signs 10 0x43213240429692b3b96342316394936442606340))).map Grid.toRows)
private def box27034_6_gram280_run0 : Option (Grid 12) := box27034_6_gram280_run0Rows.map Grid.ofRows
private theorem box27034_6_gram280_run0_eq : (box27034_6_gram279_left.bind (run row27034Orientation.signs 10 0x43213240429692b3b96342316394936442606340)) = box27034_6_gram280_run0 := by decide +kernel

private theorem box27034_6_gram280_run : box27034_6_gram279_left.bind (run row27034Orientation.signs 10 0x43213240429692b3b96342316394936442606340) = box27034_6_gram280_run0 :=
  box27034_6_gram280_run0_eq

def box27034_6_gram280 : Tree 12 := .close 10 0x43213240429692b3b96342316394936442606340
private theorem box27034_6_gram280_checked : box27034_6_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram280_run (by decide +kernel)

private def box27034_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram279_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_6_gram281_run0 : Option (Grid 12) := box27034_6_gram281_run0Rows.map Grid.ofRows
private theorem box27034_6_gram281_run0_eq : (box27034_6_gram279_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340)) = box27034_6_gram281_run0 := by decide +kernel

private theorem box27034_6_gram281_run : box27034_6_gram279_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340) = box27034_6_gram281_run0 :=
  box27034_6_gram281_run0_eq

def box27034_6_gram281 : Tree 12 := .close 7 0x6240429692b3b96342b0b4606340
private theorem box27034_6_gram281_checked : box27034_6_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram281_run (by decide +kernel)

def box27034_6_gram279 : Tree 12 := .split 8 0xb410b310321021b0b1209364b2606340 4 6 (-136507749586644) box27034_6_gram280 box27034_6_gram281
private theorem box27034_6_gram279_checked : box27034_6_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram279_run box27034_6_gram279_left_eq box27034_6_gram279_right_eq box27034_6_gram280_checked box27034_6_gram281_checked

private def box27034_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram278_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120))).map Grid.toRows)
private def box27034_6_gram282_run0 : Option (Grid 12) := box27034_6_gram282_run0Rows.map Grid.ofRows
private theorem box27034_6_gram282_run0_eq : (box27034_6_gram278_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120)) = box27034_6_gram282_run0 := by decide +kernel

private theorem box27034_6_gram282_run : box27034_6_gram278_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120) = box27034_6_gram282_run0 :=
  box27034_6_gram282_run0_eq

private def box27034_6_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram282_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram282_left : Option (Grid 12) := box27034_6_gram282_leftRows.map Grid.ofRows
private theorem box27034_6_gram282_left_eq : splitChild? row27034Orientation.signs box27034_6_gram282_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram282_left := by decide +kernel

private def box27034_6_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram282_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram282_right : Option (Grid 12) := box27034_6_gram282_rightRows.map Grid.ofRows
private theorem box27034_6_gram282_right_eq : splitChild? row27034Orientation.signs box27034_6_gram282_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram282_right := by decide +kernel

private def box27034_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram282_left.bind (run row27034Orientation.signs 18 0x6493936232419231214042303210429663949364916492b3b96332616341216063406140))).map Grid.toRows)
private def box27034_6_gram283_run0 : Option (Grid 12) := box27034_6_gram283_run0Rows.map Grid.ofRows
private theorem box27034_6_gram283_run0_eq : (box27034_6_gram282_left.bind (run row27034Orientation.signs 18 0x6493936232419231214042303210429663949364916492b3b96332616341216063406140)) = box27034_6_gram283_run0 := by decide +kernel

private theorem box27034_6_gram283_run : box27034_6_gram282_left.bind (run row27034Orientation.signs 18 0x6493936232419231214042303210429663949364916492b3b96332616341216063406140) = box27034_6_gram283_run0 :=
  box27034_6_gram283_run0_eq

def box27034_6_gram283 : Tree 12 := .close 18 0x6493936232419231214042303210429663949364916492b3b96332616341216063406140
private theorem box27034_6_gram283_checked : box27034_6_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram282_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram283_run (by decide +kernel)

private def box27034_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram282_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364))).map Grid.toRows)
private def box27034_6_gram284_run0 : Option (Grid 12) := box27034_6_gram284_run0Rows.map Grid.ofRows
private theorem box27034_6_gram284_run0_eq : (box27034_6_gram282_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364)) = box27034_6_gram284_run0 := by decide +kernel

private theorem box27034_6_gram284_run : box27034_6_gram282_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364) = box27034_6_gram284_run0 :=
  box27034_6_gram284_run0_eq

def box27034_6_gram284 : Tree 12 := .close 4 0x429692b3b9639364
private theorem box27034_6_gram284_checked : box27034_6_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram282_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram284_run (by decide +kernel)

def box27034_6_gram282 : Tree 12 := .split 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120 4 6 (-136507749586644) box27034_6_gram283 box27034_6_gram284
private theorem box27034_6_gram282_checked : box27034_6_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram278_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram282_run box27034_6_gram282_left_eq box27034_6_gram282_right_eq box27034_6_gram283_checked box27034_6_gram284_checked

def box27034_6_gram278 : Tree 12 := .split 1 0xb130 0 6 (183085206186909) box27034_6_gram279 box27034_6_gram282
private theorem box27034_6_gram278_checked : box27034_6_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram278_run box27034_6_gram278_left_eq box27034_6_gram278_right_eq box27034_6_gram279_checked box27034_6_gram282_checked

def box27034_6_gram270 : Tree 12 := .split 0 0x0 0 11 (88120842756980) box27034_6_gram271 box27034_6_gram278
private theorem box27034_6_gram270_checked : box27034_6_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram266_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram270_run box27034_6_gram270_left_eq box27034_6_gram270_right_eq box27034_6_gram271_checked box27034_6_gram278_checked

def box27034_6_gram266 : Tree 12 := .split 1 0x6120 4 6 (-159796477886777) box27034_6_gram267 box27034_6_gram270
private theorem box27034_6_gram266_checked : box27034_6_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram240_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram266_run box27034_6_gram266_left_eq box27034_6_gram266_right_eq box27034_6_gram267_checked box27034_6_gram270_checked

def box27034_6_gram240 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27034_6_gram241 box27034_6_gram266
private theorem box27034_6_gram240_checked : box27034_6_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram210_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram240_run box27034_6_gram240_left_eq box27034_6_gram240_right_eq box27034_6_gram241_checked box27034_6_gram266_checked

def box27034_6_gram210 : Tree 12 := .split 2 0xb4966394 0 11 (64470224410968) box27034_6_gram211 box27034_6_gram240
theorem box27034_6_gram210_checked : box27034_6_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram210_run box27034_6_gram210_left_eq box27034_6_gram210_right_eq box27034_6_gram211_checked box27034_6_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
