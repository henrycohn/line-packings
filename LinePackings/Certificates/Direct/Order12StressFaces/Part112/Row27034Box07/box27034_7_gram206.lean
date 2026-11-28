module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram205_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_7_gram206_run0 : Option (Grid 12) := box27034_7_gram206_run0Rows.map Grid.ofRows
private theorem box27034_7_gram206_run0_eq : (box27034_7_gram205_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_7_gram206_run0 := by decide +kernel

private theorem box27034_7_gram206_run : box27034_7_gram205_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_7_gram206_run0 :=
  box27034_7_gram206_run0_eq

private def box27034_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram206_run0 0 0 0 11 (65142783726486) false).map Grid.toRows)
private def box27034_7_gram206_left : Option (Grid 12) := box27034_7_gram206_leftRows.map Grid.ofRows
private theorem box27034_7_gram206_left_eq : splitChild? row27034Orientation.signs box27034_7_gram206_run0 0 0 0 11 (65142783726486) false = box27034_7_gram206_left := by decide +kernel

private def box27034_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram206_run0 0 0 0 11 (65142783726486) true).map Grid.toRows)
private def box27034_7_gram206_right : Option (Grid 12) := box27034_7_gram206_rightRows.map Grid.ofRows
private theorem box27034_7_gram206_right_eq : splitChild? row27034Orientation.signs box27034_7_gram206_run0 0 0 0 11 (65142783726486) true = box27034_7_gram206_right := by decide +kernel

private theorem box27034_7_gram207_run : box27034_7_gram206_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram206_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram206_left

private def box27034_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram206_left 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram207_left : Option (Grid 12) := box27034_7_gram207_leftRows.map Grid.ofRows
private theorem box27034_7_gram207_left_eq : splitChild? row27034Orientation.signs box27034_7_gram206_left 0 0 0 6 (160344178163677) false = box27034_7_gram207_left := by decide +kernel

private def box27034_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram206_left 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram207_right : Option (Grid 12) := box27034_7_gram207_rightRows.map Grid.ofRows
private theorem box27034_7_gram207_right_eq : splitChild? row27034Orientation.signs box27034_7_gram206_left 0 0 0 6 (160344178163677) true = box27034_7_gram207_right := by decide +kernel

private theorem box27034_7_gram208_run : box27034_7_gram207_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram207_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram207_left

private def box27034_7_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram207_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram208_left : Option (Grid 12) := box27034_7_gram208_leftRows.map Grid.ofRows
private theorem box27034_7_gram208_left_eq : splitChild? row27034Orientation.signs box27034_7_gram207_left 0 0 4 6 (-160344178163677) false = box27034_7_gram208_left := by decide +kernel

private def box27034_7_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram207_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram208_right : Option (Grid 12) := box27034_7_gram208_rightRows.map Grid.ofRows
private theorem box27034_7_gram208_right_eq : splitChild? row27034Orientation.signs box27034_7_gram207_left 0 0 4 6 (-160344178163677) true = box27034_7_gram208_right := by decide +kernel

private def box27034_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram208_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_7_gram209_run0 : Option (Grid 12) := box27034_7_gram209_run0Rows.map Grid.ofRows
private theorem box27034_7_gram209_run0_eq : (box27034_7_gram208_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_7_gram209_run0 := by decide +kernel

private theorem box27034_7_gram209_run : box27034_7_gram208_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_7_gram209_run0 :=
  box27034_7_gram209_run0_eq

private def box27034_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram209_run0 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram209_left : Option (Grid 12) := box27034_7_gram209_leftRows.map Grid.ofRows
private theorem box27034_7_gram209_left_eq : splitChild? row27034Orientation.signs box27034_7_gram209_run0 0 0 0 11 (41542685948571) false = box27034_7_gram209_left := by decide +kernel

private def box27034_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram209_run0 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram209_right : Option (Grid 12) := box27034_7_gram209_rightRows.map Grid.ofRows
private theorem box27034_7_gram209_right_eq : splitChild? row27034Orientation.signs box27034_7_gram209_run0 0 0 0 11 (41542685948571) true = box27034_7_gram209_right := by decide +kernel

private def box27034_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram209_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram210_run0 : Option (Grid 12) := box27034_7_gram210_run0Rows.map Grid.ofRows
private theorem box27034_7_gram210_run0_eq : (box27034_7_gram209_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram210_run0 := by decide +kernel

private theorem box27034_7_gram210_run : box27034_7_gram209_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram210_run0 :=
  box27034_7_gram210_run0_eq

private def box27034_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram210_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram210_left : Option (Grid 12) := box27034_7_gram210_leftRows.map Grid.ofRows
private theorem box27034_7_gram210_left_eq : splitChild? row27034Orientation.signs box27034_7_gram210_run0 0 0 0 6 (137144582048527) false = box27034_7_gram210_left := by decide +kernel

private def box27034_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram210_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram210_right : Option (Grid 12) := box27034_7_gram210_rightRows.map Grid.ofRows
private theorem box27034_7_gram210_right_eq : splitChild? row27034Orientation.signs box27034_7_gram210_run0 0 0 0 6 (137144582048527) true = box27034_7_gram210_right := by decide +kernel

private def box27034_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram210_left.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_7_gram211_run0 : Option (Grid 12) := box27034_7_gram211_run0Rows.map Grid.ofRows
private theorem box27034_7_gram211_run0_eq : (box27034_7_gram210_left.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_7_gram211_run0 := by decide +kernel

private theorem box27034_7_gram211_run : box27034_7_gram210_left.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_7_gram211_run0 :=
  box27034_7_gram211_run0_eq

private def box27034_7_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram211_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram211_left : Option (Grid 12) := box27034_7_gram211_leftRows.map Grid.ofRows
private theorem box27034_7_gram211_left_eq : splitChild? row27034Orientation.signs box27034_7_gram211_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram211_left := by decide +kernel

private def box27034_7_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram211_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram211_right : Option (Grid 12) := box27034_7_gram211_rightRows.map Grid.ofRows
private theorem box27034_7_gram211_right_eq : splitChild? row27034Orientation.signs box27034_7_gram211_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram211_right := by decide +kernel

private def box27034_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram211_left.bind (run row27034Orientation.signs 7 0xb094906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram212_run0 : Option (Grid 12) := box27034_7_gram212_run0Rows.map Grid.ofRows
private theorem box27034_7_gram212_run0_eq : (box27034_7_gram211_left.bind (run row27034Orientation.signs 7 0xb094906292b092b690b4b964b460)) = box27034_7_gram212_run0 := by decide +kernel

private theorem box27034_7_gram212_run : box27034_7_gram211_left.bind (run row27034Orientation.signs 7 0xb094906292b092b690b4b964b460) = box27034_7_gram212_run0 :=
  box27034_7_gram212_run0_eq

def box27034_7_gram212 : Tree 12 := .close 7 0xb094906292b092b690b4b964b460
private theorem box27034_7_gram212_checked : box27034_7_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram211_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram212_run (by decide +kernel)

private def box27034_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram211_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram213_run0 : Option (Grid 12) := box27034_7_gram213_run0Rows.map Grid.ofRows
private theorem box27034_7_gram213_run0_eq : (box27034_7_gram211_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_7_gram213_run0 := by decide +kernel

private theorem box27034_7_gram213_run : box27034_7_gram211_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_7_gram213_run0 :=
  box27034_7_gram213_run0_eq

def box27034_7_gram213 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_7_gram213_checked : box27034_7_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram211_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram213_run (by decide +kernel)

def box27034_7_gram211 : Tree 12 := .split 2 0x90b6b260 4 6 (-183543774278827) box27034_7_gram212 box27034_7_gram213
private theorem box27034_7_gram211_checked : box27034_7_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram210_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram211_run box27034_7_gram211_left_eq box27034_7_gram211_right_eq box27034_7_gram212_checked box27034_7_gram213_checked

private def box27034_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram210_right.bind (run row27034Orientation.signs 12 0xb420429692b4429692b0906292b690b6b96442b0b460b260))).map Grid.toRows)
private def box27034_7_gram214_run0 : Option (Grid 12) := box27034_7_gram214_run0Rows.map Grid.ofRows
private theorem box27034_7_gram214_run0_eq : (box27034_7_gram210_right.bind (run row27034Orientation.signs 12 0xb420429692b4429692b0906292b690b6b96442b0b460b260)) = box27034_7_gram214_run0 := by decide +kernel

private theorem box27034_7_gram214_run : box27034_7_gram210_right.bind (run row27034Orientation.signs 12 0xb420429692b4429692b0906292b690b6b96442b0b460b260) = box27034_7_gram214_run0 :=
  box27034_7_gram214_run0_eq

def box27034_7_gram214 : Tree 12 := .close 12 0xb420429692b4429692b0906292b690b6b96442b0b460b260
private theorem box27034_7_gram214_checked : box27034_7_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram214_run (by decide +kernel)

def box27034_7_gram210 : Tree 12 := .split 1 0xb410 0 6 (137144582048527) box27034_7_gram211 box27034_7_gram214
private theorem box27034_7_gram210_checked : box27034_7_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram210_run box27034_7_gram210_left_eq box27034_7_gram210_right_eq box27034_7_gram211_checked box27034_7_gram214_checked

private def box27034_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram209_right.bind (run row27034Orientation.signs 2 0xb410b310))).map Grid.toRows)
private def box27034_7_gram215_run0 : Option (Grid 12) := box27034_7_gram215_run0Rows.map Grid.ofRows
private theorem box27034_7_gram215_run0_eq : (box27034_7_gram209_right.bind (run row27034Orientation.signs 2 0xb410b310)) = box27034_7_gram215_run0 := by decide +kernel

private theorem box27034_7_gram215_run : box27034_7_gram209_right.bind (run row27034Orientation.signs 2 0xb410b310) = box27034_7_gram215_run0 :=
  box27034_7_gram215_run0_eq

private def box27034_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram215_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram215_left : Option (Grid 12) := box27034_7_gram215_leftRows.map Grid.ofRows
private theorem box27034_7_gram215_left_eq : splitChild? row27034Orientation.signs box27034_7_gram215_run0 0 0 0 6 (137144582048527) false = box27034_7_gram215_left := by decide +kernel

private def box27034_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram215_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram215_right : Option (Grid 12) := box27034_7_gram215_rightRows.map Grid.ofRows
private theorem box27034_7_gram215_right_eq : splitChild? row27034Orientation.signs box27034_7_gram215_run0 0 0 0 6 (137144582048527) true = box27034_7_gram215_right := by decide +kernel

private def box27034_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram215_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_7_gram216_run0 : Option (Grid 12) := box27034_7_gram216_run0Rows.map Grid.ofRows
private theorem box27034_7_gram216_run0_eq : (box27034_7_gram215_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_7_gram216_run0 := by decide +kernel

private theorem box27034_7_gram216_run : box27034_7_gram215_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_7_gram216_run0 :=
  box27034_7_gram216_run0_eq

private def box27034_7_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram216_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram216_left : Option (Grid 12) := box27034_7_gram216_leftRows.map Grid.ofRows
private theorem box27034_7_gram216_left_eq : splitChild? row27034Orientation.signs box27034_7_gram216_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram216_left := by decide +kernel

private def box27034_7_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram216_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram216_right : Option (Grid 12) := box27034_7_gram216_rightRows.map Grid.ofRows
private theorem box27034_7_gram216_right_eq : splitChild? row27034Orientation.signs box27034_7_gram216_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram216_right := by decide +kernel

private def box27034_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram216_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_7_gram217_run0 : Option (Grid 12) := box27034_7_gram217_run0Rows.map Grid.ofRows
private theorem box27034_7_gram217_run0_eq : (box27034_7_gram216_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140)) = box27034_7_gram217_run0 := by decide +kernel

private theorem box27034_7_gram217_run : box27034_7_gram216_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140) = box27034_7_gram217_run0 :=
  box27034_7_gram217_run0_eq

def box27034_7_gram217 : Tree 12 := .close 13 0x3194916292b090b4b963906321b0b140b4966394936463406140
private theorem box27034_7_gram217_checked : box27034_7_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram217_run (by decide +kernel)

private def box27034_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram216_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram218_run0 : Option (Grid 12) := box27034_7_gram218_run0Rows.map Grid.ofRows
private theorem box27034_7_gram218_run0_eq : (box27034_7_gram216_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_7_gram218_run0 := by decide +kernel

private theorem box27034_7_gram218_run : box27034_7_gram216_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_7_gram218_run0 :=
  box27034_7_gram218_run0_eq

def box27034_7_gram218 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_7_gram218_checked : box27034_7_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram218_run (by decide +kernel)

def box27034_7_gram216 : Tree 12 := .split 3 0x90b69062b260 4 6 (-183543774278827) box27034_7_gram217 box27034_7_gram218
private theorem box27034_7_gram216_checked : box27034_7_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram215_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram216_run box27034_7_gram216_left_eq box27034_7_gram216_right_eq box27034_7_gram217_checked box27034_7_gram218_checked

private def box27034_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram215_right.bind (run row27034Orientation.signs 22 0x3240429692b43241423121b0b140b420429692b090b6b9639062b310321092b6b96321b0b1409364b2606340))).map Grid.toRows)
private def box27034_7_gram219_run0 : Option (Grid 12) := box27034_7_gram219_run0Rows.map Grid.ofRows
private theorem box27034_7_gram219_run0_eq : (box27034_7_gram215_right.bind (run row27034Orientation.signs 22 0x3240429692b43241423121b0b140b420429692b090b6b9639062b310321092b6b96321b0b1409364b2606340)) = box27034_7_gram219_run0 := by decide +kernel

private theorem box27034_7_gram219_run : box27034_7_gram215_right.bind (run row27034Orientation.signs 22 0x3240429692b43241423121b0b140b420429692b090b6b9639062b310321092b6b96321b0b1409364b2606340) = box27034_7_gram219_run0 :=
  box27034_7_gram219_run0_eq

def box27034_7_gram219 : Tree 12 := .close 22 0x3240429692b43241423121b0b140b420429692b090b6b9639062b310321092b6b96321b0b1409364b2606340
private theorem box27034_7_gram219_checked : box27034_7_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram215_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram219_run (by decide +kernel)

def box27034_7_gram215 : Tree 12 := .split 2 0xb410b310 0 6 (137144582048527) box27034_7_gram216 box27034_7_gram219
private theorem box27034_7_gram215_checked : box27034_7_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram215_run box27034_7_gram215_left_eq box27034_7_gram215_right_eq box27034_7_gram216_checked box27034_7_gram219_checked

def box27034_7_gram209 : Tree 12 := .split 2 0xb4966394 0 11 (41542685948571) box27034_7_gram210 box27034_7_gram215
private theorem box27034_7_gram209_checked : box27034_7_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram208_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram209_run box27034_7_gram209_left_eq box27034_7_gram209_right_eq box27034_7_gram210_checked box27034_7_gram215_checked

private theorem box27034_7_gram220_run : box27034_7_gram208_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram208_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram208_right

private def box27034_7_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram208_right 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram220_left : Option (Grid 12) := box27034_7_gram220_leftRows.map Grid.ofRows
private theorem box27034_7_gram220_left_eq : splitChild? row27034Orientation.signs box27034_7_gram208_right 0 0 0 11 (41542685948571) false = box27034_7_gram220_left := by decide +kernel

private def box27034_7_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram208_right 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram220_right : Option (Grid 12) := box27034_7_gram220_rightRows.map Grid.ofRows
private theorem box27034_7_gram220_right_eq : splitChild? row27034Orientation.signs box27034_7_gram208_right 0 0 0 11 (41542685948571) true = box27034_7_gram220_right := by decide +kernel

private def box27034_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram220_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram221_run0 : Option (Grid 12) := box27034_7_gram221_run0Rows.map Grid.ofRows
private theorem box27034_7_gram221_run0_eq : (box27034_7_gram220_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram221_run0 := by decide +kernel

private theorem box27034_7_gram221_run : box27034_7_gram220_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram221_run0 :=
  box27034_7_gram221_run0_eq

private def box27034_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram221_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram221_left : Option (Grid 12) := box27034_7_gram221_leftRows.map Grid.ofRows
private theorem box27034_7_gram221_left_eq : splitChild? row27034Orientation.signs box27034_7_gram221_run0 0 0 0 6 (137144582048527) false = box27034_7_gram221_left := by decide +kernel

private def box27034_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram221_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram221_right : Option (Grid 12) := box27034_7_gram221_rightRows.map Grid.ofRows
private theorem box27034_7_gram221_right_eq : splitChild? row27034Orientation.signs box27034_7_gram221_run0 0 0 0 6 (137144582048527) true = box27034_7_gram221_right := by decide +kernel

private def box27034_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram221_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_7_gram222_run0 : Option (Grid 12) := box27034_7_gram222_run0Rows.map Grid.ofRows
private theorem box27034_7_gram222_run0_eq : (box27034_7_gram221_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_7_gram222_run0 := by decide +kernel

private theorem box27034_7_gram222_run : box27034_7_gram221_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_7_gram222_run0 :=
  box27034_7_gram222_run0_eq

def box27034_7_gram222 : Tree 12 := .close 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_7_gram222_checked : box27034_7_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram221_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram222_run (by decide +kernel)

private def box27034_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram221_right.bind (run row27034Orientation.signs 10 0x9143936463403240631042b0b460b26061406120))).map Grid.toRows)
private def box27034_7_gram223_run0 : Option (Grid 12) := box27034_7_gram223_run0Rows.map Grid.ofRows
private theorem box27034_7_gram223_run0_eq : (box27034_7_gram221_right.bind (run row27034Orientation.signs 10 0x9143936463403240631042b0b460b26061406120)) = box27034_7_gram223_run0 := by decide +kernel

private theorem box27034_7_gram223_run : box27034_7_gram221_right.bind (run row27034Orientation.signs 10 0x9143936463403240631042b0b460b26061406120) = box27034_7_gram223_run0 :=
  box27034_7_gram223_run0_eq

private def box27034_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram223_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram223_left : Option (Grid 12) := box27034_7_gram223_leftRows.map Grid.ofRows
private theorem box27034_7_gram223_left_eq : splitChild? row27034Orientation.signs box27034_7_gram223_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram223_left := by decide +kernel

private def box27034_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram223_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram223_right : Option (Grid 12) := box27034_7_gram223_rightRows.map Grid.ofRows
private theorem box27034_7_gram223_right_eq : splitChild? row27034Orientation.signs box27034_7_gram223_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram223_right := by decide +kernel

private def box27034_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram223_left.bind (run row27034Orientation.signs 5 0x62404296923121606140))).map Grid.toRows)
private def box27034_7_gram224_run0 : Option (Grid 12) := box27034_7_gram224_run0Rows.map Grid.ofRows
private theorem box27034_7_gram224_run0_eq : (box27034_7_gram223_left.bind (run row27034Orientation.signs 5 0x62404296923121606140)) = box27034_7_gram224_run0 := by decide +kernel

private theorem box27034_7_gram224_run : box27034_7_gram223_left.bind (run row27034Orientation.signs 5 0x62404296923121606140) = box27034_7_gram224_run0 :=
  box27034_7_gram224_run0_eq

def box27034_7_gram224 : Tree 12 := .close 5 0x62404296923121606140
private theorem box27034_7_gram224_checked : box27034_7_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram223_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram224_run (by decide +kernel)

private def box27034_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram223_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_7_gram225_run0 : Option (Grid 12) := box27034_7_gram225_run0Rows.map Grid.ofRows
private theorem box27034_7_gram225_run0_eq : (box27034_7_gram223_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_7_gram225_run0 := by decide +kernel

private theorem box27034_7_gram225_run : box27034_7_gram223_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_7_gram225_run0 :=
  box27034_7_gram225_run0_eq

def box27034_7_gram225 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_7_gram225_checked : box27034_7_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram223_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram225_run (by decide +kernel)

def box27034_7_gram223 : Tree 12 := .split 10 0x9143936463403240631042b0b460b26061406120 4 6 (-137144582048528) box27034_7_gram224 box27034_7_gram225
private theorem box27034_7_gram223_checked : box27034_7_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram221_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram223_run box27034_7_gram223_left_eq box27034_7_gram223_right_eq box27034_7_gram224_checked box27034_7_gram225_checked

def box27034_7_gram221 : Tree 12 := .split 1 0xb410 0 6 (137144582048527) box27034_7_gram222 box27034_7_gram223
private theorem box27034_7_gram221_checked : box27034_7_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram220_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram221_run box27034_7_gram221_left_eq box27034_7_gram221_right_eq box27034_7_gram222_checked box27034_7_gram223_checked

private def box27034_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram220_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram226_run0 : Option (Grid 12) := box27034_7_gram226_run0Rows.map Grid.ofRows
private theorem box27034_7_gram226_run0_eq : (box27034_7_gram220_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram226_run0 := by decide +kernel

private theorem box27034_7_gram226_run : box27034_7_gram220_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram226_run0 :=
  box27034_7_gram226_run0_eq

private def box27034_7_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram226_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram226_left : Option (Grid 12) := box27034_7_gram226_leftRows.map Grid.ofRows
private theorem box27034_7_gram226_left_eq : splitChild? row27034Orientation.signs box27034_7_gram226_run0 0 0 0 6 (137144582048527) false = box27034_7_gram226_left := by decide +kernel

private def box27034_7_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram226_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram226_right : Option (Grid 12) := box27034_7_gram226_rightRows.map Grid.ofRows
private theorem box27034_7_gram226_right_eq : splitChild? row27034Orientation.signs box27034_7_gram226_run0 0 0 0 6 (137144582048527) true = box27034_7_gram226_right := by decide +kernel

private def box27034_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram226_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140))).map Grid.toRows)
private def box27034_7_gram227_run0 : Option (Grid 12) := box27034_7_gram227_run0Rows.map Grid.ofRows
private theorem box27034_7_gram227_run0_eq : (box27034_7_gram226_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140)) = box27034_7_gram227_run0 := by decide +kernel

private theorem box27034_7_gram227_run : box27034_7_gram226_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140) = box27034_7_gram227_run0 :=
  box27034_7_gram227_run0_eq

def box27034_7_gram227 : Tree 12 := .close 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140
private theorem box27034_7_gram227_checked : box27034_7_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram226_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram227_run (by decide +kernel)

private def box27034_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram226_right.bind (run row27034Orientation.signs 23 0xb094b964906292b0b460b42064204296906292b690b6b963936442b06340b410b3106310b2604260b16061406120))).map Grid.toRows)
private def box27034_7_gram228_run0 : Option (Grid 12) := box27034_7_gram228_run0Rows.map Grid.ofRows
private theorem box27034_7_gram228_run0_eq : (box27034_7_gram226_right.bind (run row27034Orientation.signs 23 0xb094b964906292b0b460b42064204296906292b690b6b963936442b06340b410b3106310b2604260b16061406120)) = box27034_7_gram228_run0 := by decide +kernel

private theorem box27034_7_gram228_run : box27034_7_gram226_right.bind (run row27034Orientation.signs 23 0xb094b964906292b0b460b42064204296906292b690b6b963936442b06340b410b3106310b2604260b16061406120) = box27034_7_gram228_run0 :=
  box27034_7_gram228_run0_eq

def box27034_7_gram228 : Tree 12 := .close 23 0xb094b964906292b0b460b42064204296906292b690b6b963936442b06340b410b3106310b2604260b16061406120
private theorem box27034_7_gram228_checked : box27034_7_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram226_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram228_run (by decide +kernel)

def box27034_7_gram226 : Tree 12 := .split 1 0xb410 0 6 (137144582048527) box27034_7_gram227 box27034_7_gram228
private theorem box27034_7_gram226_checked : box27034_7_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram220_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram226_run box27034_7_gram226_left_eq box27034_7_gram226_right_eq box27034_7_gram227_checked box27034_7_gram228_checked

def box27034_7_gram220 : Tree 12 := .split 0 0x0 0 11 (41542685948571) box27034_7_gram221 box27034_7_gram226
private theorem box27034_7_gram220_checked : box27034_7_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram208_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram220_run box27034_7_gram220_left_eq box27034_7_gram220_right_eq box27034_7_gram221_checked box27034_7_gram226_checked

def box27034_7_gram208 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram209 box27034_7_gram220
private theorem box27034_7_gram208_checked : box27034_7_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram207_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram208_run box27034_7_gram208_left_eq box27034_7_gram208_right_eq box27034_7_gram209_checked box27034_7_gram220_checked

private def box27034_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram207_right.bind (run row27034Orientation.signs 3 0xb140b4606120))).map Grid.toRows)
private def box27034_7_gram229_run0 : Option (Grid 12) := box27034_7_gram229_run0Rows.map Grid.ofRows
private theorem box27034_7_gram229_run0_eq : (box27034_7_gram207_right.bind (run row27034Orientation.signs 3 0xb140b4606120)) = box27034_7_gram229_run0 := by decide +kernel

private theorem box27034_7_gram229_run : box27034_7_gram207_right.bind (run row27034Orientation.signs 3 0xb140b4606120) = box27034_7_gram229_run0 :=
  box27034_7_gram229_run0_eq

private def box27034_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram229_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram229_left : Option (Grid 12) := box27034_7_gram229_leftRows.map Grid.ofRows
private theorem box27034_7_gram229_left_eq : splitChild? row27034Orientation.signs box27034_7_gram229_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram229_left := by decide +kernel

private def box27034_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram229_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram229_right : Option (Grid 12) := box27034_7_gram229_rightRows.map Grid.ofRows
private theorem box27034_7_gram229_right_eq : splitChild? row27034Orientation.signs box27034_7_gram229_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram229_right := by decide +kernel

private def box27034_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram229_left.bind (run row27034Orientation.signs 32 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231423121b0b1406140631032109364916460b2b062b261643121b0b460b1406140631060b2b062b261b4602160b1406140639460b2b062b261b460426021606140))).map Grid.toRows)
private def box27034_7_gram230_run0 : Option (Grid 12) := box27034_7_gram230_run0Rows.map Grid.ofRows
private theorem box27034_7_gram230_run0_eq : (box27034_7_gram229_left.bind (run row27034Orientation.signs 32 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231423121b0b1406140631032109364916460b2b062b261643121b0b460b1406140631060b2b062b261b4602160b1406140639460b2b062b261b460426021606140)) = box27034_7_gram230_run0 := by decide +kernel

private def box27034_7_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram230_run0.bind (run row27034Orientation.signs 15 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231))).map Grid.toRows)
private def box27034_7_gram230_run32 : Option (Grid 12) := box27034_7_gram230_run32Rows.map Grid.ofRows
private theorem box27034_7_gram230_run32_eq : (box27034_7_gram230_run0.bind (run row27034Orientation.signs 15 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231)) = box27034_7_gram230_run32 := by decide +kernel

private theorem box27034_7_gram230_run : box27034_7_gram229_left.bind (run row27034Orientation.signs 47 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231423121b0b1406140631032109364916460b2b062b261643121b0b460b1406140631060b2b062b261b4602160b1406140639460b2b062b261b460426021606140) = box27034_7_gram230_run32 :=
  run_from_eq row27034Orientation.signs 32 15 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231423121b0b1406140631032109364916460b2b062b261643121b0b460b1406140631060b2b062b261b4602160b1406140639460b2b062b261b460426021606140 box27034_7_gram230_run0_eq (box27034_7_gram230_run32_eq)

def box27034_7_gram230 : Tree 12 := .close 47 0x4032423121b0b2403240b140b420b410321042963296b062b26164319231423121b0b1406140631032109364916460b2b062b261643121b0b460b1406140631060b2b062b261b4602160b1406140639460b2b062b261b460426021606140
private theorem box27034_7_gram230_checked : box27034_7_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram229_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram230_run (by decide +kernel)

private theorem box27034_7_gram231_run : box27034_7_gram229_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram229_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram229_right

private def box27034_7_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram229_right 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram231_left : Option (Grid 12) := box27034_7_gram231_leftRows.map Grid.ofRows
private theorem box27034_7_gram231_left_eq : splitChild? row27034Orientation.signs box27034_7_gram229_right 0 0 0 6 (183543774278826) false = box27034_7_gram231_left := by decide +kernel

private def box27034_7_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram229_right 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram231_right : Option (Grid 12) := box27034_7_gram231_rightRows.map Grid.ofRows
private theorem box27034_7_gram231_right_eq : splitChild? row27034Orientation.signs box27034_7_gram229_right 0 0 0 6 (183543774278826) true = box27034_7_gram231_right := by decide +kernel

private def box27034_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram231_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_7_gram232_run0 : Option (Grid 12) := box27034_7_gram232_run0Rows.map Grid.ofRows
private theorem box27034_7_gram232_run0_eq : (box27034_7_gram231_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_7_gram232_run0 := by decide +kernel

private theorem box27034_7_gram232_run : box27034_7_gram231_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_7_gram232_run0 :=
  box27034_7_gram232_run0_eq

private def box27034_7_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram232_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram232_left : Option (Grid 12) := box27034_7_gram232_leftRows.map Grid.ofRows
private theorem box27034_7_gram232_left_eq : splitChild? row27034Orientation.signs box27034_7_gram232_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram232_left := by decide +kernel

private def box27034_7_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram232_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram232_right : Option (Grid 12) := box27034_7_gram232_rightRows.map Grid.ofRows
private theorem box27034_7_gram232_right_eq : splitChild? row27034Orientation.signs box27034_7_gram232_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram232_right := by decide +kernel

private def box27034_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram232_left.bind (run row27034Orientation.signs 12 0x324042304296329692313210914393646394216063406140))).map Grid.toRows)
private def box27034_7_gram233_run0 : Option (Grid 12) := box27034_7_gram233_run0Rows.map Grid.ofRows
private theorem box27034_7_gram233_run0_eq : (box27034_7_gram232_left.bind (run row27034Orientation.signs 12 0x324042304296329692313210914393646394216063406140)) = box27034_7_gram233_run0 := by decide +kernel

private theorem box27034_7_gram233_run : box27034_7_gram232_left.bind (run row27034Orientation.signs 12 0x324042304296329692313210914393646394216063406140) = box27034_7_gram233_run0 :=
  box27034_7_gram233_run0_eq

def box27034_7_gram233 : Tree 12 := .close 12 0x324042304296329692313210914393646394216063406140
private theorem box27034_7_gram233_checked : box27034_7_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram232_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram233_run (by decide +kernel)

private def box27034_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram232_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_7_gram234_run0 : Option (Grid 12) := box27034_7_gram234_run0Rows.map Grid.ofRows
private theorem box27034_7_gram234_run0_eq : (box27034_7_gram232_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140)) = box27034_7_gram234_run0 := by decide +kernel

private theorem box27034_7_gram234_run : box27034_7_gram232_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140) = box27034_7_gram234_run0 :=
  box27034_7_gram234_run0_eq

def box27034_7_gram234 : Tree 12 := .close 10 0x6420429692313210936491644260216063406140
private theorem box27034_7_gram234_checked : box27034_7_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram234_run (by decide +kernel)

def box27034_7_gram232 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-137144582048528) box27034_7_gram233 box27034_7_gram234
private theorem box27034_7_gram232_checked : box27034_7_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram231_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram232_run box27034_7_gram232_left_eq box27034_7_gram232_right_eq box27034_7_gram233_checked box27034_7_gram234_checked

private def box27034_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram231_right.bind (run row27034Orientation.signs 25 0x429692b492b3b96342b0b410b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_7_gram235_run0 : Option (Grid 12) := box27034_7_gram235_run0Rows.map Grid.ofRows
private theorem box27034_7_gram235_run0_eq : (box27034_7_gram231_right.bind (run row27034Orientation.signs 25 0x429692b492b3b96342b0b410b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120)) = box27034_7_gram235_run0 := by decide +kernel

private theorem box27034_7_gram235_run : box27034_7_gram231_right.bind (run row27034Orientation.signs 25 0x429692b492b3b96342b0b410b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120) = box27034_7_gram235_run0 :=
  box27034_7_gram235_run0_eq

def box27034_7_gram235 : Tree 12 := .close 25 0x429692b492b3b96342b0b410b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120
private theorem box27034_7_gram235_checked : box27034_7_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram231_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram235_run (by decide +kernel)

def box27034_7_gram231 : Tree 12 := .split 0 0x0 0 6 (183543774278826) box27034_7_gram232 box27034_7_gram235
private theorem box27034_7_gram231_checked : box27034_7_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram229_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram231_run box27034_7_gram231_left_eq box27034_7_gram231_right_eq box27034_7_gram232_checked box27034_7_gram235_checked

def box27034_7_gram229 : Tree 12 := .split 3 0xb140b4606120 4 6 (-160344178163677) box27034_7_gram230 box27034_7_gram231
private theorem box27034_7_gram229_checked : box27034_7_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram207_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram229_run box27034_7_gram229_left_eq box27034_7_gram229_right_eq box27034_7_gram230_checked box27034_7_gram231_checked

def box27034_7_gram207 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box27034_7_gram208 box27034_7_gram229
private theorem box27034_7_gram207_checked : box27034_7_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram207_run box27034_7_gram207_left_eq box27034_7_gram207_right_eq box27034_7_gram208_checked box27034_7_gram229_checked

private def box27034_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram206_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_7_gram236_run0 : Option (Grid 12) := box27034_7_gram236_run0Rows.map Grid.ofRows
private theorem box27034_7_gram236_run0_eq : (box27034_7_gram206_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_7_gram236_run0 := by decide +kernel

private theorem box27034_7_gram236_run : box27034_7_gram206_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_7_gram236_run0 :=
  box27034_7_gram236_run0_eq

private def box27034_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram236_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram236_left : Option (Grid 12) := box27034_7_gram236_leftRows.map Grid.ofRows
private theorem box27034_7_gram236_left_eq : splitChild? row27034Orientation.signs box27034_7_gram236_run0 0 0 0 6 (160344178163677) false = box27034_7_gram236_left := by decide +kernel

private def box27034_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram236_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram236_right : Option (Grid 12) := box27034_7_gram236_rightRows.map Grid.ofRows
private theorem box27034_7_gram236_right_eq : splitChild? row27034Orientation.signs box27034_7_gram236_run0 0 0 0 6 (160344178163677) true = box27034_7_gram236_right := by decide +kernel

private theorem box27034_7_gram237_run : box27034_7_gram236_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram236_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram236_left

private def box27034_7_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram236_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram237_left : Option (Grid 12) := box27034_7_gram237_leftRows.map Grid.ofRows
private theorem box27034_7_gram237_left_eq : splitChild? row27034Orientation.signs box27034_7_gram236_left 0 0 4 6 (-160344178163677) false = box27034_7_gram237_left := by decide +kernel

private def box27034_7_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram236_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram237_right : Option (Grid 12) := box27034_7_gram237_rightRows.map Grid.ofRows
private theorem box27034_7_gram237_right_eq : splitChild? row27034Orientation.signs box27034_7_gram236_left 0 0 4 6 (-160344178163677) true = box27034_7_gram237_right := by decide +kernel

private def box27034_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram237_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_7_gram238_run0 : Option (Grid 12) := box27034_7_gram238_run0Rows.map Grid.ofRows
private theorem box27034_7_gram238_run0_eq : (box27034_7_gram237_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_7_gram238_run0 := by decide +kernel

private theorem box27034_7_gram238_run : box27034_7_gram237_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_7_gram238_run0 :=
  box27034_7_gram238_run0_eq

private def box27034_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram238_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram238_left : Option (Grid 12) := box27034_7_gram238_leftRows.map Grid.ofRows
private theorem box27034_7_gram238_left_eq : splitChild? row27034Orientation.signs box27034_7_gram238_run0 0 0 0 11 (88742881504401) false = box27034_7_gram238_left := by decide +kernel

private def box27034_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram238_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram238_right : Option (Grid 12) := box27034_7_gram238_rightRows.map Grid.ofRows
private theorem box27034_7_gram238_right_eq : splitChild? row27034Orientation.signs box27034_7_gram238_run0 0 0 0 11 (88742881504401) true = box27034_7_gram238_right := by decide +kernel

private def box27034_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram238_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_7_gram239_run0 : Option (Grid 12) := box27034_7_gram239_run0Rows.map Grid.ofRows
private theorem box27034_7_gram239_run0_eq : (box27034_7_gram238_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_7_gram239_run0 := by decide +kernel

private theorem box27034_7_gram239_run : box27034_7_gram238_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_7_gram239_run0 :=
  box27034_7_gram239_run0_eq

private def box27034_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram239_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram239_left : Option (Grid 12) := box27034_7_gram239_leftRows.map Grid.ofRows
private theorem box27034_7_gram239_left_eq : splitChild? row27034Orientation.signs box27034_7_gram239_run0 0 0 0 6 (137144582048527) false = box27034_7_gram239_left := by decide +kernel

private def box27034_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram239_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram239_right : Option (Grid 12) := box27034_7_gram239_rightRows.map Grid.ofRows
private theorem box27034_7_gram239_right_eq : splitChild? row27034Orientation.signs box27034_7_gram239_run0 0 0 0 6 (137144582048527) true = box27034_7_gram239_right := by decide +kernel

private def box27034_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram239_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram240_run0 : Option (Grid 12) := box27034_7_gram240_run0Rows.map Grid.ofRows
private theorem box27034_7_gram240_run0_eq : (box27034_7_gram239_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram240_run0 := by decide +kernel

private theorem box27034_7_gram240_run : box27034_7_gram239_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram240_run0 :=
  box27034_7_gram240_run0_eq

private def box27034_7_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram240_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram240_left : Option (Grid 12) := box27034_7_gram240_leftRows.map Grid.ofRows
private theorem box27034_7_gram240_left_eq : splitChild? row27034Orientation.signs box27034_7_gram240_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram240_left := by decide +kernel

private def box27034_7_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram240_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram240_right : Option (Grid 12) := box27034_7_gram240_rightRows.map Grid.ofRows
private theorem box27034_7_gram240_right_eq : splitChild? row27034Orientation.signs box27034_7_gram240_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram240_right := by decide +kernel

private def box27034_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram240_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_7_gram241_run0 : Option (Grid 12) := box27034_7_gram241_run0Rows.map Grid.ofRows
private theorem box27034_7_gram241_run0_eq : (box27034_7_gram240_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340)) = box27034_7_gram241_run0 := by decide +kernel

private theorem box27034_7_gram241_run : box27034_7_gram240_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340) = box27034_7_gram241_run0 :=
  box27034_7_gram241_run0_eq

def box27034_7_gram241 : Tree 12 := .close 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340
private theorem box27034_7_gram241_checked : box27034_7_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram240_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram241_run (by decide +kernel)

private def box27034_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram240_right.bind (run row27034Orientation.signs 14 0x209692b490b4b9639063906242b0b460b410b3109364b16063406140))).map Grid.toRows)
private def box27034_7_gram242_run0 : Option (Grid 12) := box27034_7_gram242_run0Rows.map Grid.ofRows
private theorem box27034_7_gram242_run0_eq : (box27034_7_gram240_right.bind (run row27034Orientation.signs 14 0x209692b490b4b9639063906242b0b460b410b3109364b16063406140)) = box27034_7_gram242_run0 := by decide +kernel

private theorem box27034_7_gram242_run : box27034_7_gram240_right.bind (run row27034Orientation.signs 14 0x209692b490b4b9639063906242b0b460b410b3109364b16063406140) = box27034_7_gram242_run0 :=
  box27034_7_gram242_run0_eq

def box27034_7_gram242 : Tree 12 := .close 14 0x209692b490b4b9639063906242b0b460b410b3109364b16063406140
private theorem box27034_7_gram242_checked : box27034_7_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram242_run (by decide +kernel)

def box27034_7_gram240 : Tree 12 := .split 1 0xb260 4 6 (-183543774278827) box27034_7_gram241 box27034_7_gram242
private theorem box27034_7_gram240_checked : box27034_7_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram239_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram240_run box27034_7_gram240_left_eq box27034_7_gram240_right_eq box27034_7_gram241_checked box27034_7_gram242_checked

private def box27034_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram239_right.bind (run row27034Orientation.signs 8 0xb31092b6b9633210936421b0b2606340))).map Grid.toRows)
private def box27034_7_gram243_run0 : Option (Grid 12) := box27034_7_gram243_run0Rows.map Grid.ofRows
private theorem box27034_7_gram243_run0_eq : (box27034_7_gram239_right.bind (run row27034Orientation.signs 8 0xb31092b6b9633210936421b0b2606340)) = box27034_7_gram243_run0 := by decide +kernel

private theorem box27034_7_gram243_run : box27034_7_gram239_right.bind (run row27034Orientation.signs 8 0xb31092b6b9633210936421b0b2606340) = box27034_7_gram243_run0 :=
  box27034_7_gram243_run0_eq

private def box27034_7_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram243_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram243_left : Option (Grid 12) := box27034_7_gram243_leftRows.map Grid.ofRows
private theorem box27034_7_gram243_left_eq : splitChild? row27034Orientation.signs box27034_7_gram243_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram243_left := by decide +kernel

private def box27034_7_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram243_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram243_right : Option (Grid 12) := box27034_7_gram243_rightRows.map Grid.ofRows
private theorem box27034_7_gram243_right_eq : splitChild? row27034Orientation.signs box27034_7_gram243_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram243_right := by decide +kernel

private def box27034_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram243_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340))).map Grid.toRows)
private def box27034_7_gram244_run0 : Option (Grid 12) := box27034_7_gram244_run0Rows.map Grid.ofRows
private theorem box27034_7_gram244_run0_eq : (box27034_7_gram243_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340)) = box27034_7_gram244_run0 := by decide +kernel

private theorem box27034_7_gram244_run : box27034_7_gram243_left.bind (run row27034Orientation.signs 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340) = box27034_7_gram244_run0 :=
  box27034_7_gram244_run0_eq

def box27034_7_gram244 : Tree 12 := .close 16 0x42304296329692b4936492b3b963b463423121b0b140b4964296639493646340
private theorem box27034_7_gram244_checked : box27034_7_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram244_run (by decide +kernel)

private def box27034_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram243_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364))).map Grid.toRows)
private def box27034_7_gram245_run0 : Option (Grid 12) := box27034_7_gram245_run0Rows.map Grid.ofRows
private theorem box27034_7_gram245_run0_eq : (box27034_7_gram243_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364)) = box27034_7_gram245_run0 := by decide +kernel

private theorem box27034_7_gram245_run : box27034_7_gram243_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364) = box27034_7_gram245_run0 :=
  box27034_7_gram245_run0_eq

def box27034_7_gram245 : Tree 12 := .close 5 0x429692b3b96342319364
private theorem box27034_7_gram245_checked : box27034_7_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram243_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram245_run (by decide +kernel)

def box27034_7_gram243 : Tree 12 := .split 8 0xb31092b6b9633210936421b0b2606340 4 6 (-183543774278827) box27034_7_gram244 box27034_7_gram245
private theorem box27034_7_gram243_checked : box27034_7_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram239_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram243_run box27034_7_gram243_left_eq box27034_7_gram243_right_eq box27034_7_gram244_checked box27034_7_gram245_checked

def box27034_7_gram239 : Tree 12 := .split 1 0xb140 0 6 (137144582048527) box27034_7_gram240 box27034_7_gram243
private theorem box27034_7_gram239_checked : box27034_7_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram238_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram239_run box27034_7_gram239_left_eq box27034_7_gram239_right_eq box27034_7_gram240_checked box27034_7_gram243_checked

private def box27034_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram238_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_7_gram246_run0 : Option (Grid 12) := box27034_7_gram246_run0Rows.map Grid.ofRows
private theorem box27034_7_gram246_run0_eq : (box27034_7_gram238_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_7_gram246_run0 := by decide +kernel

private theorem box27034_7_gram246_run : box27034_7_gram238_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_7_gram246_run0 :=
  box27034_7_gram246_run0_eq

private def box27034_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram246_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram246_left : Option (Grid 12) := box27034_7_gram246_leftRows.map Grid.ofRows
private theorem box27034_7_gram246_left_eq : splitChild? row27034Orientation.signs box27034_7_gram246_run0 0 0 0 6 (137144582048527) false = box27034_7_gram246_left := by decide +kernel

private def box27034_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram246_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram246_right : Option (Grid 12) := box27034_7_gram246_rightRows.map Grid.ofRows
private theorem box27034_7_gram246_right_eq : splitChild? row27034Orientation.signs box27034_7_gram246_run0 0 0 0 6 (137144582048527) true = box27034_7_gram246_right := by decide +kernel

private def box27034_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram246_left.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_7_gram247_run0 : Option (Grid 12) := box27034_7_gram247_run0Rows.map Grid.ofRows
private theorem box27034_7_gram247_run0_eq : (box27034_7_gram246_left.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340)) = box27034_7_gram247_run0 := by decide +kernel

private theorem box27034_7_gram247_run : box27034_7_gram246_left.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340) = box27034_7_gram247_run0 :=
  box27034_7_gram247_run0_eq

private def box27034_7_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram247_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram247_left : Option (Grid 12) := box27034_7_gram247_leftRows.map Grid.ofRows
private theorem box27034_7_gram247_left_eq : splitChild? row27034Orientation.signs box27034_7_gram247_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram247_left := by decide +kernel

private def box27034_7_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram247_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram247_right : Option (Grid 12) := box27034_7_gram247_rightRows.map Grid.ofRows
private theorem box27034_7_gram247_right_eq : splitChild? row27034Orientation.signs box27034_7_gram247_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram247_right := by decide +kernel

private def box27034_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram247_left.bind (run row27034Orientation.signs 16 0x43213240429692b492b3b963423121b0b140b49642966394936492b3b9636340))).map Grid.toRows)
private def box27034_7_gram248_run0 : Option (Grid 12) := box27034_7_gram248_run0Rows.map Grid.ofRows
private theorem box27034_7_gram248_run0_eq : (box27034_7_gram247_left.bind (run row27034Orientation.signs 16 0x43213240429692b492b3b963423121b0b140b49642966394936492b3b9636340)) = box27034_7_gram248_run0 := by decide +kernel

private theorem box27034_7_gram248_run : box27034_7_gram247_left.bind (run row27034Orientation.signs 16 0x43213240429692b492b3b963423121b0b140b49642966394936492b3b9636340) = box27034_7_gram248_run0 :=
  box27034_7_gram248_run0_eq

def box27034_7_gram248 : Tree 12 := .close 16 0x43213240429692b492b3b963423121b0b140b49642966394936492b3b9636340
private theorem box27034_7_gram248_checked : box27034_7_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram247_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram248_run (by decide +kernel)

private def box27034_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram247_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340))).map Grid.toRows)
private def box27034_7_gram249_run0 : Option (Grid 12) := box27034_7_gram249_run0Rows.map Grid.ofRows
private theorem box27034_7_gram249_run0_eq : (box27034_7_gram247_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340)) = box27034_7_gram249_run0 := by decide +kernel

private theorem box27034_7_gram249_run : box27034_7_gram247_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340) = box27034_7_gram249_run0 :=
  box27034_7_gram249_run0_eq

def box27034_7_gram249 : Tree 12 := .close 6 0x6240429692b3b96342606340
private theorem box27034_7_gram249_checked : box27034_7_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram249_run (by decide +kernel)

def box27034_7_gram247 : Tree 12 := .split 9 0x4231b410b310b1203210936421b0b2606340 4 6 (-183543774278827) box27034_7_gram248 box27034_7_gram249
private theorem box27034_7_gram247_checked : box27034_7_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram246_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram247_run box27034_7_gram247_left_eq box27034_7_gram247_right_eq box27034_7_gram248_checked box27034_7_gram249_checked

private def box27034_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram246_right.bind (run row27034Orientation.signs 21 0x3240429692b4b9633241b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_7_gram250_run0 : Option (Grid 12) := box27034_7_gram250_run0Rows.map Grid.ofRows
private theorem box27034_7_gram250_run0_eq : (box27034_7_gram246_right.bind (run row27034Orientation.signs 21 0x3240429692b4b9633241b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120)) = box27034_7_gram250_run0 := by decide +kernel

private theorem box27034_7_gram250_run : box27034_7_gram246_right.bind (run row27034Orientation.signs 21 0x3240429692b4b9633241b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120) = box27034_7_gram250_run0 :=
  box27034_7_gram250_run0_eq

def box27034_7_gram250 : Tree 12 := .close 21 0x3240429692b4b9633241b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120
private theorem box27034_7_gram250_checked : box27034_7_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram250_run (by decide +kernel)

def box27034_7_gram246 : Tree 12 := .split 1 0xb140 0 6 (137144582048527) box27034_7_gram247 box27034_7_gram250
private theorem box27034_7_gram246_checked : box27034_7_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram246_run box27034_7_gram246_left_eq box27034_7_gram246_right_eq box27034_7_gram247_checked box27034_7_gram250_checked

def box27034_7_gram238 : Tree 12 := .split 3 0xb49642966394 0 11 (88742881504401) box27034_7_gram239 box27034_7_gram246
private theorem box27034_7_gram238_checked : box27034_7_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram237_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram238_run box27034_7_gram238_left_eq box27034_7_gram238_right_eq box27034_7_gram239_checked box27034_7_gram246_checked

private theorem box27034_7_gram251_run : box27034_7_gram237_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram237_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram237_right

private def box27034_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram237_right 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram251_left : Option (Grid 12) := box27034_7_gram251_leftRows.map Grid.ofRows
private theorem box27034_7_gram251_left_eq : splitChild? row27034Orientation.signs box27034_7_gram237_right 0 0 0 11 (88742881504401) false = box27034_7_gram251_left := by decide +kernel

private def box27034_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram237_right 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram251_right : Option (Grid 12) := box27034_7_gram251_rightRows.map Grid.ofRows
private theorem box27034_7_gram251_right_eq : splitChild? row27034Orientation.signs box27034_7_gram237_right 0 0 0 11 (88742881504401) true = box27034_7_gram251_right := by decide +kernel

private def box27034_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram251_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram252_run0 : Option (Grid 12) := box27034_7_gram252_run0Rows.map Grid.ofRows
private theorem box27034_7_gram252_run0_eq : (box27034_7_gram251_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram252_run0 := by decide +kernel

private theorem box27034_7_gram252_run : box27034_7_gram251_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram252_run0 :=
  box27034_7_gram252_run0_eq

private def box27034_7_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram252_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram252_left : Option (Grid 12) := box27034_7_gram252_leftRows.map Grid.ofRows
private theorem box27034_7_gram252_left_eq : splitChild? row27034Orientation.signs box27034_7_gram252_run0 0 0 0 6 (137144582048527) false = box27034_7_gram252_left := by decide +kernel

private def box27034_7_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram252_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram252_right : Option (Grid 12) := box27034_7_gram252_rightRows.map Grid.ofRows
private theorem box27034_7_gram252_right_eq : splitChild? row27034Orientation.signs box27034_7_gram252_run0 0 0 0 6 (137144582048527) true = box27034_7_gram252_right := by decide +kernel

private def box27034_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram252_left.bind (run row27034Orientation.signs 3 0x93646310b260))).map Grid.toRows)
private def box27034_7_gram253_run0 : Option (Grid 12) := box27034_7_gram253_run0Rows.map Grid.ofRows
private theorem box27034_7_gram253_run0_eq : (box27034_7_gram252_left.bind (run row27034Orientation.signs 3 0x93646310b260)) = box27034_7_gram253_run0 := by decide +kernel

private theorem box27034_7_gram253_run : box27034_7_gram252_left.bind (run row27034Orientation.signs 3 0x93646310b260) = box27034_7_gram253_run0 :=
  box27034_7_gram253_run0_eq

private def box27034_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram253_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram253_left : Option (Grid 12) := box27034_7_gram253_leftRows.map Grid.ofRows
private theorem box27034_7_gram253_left_eq : splitChild? row27034Orientation.signs box27034_7_gram253_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram253_left := by decide +kernel

private def box27034_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram253_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram253_right : Option (Grid 12) := box27034_7_gram253_rightRows.map Grid.ofRows
private theorem box27034_7_gram253_right_eq : splitChild? row27034Orientation.signs box27034_7_gram253_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram253_right := by decide +kernel

private def box27034_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram253_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_7_gram254_run0 : Option (Grid 12) := box27034_7_gram254_run0Rows.map Grid.ofRows
private theorem box27034_7_gram254_run0_eq : (box27034_7_gram253_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_7_gram254_run0 := by decide +kernel

private theorem box27034_7_gram254_run : box27034_7_gram253_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_7_gram254_run0 :=
  box27034_7_gram254_run0_eq

def box27034_7_gram254 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_7_gram254_checked : box27034_7_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram253_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram254_run (by decide +kernel)

private def box27034_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram253_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340))).map Grid.toRows)
private def box27034_7_gram255_run0 : Option (Grid 12) := box27034_7_gram255_run0Rows.map Grid.ofRows
private theorem box27034_7_gram255_run0_eq : (box27034_7_gram253_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340)) = box27034_7_gram255_run0 := by decide +kernel

private theorem box27034_7_gram255_run : box27034_7_gram253_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340) = box27034_7_gram255_run0 :=
  box27034_7_gram255_run0_eq

def box27034_7_gram255 : Tree 12 := .close 9 0x209692b490b4b9649264906342b0b4606340
private theorem box27034_7_gram255_checked : box27034_7_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram255_run (by decide +kernel)

def box27034_7_gram253 : Tree 12 := .split 3 0x93646310b260 4 6 (-137144582048528) box27034_7_gram254 box27034_7_gram255
private theorem box27034_7_gram253_checked : box27034_7_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram253_run box27034_7_gram253_left_eq box27034_7_gram253_right_eq box27034_7_gram254_checked box27034_7_gram255_checked

private def box27034_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram252_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_7_gram256_run0 : Option (Grid 12) := box27034_7_gram256_run0Rows.map Grid.ofRows
private theorem box27034_7_gram256_run0_eq : (box27034_7_gram252_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120)) = box27034_7_gram256_run0 := by decide +kernel

private theorem box27034_7_gram256_run : box27034_7_gram252_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120) = box27034_7_gram256_run0 :=
  box27034_7_gram256_run0_eq

def box27034_7_gram256 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120
private theorem box27034_7_gram256_checked : box27034_7_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram256_run (by decide +kernel)

def box27034_7_gram252 : Tree 12 := .split 1 0xb410 0 6 (137144582048527) box27034_7_gram253 box27034_7_gram256
private theorem box27034_7_gram252_checked : box27034_7_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram251_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram252_run box27034_7_gram252_left_eq box27034_7_gram252_right_eq box27034_7_gram253_checked box27034_7_gram256_checked

private theorem box27034_7_gram257_run : box27034_7_gram251_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram251_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram251_right

private def box27034_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram251_right 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram257_left : Option (Grid 12) := box27034_7_gram257_leftRows.map Grid.ofRows
private theorem box27034_7_gram257_left_eq : splitChild? row27034Orientation.signs box27034_7_gram251_right 0 0 0 6 (137144582048527) false = box27034_7_gram257_left := by decide +kernel

private def box27034_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram251_right 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram257_right : Option (Grid 12) := box27034_7_gram257_rightRows.map Grid.ofRows
private theorem box27034_7_gram257_right_eq : splitChild? row27034Orientation.signs box27034_7_gram251_right 0 0 0 6 (137144582048527) true = box27034_7_gram257_right := by decide +kernel

private def box27034_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram257_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_7_gram258_run0 : Option (Grid 12) := box27034_7_gram258_run0Rows.map Grid.ofRows
private theorem box27034_7_gram258_run0_eq : (box27034_7_gram257_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140)) = box27034_7_gram258_run0 := by decide +kernel

private theorem box27034_7_gram258_run : box27034_7_gram257_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140) = box27034_7_gram258_run0 :=
  box27034_7_gram258_run0_eq

private def box27034_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram258_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram258_left : Option (Grid 12) := box27034_7_gram258_leftRows.map Grid.ofRows
private theorem box27034_7_gram258_left_eq : splitChild? row27034Orientation.signs box27034_7_gram258_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram258_left := by decide +kernel

private def box27034_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram258_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram258_right : Option (Grid 12) := box27034_7_gram258_rightRows.map Grid.ofRows
private theorem box27034_7_gram258_right_eq : splitChild? row27034Orientation.signs box27034_7_gram258_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram258_right := by decide +kernel

private def box27034_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram258_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140))).map Grid.toRows)
private def box27034_7_gram259_run0 : Option (Grid 12) := box27034_7_gram259_run0Rows.map Grid.ofRows
private theorem box27034_7_gram259_run0_eq : (box27034_7_gram258_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140)) = box27034_7_gram259_run0 := by decide +kernel

private theorem box27034_7_gram259_run : box27034_7_gram258_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140) = box27034_7_gram259_run0 :=
  box27034_7_gram259_run0_eq

def box27034_7_gram259 : Tree 12 := .close 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140
private theorem box27034_7_gram259_checked : box27034_7_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram258_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram259_run (by decide +kernel)

private def box27034_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram258_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140))).map Grid.toRows)
private def box27034_7_gram260_run0 : Option (Grid 12) := box27034_7_gram260_run0Rows.map Grid.ofRows
private theorem box27034_7_gram260_run0_eq : (box27034_7_gram258_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140)) = box27034_7_gram260_run0 := by decide +kernel

private theorem box27034_7_gram260_run : box27034_7_gram258_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140) = box27034_7_gram260_run0 :=
  box27034_7_gram260_run0_eq

def box27034_7_gram260 : Tree 12 := .close 12 0xb294b964926492b3b963b32142b0b460b160216063406140
private theorem box27034_7_gram260_checked : box27034_7_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram258_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram260_run (by decide +kernel)

def box27034_7_gram258 : Tree 12 := .split 9 0xb4109364b1206310321021b0b26063406140 4 6 (-137144582048528) box27034_7_gram259 box27034_7_gram260
private theorem box27034_7_gram258_checked : box27034_7_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram258_run box27034_7_gram258_left_eq box27034_7_gram258_right_eq box27034_7_gram259_checked box27034_7_gram260_checked

private def box27034_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram257_right.bind (run row27034Orientation.signs 14 0x429692b3b963b340936442b0b4606340b4106310b260b16061406120))).map Grid.toRows)
private def box27034_7_gram261_run0 : Option (Grid 12) := box27034_7_gram261_run0Rows.map Grid.ofRows
private theorem box27034_7_gram261_run0_eq : (box27034_7_gram257_right.bind (run row27034Orientation.signs 14 0x429692b3b963b340936442b0b4606340b4106310b260b16061406120)) = box27034_7_gram261_run0 := by decide +kernel

private theorem box27034_7_gram261_run : box27034_7_gram257_right.bind (run row27034Orientation.signs 14 0x429692b3b963b340936442b0b4606340b4106310b260b16061406120) = box27034_7_gram261_run0 :=
  box27034_7_gram261_run0_eq

def box27034_7_gram261 : Tree 12 := .close 14 0x429692b3b963b340936442b0b4606340b4106310b260b16061406120
private theorem box27034_7_gram261_checked : box27034_7_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram257_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram261_run (by decide +kernel)

def box27034_7_gram257 : Tree 12 := .split 0 0x0 0 6 (137144582048527) box27034_7_gram258 box27034_7_gram261
private theorem box27034_7_gram257_checked : box27034_7_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram251_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram257_run box27034_7_gram257_left_eq box27034_7_gram257_right_eq box27034_7_gram258_checked box27034_7_gram261_checked

def box27034_7_gram251 : Tree 12 := .split 0 0x0 0 11 (88742881504401) box27034_7_gram252 box27034_7_gram257
private theorem box27034_7_gram251_checked : box27034_7_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram237_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram251_run box27034_7_gram251_left_eq box27034_7_gram251_right_eq box27034_7_gram252_checked box27034_7_gram257_checked

def box27034_7_gram237 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram238 box27034_7_gram251
private theorem box27034_7_gram237_checked : box27034_7_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram236_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram237_run box27034_7_gram237_left_eq box27034_7_gram237_right_eq box27034_7_gram238_checked box27034_7_gram251_checked

private def box27034_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram236_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_7_gram262_run0 : Option (Grid 12) := box27034_7_gram262_run0Rows.map Grid.ofRows
private theorem box27034_7_gram262_run0_eq : (box27034_7_gram236_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram262_run0 := by decide +kernel

private theorem box27034_7_gram262_run : box27034_7_gram236_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram262_run0 :=
  box27034_7_gram262_run0_eq

private def box27034_7_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram262_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram262_left : Option (Grid 12) := box27034_7_gram262_leftRows.map Grid.ofRows
private theorem box27034_7_gram262_left_eq : splitChild? row27034Orientation.signs box27034_7_gram262_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram262_left := by decide +kernel

private def box27034_7_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram262_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram262_right : Option (Grid 12) := box27034_7_gram262_rightRows.map Grid.ofRows
private theorem box27034_7_gram262_right_eq : splitChild? row27034Orientation.signs box27034_7_gram262_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram262_right := by decide +kernel

private def box27034_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram262_left.bind (run row27034Orientation.signs 29 0xb9639063906292b642969364b96364316031b26063406140936464316031634061406431603163406140643160316340614060316140b4966394))).map Grid.toRows)
private def box27034_7_gram263_run0 : Option (Grid 12) := box27034_7_gram263_run0Rows.map Grid.ofRows
private theorem box27034_7_gram263_run0_eq : (box27034_7_gram262_left.bind (run row27034Orientation.signs 29 0xb9639063906292b642969364b96364316031b26063406140936464316031634061406431603163406140643160316340614060316140b4966394)) = box27034_7_gram263_run0 := by decide +kernel

private theorem box27034_7_gram263_run : box27034_7_gram262_left.bind (run row27034Orientation.signs 29 0xb9639063906292b642969364b96364316031b26063406140936464316031634061406431603163406140643160316340614060316140b4966394) = box27034_7_gram263_run0 :=
  box27034_7_gram263_run0_eq

private def box27034_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram263_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram263_left : Option (Grid 12) := box27034_7_gram263_leftRows.map Grid.ofRows
private theorem box27034_7_gram263_left_eq : splitChild? row27034Orientation.signs box27034_7_gram263_run0 0 0 0 11 (88742881504401) false = box27034_7_gram263_left := by decide +kernel

private def box27034_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram263_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram263_right : Option (Grid 12) := box27034_7_gram263_rightRows.map Grid.ofRows
private theorem box27034_7_gram263_right_eq : splitChild? row27034Orientation.signs box27034_7_gram263_run0 0 0 0 11 (88742881504401) true = box27034_7_gram263_right := by decide +kernel

private def box27034_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram263_left.bind (run row27034Orientation.signs 9 0x3240321042963296423192b021b0b260b140))).map Grid.toRows)
private def box27034_7_gram264_run0 : Option (Grid 12) := box27034_7_gram264_run0Rows.map Grid.ofRows
private theorem box27034_7_gram264_run0_eq : (box27034_7_gram263_left.bind (run row27034Orientation.signs 9 0x3240321042963296423192b021b0b260b140)) = box27034_7_gram264_run0 := by decide +kernel

private theorem box27034_7_gram264_run : box27034_7_gram263_left.bind (run row27034Orientation.signs 9 0x3240321042963296423192b021b0b260b140) = box27034_7_gram264_run0 :=
  box27034_7_gram264_run0_eq

def box27034_7_gram264 : Tree 12 := .close 9 0x3240321042963296423192b021b0b260b140
private theorem box27034_7_gram264_checked : box27034_7_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram264_run (by decide +kernel)

private def box27034_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram263_right.bind (run row27034Orientation.signs 12 0x324042303210429632966431423192b021b0b2606340b140))).map Grid.toRows)
private def box27034_7_gram265_run0 : Option (Grid 12) := box27034_7_gram265_run0Rows.map Grid.ofRows
private theorem box27034_7_gram265_run0_eq : (box27034_7_gram263_right.bind (run row27034Orientation.signs 12 0x324042303210429632966431423192b021b0b2606340b140)) = box27034_7_gram265_run0 := by decide +kernel

private theorem box27034_7_gram265_run : box27034_7_gram263_right.bind (run row27034Orientation.signs 12 0x324042303210429632966431423192b021b0b2606340b140) = box27034_7_gram265_run0 :=
  box27034_7_gram265_run0_eq

def box27034_7_gram265 : Tree 12 := .close 12 0x324042303210429632966431423192b021b0b2606340b140
private theorem box27034_7_gram265_checked : box27034_7_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram265_run (by decide +kernel)

def box27034_7_gram263 : Tree 12 := .split 29 0xb9639063906292b642969364b96364316031b26063406140936464316031634061406431603163406140643160316340614060316140b4966394 0 11 (88742881504401) box27034_7_gram264 box27034_7_gram265
private theorem box27034_7_gram263_checked : box27034_7_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram262_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram263_run box27034_7_gram263_left_eq box27034_7_gram263_right_eq box27034_7_gram264_checked box27034_7_gram265_checked

private theorem box27034_7_gram266_run : box27034_7_gram262_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram262_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram262_right

private def box27034_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram262_right 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram266_left : Option (Grid 12) := box27034_7_gram266_leftRows.map Grid.ofRows
private theorem box27034_7_gram266_left_eq : splitChild? row27034Orientation.signs box27034_7_gram262_right 0 0 0 11 (88742881504401) false = box27034_7_gram266_left := by decide +kernel

private def box27034_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram262_right 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram266_right : Option (Grid 12) := box27034_7_gram266_rightRows.map Grid.ofRows
private theorem box27034_7_gram266_right_eq : splitChild? row27034Orientation.signs box27034_7_gram262_right 0 0 0 11 (88742881504401) true = box27034_7_gram266_right := by decide +kernel

private def box27034_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram266_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_7_gram267_run0 : Option (Grid 12) := box27034_7_gram267_run0Rows.map Grid.ofRows
private theorem box27034_7_gram267_run0_eq : (box27034_7_gram266_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_7_gram267_run0 := by decide +kernel

private theorem box27034_7_gram267_run : box27034_7_gram266_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_7_gram267_run0 :=
  box27034_7_gram267_run0_eq

private def box27034_7_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram267_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram267_left : Option (Grid 12) := box27034_7_gram267_leftRows.map Grid.ofRows
private theorem box27034_7_gram267_left_eq : splitChild? row27034Orientation.signs box27034_7_gram267_run0 0 0 0 6 (183543774278826) false = box27034_7_gram267_left := by decide +kernel

private def box27034_7_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram267_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram267_right : Option (Grid 12) := box27034_7_gram267_rightRows.map Grid.ofRows
private theorem box27034_7_gram267_right_eq : splitChild? row27034Orientation.signs box27034_7_gram267_run0 0 0 0 6 (183543774278826) true = box27034_7_gram267_right := by decide +kernel

private def box27034_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram267_left.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_7_gram268_run0 : Option (Grid 12) := box27034_7_gram268_run0Rows.map Grid.ofRows
private theorem box27034_7_gram268_run0_eq : (box27034_7_gram267_left.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_7_gram268_run0 := by decide +kernel

private theorem box27034_7_gram268_run : box27034_7_gram267_left.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_7_gram268_run0 :=
  box27034_7_gram268_run0_eq

private def box27034_7_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram268_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram268_left : Option (Grid 12) := box27034_7_gram268_leftRows.map Grid.ofRows
private theorem box27034_7_gram268_left_eq : splitChild? row27034Orientation.signs box27034_7_gram268_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram268_left := by decide +kernel

private def box27034_7_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram268_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram268_right : Option (Grid 12) := box27034_7_gram268_rightRows.map Grid.ofRows
private theorem box27034_7_gram268_right_eq : splitChild? row27034Orientation.signs box27034_7_gram268_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram268_right := by decide +kernel

private def box27034_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram268_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_7_gram269_run0 : Option (Grid 12) := box27034_7_gram269_run0Rows.map Grid.ofRows
private theorem box27034_7_gram269_run0_eq : (box27034_7_gram268_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_7_gram269_run0 := by decide +kernel

private theorem box27034_7_gram269_run : box27034_7_gram268_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_7_gram269_run0 :=
  box27034_7_gram269_run0_eq

def box27034_7_gram269 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_7_gram269_checked : box27034_7_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram268_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram269_run (by decide +kernel)

private def box27034_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram268_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b460b4109364b16063406140))).map Grid.toRows)
private def box27034_7_gram270_run0 : Option (Grid 12) := box27034_7_gram270_run0Rows.map Grid.ofRows
private theorem box27034_7_gram270_run0_eq : (box27034_7_gram268_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b460b4109364b16063406140)) = box27034_7_gram270_run0 := by decide +kernel

private theorem box27034_7_gram270_run : box27034_7_gram268_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b460b4109364b16063406140) = box27034_7_gram270_run0 :=
  box27034_7_gram270_run0_eq

def box27034_7_gram270 : Tree 12 := .close 10 0x429692b3b96342b0b460b4109364b16063406140
private theorem box27034_7_gram270_checked : box27034_7_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram268_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram270_run (by decide +kernel)

def box27034_7_gram268 : Tree 12 := .split 2 0xb310b260 4 6 (-137144582048528) box27034_7_gram269 box27034_7_gram270
private theorem box27034_7_gram268_checked : box27034_7_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram267_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram268_run box27034_7_gram268_left_eq box27034_7_gram268_right_eq box27034_7_gram269_checked box27034_7_gram270_checked

private def box27034_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram267_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120))).map Grid.toRows)
private def box27034_7_gram271_run0 : Option (Grid 12) := box27034_7_gram271_run0Rows.map Grid.ofRows
private theorem box27034_7_gram271_run0_eq : (box27034_7_gram267_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120)) = box27034_7_gram271_run0 := by decide +kernel

private theorem box27034_7_gram271_run : box27034_7_gram267_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120) = box27034_7_gram271_run0 :=
  box27034_7_gram271_run0_eq

private def box27034_7_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram271_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram271_left : Option (Grid 12) := box27034_7_gram271_leftRows.map Grid.ofRows
private theorem box27034_7_gram271_left_eq : splitChild? row27034Orientation.signs box27034_7_gram271_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram271_left := by decide +kernel

private def box27034_7_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram271_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram271_right : Option (Grid 12) := box27034_7_gram271_rightRows.map Grid.ofRows
private theorem box27034_7_gram271_right_eq : splitChild? row27034Orientation.signs box27034_7_gram271_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram271_right := by decide +kernel

private def box27034_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram271_left.bind (run row27034Orientation.signs 21 0x904393629062326192319031602121b0b1406310321090b6639493649164634121b0b460b16063406140))).map Grid.toRows)
private def box27034_7_gram272_run0 : Option (Grid 12) := box27034_7_gram272_run0Rows.map Grid.ofRows
private theorem box27034_7_gram272_run0_eq : (box27034_7_gram271_left.bind (run row27034Orientation.signs 21 0x904393629062326192319031602121b0b1406310321090b6639493649164634121b0b460b16063406140)) = box27034_7_gram272_run0 := by decide +kernel

private theorem box27034_7_gram272_run : box27034_7_gram271_left.bind (run row27034Orientation.signs 21 0x904393629062326192319031602121b0b1406310321090b6639493649164634121b0b460b16063406140) = box27034_7_gram272_run0 :=
  box27034_7_gram272_run0_eq

def box27034_7_gram272 : Tree 12 := .close 21 0x904393629062326192319031602121b0b1406310321090b6639493649164634121b0b460b16063406140
private theorem box27034_7_gram272_checked : box27034_7_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram271_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram272_run (by decide +kernel)

private def box27034_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram271_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_7_gram273_run0 : Option (Grid 12) := box27034_7_gram273_run0Rows.map Grid.ofRows
private theorem box27034_7_gram273_run0_eq : (box27034_7_gram271_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_7_gram273_run0 := by decide +kernel

private theorem box27034_7_gram273_run : box27034_7_gram271_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_7_gram273_run0 :=
  box27034_7_gram273_run0_eq

def box27034_7_gram273 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_7_gram273_checked : box27034_7_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram271_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram273_run (by decide +kernel)

def box27034_7_gram271 : Tree 12 := .split 7 0x4231321021b0b260b140b4606120 4 6 (-137144582048528) box27034_7_gram272 box27034_7_gram273
private theorem box27034_7_gram271_checked : box27034_7_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram267_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram271_run box27034_7_gram271_left_eq box27034_7_gram271_right_eq box27034_7_gram272_checked box27034_7_gram273_checked

def box27034_7_gram267 : Tree 12 := .split 3 0x421021b0b260 0 6 (183543774278826) box27034_7_gram268 box27034_7_gram271
private theorem box27034_7_gram267_checked : box27034_7_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram266_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram267_run box27034_7_gram267_left_eq box27034_7_gram267_right_eq box27034_7_gram268_checked box27034_7_gram271_checked

private def box27034_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram266_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram274_run0 : Option (Grid 12) := box27034_7_gram274_run0Rows.map Grid.ofRows
private theorem box27034_7_gram274_run0_eq : (box27034_7_gram266_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram274_run0 := by decide +kernel

private theorem box27034_7_gram274_run : box27034_7_gram266_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram274_run0 :=
  box27034_7_gram274_run0_eq

private def box27034_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram274_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram274_left : Option (Grid 12) := box27034_7_gram274_leftRows.map Grid.ofRows
private theorem box27034_7_gram274_left_eq : splitChild? row27034Orientation.signs box27034_7_gram274_run0 0 0 0 6 (183543774278826) false = box27034_7_gram274_left := by decide +kernel

private def box27034_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram274_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram274_right : Option (Grid 12) := box27034_7_gram274_rightRows.map Grid.ofRows
private theorem box27034_7_gram274_right_eq : splitChild? row27034Orientation.signs box27034_7_gram274_run0 0 0 0 6 (183543774278826) true = box27034_7_gram274_right := by decide +kernel

private def box27034_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram274_left.bind (run row27034Orientation.signs 9 0x42b0b410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_7_gram275_run0 : Option (Grid 12) := box27034_7_gram275_run0Rows.map Grid.ofRows
private theorem box27034_7_gram275_run0_eq : (box27034_7_gram274_left.bind (run row27034Orientation.signs 9 0x42b0b410b310321021b0b1209364b2606340)) = box27034_7_gram275_run0 := by decide +kernel

private theorem box27034_7_gram275_run : box27034_7_gram274_left.bind (run row27034Orientation.signs 9 0x42b0b410b310321021b0b1209364b2606340) = box27034_7_gram275_run0 :=
  box27034_7_gram275_run0_eq

private def box27034_7_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram275_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram275_left : Option (Grid 12) := box27034_7_gram275_leftRows.map Grid.ofRows
private theorem box27034_7_gram275_left_eq : splitChild? row27034Orientation.signs box27034_7_gram275_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram275_left := by decide +kernel

private def box27034_7_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram275_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram275_right : Option (Grid 12) := box27034_7_gram275_rightRows.map Grid.ofRows
private theorem box27034_7_gram275_right_eq : splitChild? row27034Orientation.signs box27034_7_gram275_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram275_right := by decide +kernel

private def box27034_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram275_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340))).map Grid.toRows)
private def box27034_7_gram276_run0 : Option (Grid 12) := box27034_7_gram276_run0Rows.map Grid.ofRows
private theorem box27034_7_gram276_run0_eq : (box27034_7_gram275_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340)) = box27034_7_gram276_run0 := by decide +kernel

private theorem box27034_7_gram276_run : box27034_7_gram275_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340) = box27034_7_gram276_run0 :=
  box27034_7_gram276_run0_eq

def box27034_7_gram276 : Tree 12 := .close 12 0x432132403210429692b3b96321b0b140b496639493646340
private theorem box27034_7_gram276_checked : box27034_7_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram275_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram276_run (by decide +kernel)

private def box27034_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram275_right.bind (run row27034Orientation.signs 19 0xb094b96490639062b942923142b0b4602140b42042969364916492b3b963b463426063406140))).map Grid.toRows)
private def box27034_7_gram277_run0 : Option (Grid 12) := box27034_7_gram277_run0Rows.map Grid.ofRows
private theorem box27034_7_gram277_run0_eq : (box27034_7_gram275_right.bind (run row27034Orientation.signs 19 0xb094b96490639062b942923142b0b4602140b42042969364916492b3b963b463426063406140)) = box27034_7_gram277_run0 := by decide +kernel

private theorem box27034_7_gram277_run : box27034_7_gram275_right.bind (run row27034Orientation.signs 19 0xb094b96490639062b942923142b0b4602140b42042969364916492b3b963b463426063406140) = box27034_7_gram277_run0 :=
  box27034_7_gram277_run0_eq

def box27034_7_gram277 : Tree 12 := .close 19 0xb094b96490639062b942923142b0b4602140b42042969364916492b3b963b463426063406140
private theorem box27034_7_gram277_checked : box27034_7_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram275_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram277_run (by decide +kernel)

def box27034_7_gram275 : Tree 12 := .split 9 0x42b0b410b310321021b0b1209364b2606340 4 6 (-137144582048528) box27034_7_gram276 box27034_7_gram277
private theorem box27034_7_gram275_checked : box27034_7_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram274_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram275_run box27034_7_gram275_left_eq box27034_7_gram275_right_eq box27034_7_gram276_checked box27034_7_gram277_checked

private def box27034_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram274_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120))).map Grid.toRows)
private def box27034_7_gram278_run0 : Option (Grid 12) := box27034_7_gram278_run0Rows.map Grid.ofRows
private theorem box27034_7_gram278_run0_eq : (box27034_7_gram274_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120)) = box27034_7_gram278_run0 := by decide +kernel

private theorem box27034_7_gram278_run : box27034_7_gram274_right.bind (run row27034Orientation.signs 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120) = box27034_7_gram278_run0 :=
  box27034_7_gram278_run0_eq

private def box27034_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram278_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram278_left : Option (Grid 12) := box27034_7_gram278_leftRows.map Grid.ofRows
private theorem box27034_7_gram278_left_eq : splitChild? row27034Orientation.signs box27034_7_gram278_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram278_left := by decide +kernel

private def box27034_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram278_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram278_right : Option (Grid 12) := box27034_7_gram278_rightRows.map Grid.ofRows
private theorem box27034_7_gram278_right_eq : splitChild? row27034Orientation.signs box27034_7_gram278_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram278_right := by decide +kernel

private def box27034_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram278_left.bind (run row27034Orientation.signs 19 0x90439362906292319031632132402140423090b642969364916492b3b9633261634163406140))).map Grid.toRows)
private def box27034_7_gram279_run0 : Option (Grid 12) := box27034_7_gram279_run0Rows.map Grid.ofRows
private theorem box27034_7_gram279_run0_eq : (box27034_7_gram278_left.bind (run row27034Orientation.signs 19 0x90439362906292319031632132402140423090b642969364916492b3b9633261634163406140)) = box27034_7_gram279_run0 := by decide +kernel

private theorem box27034_7_gram279_run : box27034_7_gram278_left.bind (run row27034Orientation.signs 19 0x90439362906292319031632132402140423090b642969364916492b3b9633261634163406140) = box27034_7_gram279_run0 :=
  box27034_7_gram279_run0_eq

def box27034_7_gram279 : Tree 12 := .close 19 0x90439362906292319031632132402140423090b642969364916492b3b9633261634163406140
private theorem box27034_7_gram279_checked : box27034_7_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram278_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram279_run (by decide +kernel)

private def box27034_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram278_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364))).map Grid.toRows)
private def box27034_7_gram280_run0 : Option (Grid 12) := box27034_7_gram280_run0Rows.map Grid.ofRows
private theorem box27034_7_gram280_run0_eq : (box27034_7_gram278_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364)) = box27034_7_gram280_run0 := by decide +kernel

private theorem box27034_7_gram280_run : box27034_7_gram278_right.bind (run row27034Orientation.signs 4 0x429692b3b9639364) = box27034_7_gram280_run0 :=
  box27034_7_gram280_run0_eq

def box27034_7_gram280 : Tree 12 := .close 4 0x429692b3b9639364
private theorem box27034_7_gram280_checked : box27034_7_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram278_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram280_run (by decide +kernel)

def box27034_7_gram278 : Tree 12 := .split 13 0x423142b0b410b3103210936421b0b140b120b460b26063406120 4 6 (-137144582048528) box27034_7_gram279 box27034_7_gram280
private theorem box27034_7_gram278_checked : box27034_7_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram274_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram278_run box27034_7_gram278_left_eq box27034_7_gram278_right_eq box27034_7_gram279_checked box27034_7_gram280_checked

def box27034_7_gram274 : Tree 12 := .split 1 0xb130 0 6 (183543774278826) box27034_7_gram275 box27034_7_gram278
private theorem box27034_7_gram274_checked : box27034_7_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram266_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram274_run box27034_7_gram274_left_eq box27034_7_gram274_right_eq box27034_7_gram275_checked box27034_7_gram278_checked

def box27034_7_gram266 : Tree 12 := .split 0 0x0 0 11 (88742881504401) box27034_7_gram267 box27034_7_gram274
private theorem box27034_7_gram266_checked : box27034_7_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram262_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram266_run box27034_7_gram266_left_eq box27034_7_gram266_right_eq box27034_7_gram267_checked box27034_7_gram274_checked

def box27034_7_gram262 : Tree 12 := .split 1 0x6120 4 6 (-160344178163677) box27034_7_gram263 box27034_7_gram266
private theorem box27034_7_gram262_checked : box27034_7_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram236_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram262_run box27034_7_gram262_left_eq box27034_7_gram262_right_eq box27034_7_gram263_checked box27034_7_gram266_checked

def box27034_7_gram236 : Tree 12 := .split 1 0xb310 0 6 (160344178163677) box27034_7_gram237 box27034_7_gram262
private theorem box27034_7_gram236_checked : box27034_7_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram206_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram236_run box27034_7_gram236_left_eq box27034_7_gram236_right_eq box27034_7_gram237_checked box27034_7_gram262_checked

def box27034_7_gram206 : Tree 12 := .split 2 0xb4966394 0 11 (65142783726486) box27034_7_gram207 box27034_7_gram236
theorem box27034_7_gram206_checked : box27034_7_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram205_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram206_run box27034_7_gram206_left_eq box27034_7_gram206_right_eq box27034_7_gram207_checked box27034_7_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
