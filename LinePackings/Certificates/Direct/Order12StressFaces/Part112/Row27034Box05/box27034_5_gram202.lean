module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_5_gram202_run0 : Option (Grid 12) := box27034_5_gram202_run0Rows.map Grid.ofRows
private theorem box27034_5_gram202_run0_eq : (box27034_5_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_5_gram202_run0 := by decide +kernel

private theorem box27034_5_gram202_run : box27034_5_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_5_gram202_run0 :=
  box27034_5_gram202_run0_eq

private def box27034_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_run0 0 0 0 11 (63801106971717) false).map Grid.toRows)
private def box27034_5_gram202_left : Option (Grid 12) := box27034_5_gram202_leftRows.map Grid.ofRows
private theorem box27034_5_gram202_left_eq : splitChild? row27034Orientation.signs box27034_5_gram202_run0 0 0 0 11 (63801106971717) false = box27034_5_gram202_left := by decide +kernel

private def box27034_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_run0 0 0 0 11 (63801106971717) true).map Grid.toRows)
private def box27034_5_gram202_right : Option (Grid 12) := box27034_5_gram202_rightRows.map Grid.ofRows
private theorem box27034_5_gram202_right_eq : splitChild? row27034Orientation.signs box27034_5_gram202_run0 0 0 0 11 (63801106971717) true = box27034_5_gram202_right := by decide +kernel

private theorem box27034_5_gram203_run : box27034_5_gram202_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram202_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram202_left

private def box27034_5_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram203_left : Option (Grid 12) := box27034_5_gram203_leftRows.map Grid.ofRows
private theorem box27034_5_gram203_left_eq : splitChild? row27034Orientation.signs box27034_5_gram202_left 0 0 0 6 (159249262494504) false = box27034_5_gram203_left := by decide +kernel

private def box27034_5_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram203_right : Option (Grid 12) := box27034_5_gram203_rightRows.map Grid.ofRows
private theorem box27034_5_gram203_right_eq : splitChild? row27034Orientation.signs box27034_5_gram202_left 0 0 0 6 (159249262494504) true = box27034_5_gram203_right := by decide +kernel

private def box27034_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram203_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_5_gram204_run0 : Option (Grid 12) := box27034_5_gram204_run0Rows.map Grid.ofRows
private theorem box27034_5_gram204_run0_eq : (box27034_5_gram203_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_5_gram204_run0 := by decide +kernel

private theorem box27034_5_gram204_run : box27034_5_gram203_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_5_gram204_run0 :=
  box27034_5_gram204_run0_eq

private def box27034_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram204_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram204_left : Option (Grid 12) := box27034_5_gram204_leftRows.map Grid.ofRows
private theorem box27034_5_gram204_left_eq : splitChild? row27034Orientation.signs box27034_5_gram204_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram204_left := by decide +kernel

private def box27034_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram204_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram204_right : Option (Grid 12) := box27034_5_gram204_rightRows.map Grid.ofRows
private theorem box27034_5_gram204_right_eq : splitChild? row27034Orientation.signs box27034_5_gram204_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram204_right := by decide +kernel

private def box27034_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram204_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_5_gram205_run0 : Option (Grid 12) := box27034_5_gram205_run0Rows.map Grid.ofRows
private theorem box27034_5_gram205_run0_eq : (box27034_5_gram204_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_5_gram205_run0 := by decide +kernel

private theorem box27034_5_gram205_run : box27034_5_gram204_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_5_gram205_run0 :=
  box27034_5_gram205_run0_eq

private def box27034_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram205_run0 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram205_left : Option (Grid 12) := box27034_5_gram205_leftRows.map Grid.ofRows
private theorem box27034_5_gram205_left_eq : splitChild? row27034Orientation.signs box27034_5_gram205_run0 0 0 0 11 (40100541703651) false = box27034_5_gram205_left := by decide +kernel

private def box27034_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram205_run0 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram205_right : Option (Grid 12) := box27034_5_gram205_rightRows.map Grid.ofRows
private theorem box27034_5_gram205_right_eq : splitChild? row27034Orientation.signs box27034_5_gram205_run0 0 0 0 11 (40100541703651) true = box27034_5_gram205_right := by decide +kernel

private def box27034_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram205_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram206_run0 : Option (Grid 12) := box27034_5_gram206_run0Rows.map Grid.ofRows
private theorem box27034_5_gram206_run0_eq : (box27034_5_gram205_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram206_run0 := by decide +kernel

private theorem box27034_5_gram206_run : box27034_5_gram205_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram206_run0 :=
  box27034_5_gram206_run0_eq

private def box27034_5_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram206_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram206_left : Option (Grid 12) := box27034_5_gram206_leftRows.map Grid.ofRows
private theorem box27034_5_gram206_left_eq : splitChild? row27034Orientation.signs box27034_5_gram206_run0 0 0 0 6 (135871644451701) false = box27034_5_gram206_left := by decide +kernel

private def box27034_5_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram206_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram206_right : Option (Grid 12) := box27034_5_gram206_rightRows.map Grid.ofRows
private theorem box27034_5_gram206_right_eq : splitChild? row27034Orientation.signs box27034_5_gram206_run0 0 0 0 6 (135871644451701) true = box27034_5_gram206_right := by decide +kernel

private def box27034_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram206_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_5_gram207_run0 : Option (Grid 12) := box27034_5_gram207_run0Rows.map Grid.ofRows
private theorem box27034_5_gram207_run0_eq : (box27034_5_gram206_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_5_gram207_run0 := by decide +kernel

private theorem box27034_5_gram207_run : box27034_5_gram206_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_5_gram207_run0 :=
  box27034_5_gram207_run0_eq

private def box27034_5_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram207_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram207_left : Option (Grid 12) := box27034_5_gram207_leftRows.map Grid.ofRows
private theorem box27034_5_gram207_left_eq : splitChild? row27034Orientation.signs box27034_5_gram207_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram207_left := by decide +kernel

private def box27034_5_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram207_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram207_right : Option (Grid 12) := box27034_5_gram207_rightRows.map Grid.ofRows
private theorem box27034_5_gram207_right_eq : splitChild? row27034Orientation.signs box27034_5_gram207_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram207_right := by decide +kernel

private def box27034_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram207_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460))).map Grid.toRows)
private def box27034_5_gram208_run0 : Option (Grid 12) := box27034_5_gram208_run0Rows.map Grid.ofRows
private theorem box27034_5_gram208_run0_eq : (box27034_5_gram207_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460)) = box27034_5_gram208_run0 := by decide +kernel

private theorem box27034_5_gram208_run : box27034_5_gram207_left.bind (run row27034Orientation.signs 7 0xb940b410b094906292b6b964b460) = box27034_5_gram208_run0 :=
  box27034_5_gram208_run0_eq

def box27034_5_gram208 : Tree 12 := .close 7 0xb940b410b094906292b6b964b460
private theorem box27034_5_gram208_checked : box27034_5_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram207_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram208_run (by decide +kernel)

private def box27034_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram207_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram209_run0 : Option (Grid 12) := box27034_5_gram209_run0Rows.map Grid.ofRows
private theorem box27034_5_gram209_run0_eq : (box27034_5_gram207_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_5_gram209_run0 := by decide +kernel

private theorem box27034_5_gram209_run : box27034_5_gram207_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_5_gram209_run0 :=
  box27034_5_gram209_run0_eq

def box27034_5_gram209 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_5_gram209_checked : box27034_5_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram207_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram209_run (by decide +kernel)

def box27034_5_gram207 : Tree 12 := .split 3 0x90b69062b260 4 6 (-182626880537307) box27034_5_gram208 box27034_5_gram209
private theorem box27034_5_gram207_checked : box27034_5_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram206_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram207_run box27034_5_gram207_left_eq box27034_5_gram207_right_eq box27034_5_gram208_checked box27034_5_gram209_checked

private def box27034_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram206_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_5_gram210_run0 : Option (Grid 12) := box27034_5_gram210_run0Rows.map Grid.ofRows
private theorem box27034_5_gram210_run0_eq : (box27034_5_gram206_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_5_gram210_run0 := by decide +kernel

private theorem box27034_5_gram210_run : box27034_5_gram206_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_5_gram210_run0 :=
  box27034_5_gram210_run0_eq

private def box27034_5_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram210_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram210_left : Option (Grid 12) := box27034_5_gram210_leftRows.map Grid.ofRows
private theorem box27034_5_gram210_left_eq : splitChild? row27034Orientation.signs box27034_5_gram210_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram210_left := by decide +kernel

private def box27034_5_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram210_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram210_right : Option (Grid 12) := box27034_5_gram210_rightRows.map Grid.ofRows
private theorem box27034_5_gram210_right_eq : splitChild? row27034Orientation.signs box27034_5_gram210_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram210_right := by decide +kernel

private def box27034_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram210_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_5_gram211_run0 : Option (Grid 12) := box27034_5_gram211_run0Rows.map Grid.ofRows
private theorem box27034_5_gram211_run0_eq : (box27034_5_gram210_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_5_gram211_run0 := by decide +kernel

private theorem box27034_5_gram211_run : box27034_5_gram210_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_5_gram211_run0 :=
  box27034_5_gram211_run0_eq

def box27034_5_gram211 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_5_gram211_checked : box27034_5_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram210_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram211_run (by decide +kernel)

private def box27034_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram210_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964))).map Grid.toRows)
private def box27034_5_gram212_run0 : Option (Grid 12) := box27034_5_gram212_run0Rows.map Grid.ofRows
private theorem box27034_5_gram212_run0_eq : (box27034_5_gram210_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964)) = box27034_5_gram212_run0 := by decide +kernel

private theorem box27034_5_gram212_run : box27034_5_gram210_right.bind (run row27034Orientation.signs 6 0xb094906292b092b690b4b964) = box27034_5_gram212_run0 :=
  box27034_5_gram212_run0_eq

def box27034_5_gram212 : Tree 12 := .close 6 0xb094906292b092b690b4b964
private theorem box27034_5_gram212_checked : box27034_5_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram212_run (by decide +kernel)

def box27034_5_gram210 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-182626880537307) box27034_5_gram211 box27034_5_gram212
private theorem box27034_5_gram210_checked : box27034_5_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram206_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram210_run box27034_5_gram210_left_eq box27034_5_gram210_right_eq box27034_5_gram211_checked box27034_5_gram212_checked

def box27034_5_gram206 : Tree 12 := .split 1 0xb410 0 6 (135871644451701) box27034_5_gram207 box27034_5_gram210
private theorem box27034_5_gram206_checked : box27034_5_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram205_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram206_run box27034_5_gram206_left_eq box27034_5_gram206_right_eq box27034_5_gram207_checked box27034_5_gram210_checked

private def box27034_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram205_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_5_gram213_run0 : Option (Grid 12) := box27034_5_gram213_run0Rows.map Grid.ofRows
private theorem box27034_5_gram213_run0_eq : (box27034_5_gram205_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_5_gram213_run0 := by decide +kernel

private theorem box27034_5_gram213_run : box27034_5_gram205_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_5_gram213_run0 :=
  box27034_5_gram213_run0_eq

private def box27034_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram213_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram213_left : Option (Grid 12) := box27034_5_gram213_leftRows.map Grid.ofRows
private theorem box27034_5_gram213_left_eq : splitChild? row27034Orientation.signs box27034_5_gram213_run0 0 0 0 6 (135871644451701) false = box27034_5_gram213_left := by decide +kernel

private def box27034_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram213_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram213_right : Option (Grid 12) := box27034_5_gram213_rightRows.map Grid.ofRows
private theorem box27034_5_gram213_right_eq : splitChild? row27034Orientation.signs box27034_5_gram213_run0 0 0 0 6 (135871644451701) true = box27034_5_gram213_right := by decide +kernel

private def box27034_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram213_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_5_gram214_run0 : Option (Grid 12) := box27034_5_gram214_run0Rows.map Grid.ofRows
private theorem box27034_5_gram214_run0_eq : (box27034_5_gram213_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_5_gram214_run0 := by decide +kernel

private theorem box27034_5_gram214_run : box27034_5_gram213_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_5_gram214_run0 :=
  box27034_5_gram214_run0_eq

private def box27034_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram214_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram214_left : Option (Grid 12) := box27034_5_gram214_leftRows.map Grid.ofRows
private theorem box27034_5_gram214_left_eq : splitChild? row27034Orientation.signs box27034_5_gram214_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram214_left := by decide +kernel

private def box27034_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram214_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram214_right : Option (Grid 12) := box27034_5_gram214_rightRows.map Grid.ofRows
private theorem box27034_5_gram214_right_eq : splitChild? row27034Orientation.signs box27034_5_gram214_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram214_right := by decide +kernel

private def box27034_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram214_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_5_gram215_run0 : Option (Grid 12) := box27034_5_gram215_run0Rows.map Grid.ofRows
private theorem box27034_5_gram215_run0_eq : (box27034_5_gram214_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140)) = box27034_5_gram215_run0 := by decide +kernel

private theorem box27034_5_gram215_run : box27034_5_gram214_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b963906321b0b140b4966394936463406140) = box27034_5_gram215_run0 :=
  box27034_5_gram215_run0_eq

def box27034_5_gram215 : Tree 12 := .close 13 0x3194916292b090b4b963906321b0b140b4966394936463406140
private theorem box27034_5_gram215_checked : box27034_5_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram214_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram215_run (by decide +kernel)

private def box27034_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram214_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram216_run0 : Option (Grid 12) := box27034_5_gram216_run0Rows.map Grid.ofRows
private theorem box27034_5_gram216_run0_eq : (box27034_5_gram214_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_5_gram216_run0 := by decide +kernel

private theorem box27034_5_gram216_run : box27034_5_gram214_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_5_gram216_run0 :=
  box27034_5_gram216_run0_eq

def box27034_5_gram216 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_5_gram216_checked : box27034_5_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram214_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram216_run (by decide +kernel)

def box27034_5_gram214 : Tree 12 := .split 3 0x90b69062b260 4 6 (-182626880537307) box27034_5_gram215 box27034_5_gram216
private theorem box27034_5_gram214_checked : box27034_5_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram214_run box27034_5_gram214_left_eq box27034_5_gram214_right_eq box27034_5_gram215_checked box27034_5_gram216_checked

private def box27034_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram213_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b0906292b690b6b9633210936421b0b2606340))).map Grid.toRows)
private def box27034_5_gram217_run0 : Option (Grid 12) := box27034_5_gram217_run0Rows.map Grid.ofRows
private theorem box27034_5_gram217_run0_eq : (box27034_5_gram213_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b0906292b690b6b9633210936421b0b2606340)) = box27034_5_gram217_run0 := by decide +kernel

private theorem box27034_5_gram217_run : box27034_5_gram213_right.bind (run row27034Orientation.signs 19 0x3240429692b43241423121b0b140b420429692b0906292b690b6b9633210936421b0b2606340) = box27034_5_gram217_run0 :=
  box27034_5_gram217_run0_eq

def box27034_5_gram217 : Tree 12 := .close 19 0x3240429692b43241423121b0b140b420429692b0906292b690b6b9633210936421b0b2606340
private theorem box27034_5_gram217_checked : box27034_5_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram213_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram217_run (by decide +kernel)

def box27034_5_gram213 : Tree 12 := .split 3 0xb310b140b410 0 6 (135871644451701) box27034_5_gram214 box27034_5_gram217
private theorem box27034_5_gram213_checked : box27034_5_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram205_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram213_run box27034_5_gram213_left_eq box27034_5_gram213_right_eq box27034_5_gram214_checked box27034_5_gram217_checked

def box27034_5_gram205 : Tree 12 := .split 2 0xb4966394 0 11 (40100541703651) box27034_5_gram206 box27034_5_gram213
private theorem box27034_5_gram205_checked : box27034_5_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram204_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram205_run box27034_5_gram205_left_eq box27034_5_gram205_right_eq box27034_5_gram206_checked box27034_5_gram213_checked

private theorem box27034_5_gram218_run : box27034_5_gram204_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram204_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram204_right

private def box27034_5_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram204_right 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram218_left : Option (Grid 12) := box27034_5_gram218_leftRows.map Grid.ofRows
private theorem box27034_5_gram218_left_eq : splitChild? row27034Orientation.signs box27034_5_gram204_right 0 0 0 11 (40100541703651) false = box27034_5_gram218_left := by decide +kernel

private def box27034_5_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram204_right 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram218_right : Option (Grid 12) := box27034_5_gram218_rightRows.map Grid.ofRows
private theorem box27034_5_gram218_right_eq : splitChild? row27034Orientation.signs box27034_5_gram204_right 0 0 0 11 (40100541703651) true = box27034_5_gram218_right := by decide +kernel

private def box27034_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram218_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram219_run0 : Option (Grid 12) := box27034_5_gram219_run0Rows.map Grid.ofRows
private theorem box27034_5_gram219_run0_eq : (box27034_5_gram218_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram219_run0 := by decide +kernel

private theorem box27034_5_gram219_run : box27034_5_gram218_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram219_run0 :=
  box27034_5_gram219_run0_eq

private def box27034_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram219_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram219_left : Option (Grid 12) := box27034_5_gram219_leftRows.map Grid.ofRows
private theorem box27034_5_gram219_left_eq : splitChild? row27034Orientation.signs box27034_5_gram219_run0 0 0 0 6 (135871644451701) false = box27034_5_gram219_left := by decide +kernel

private def box27034_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram219_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram219_right : Option (Grid 12) := box27034_5_gram219_rightRows.map Grid.ofRows
private theorem box27034_5_gram219_right_eq : splitChild? row27034Orientation.signs box27034_5_gram219_run0 0 0 0 6 (135871644451701) true = box27034_5_gram219_right := by decide +kernel

private def box27034_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram219_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140))).map Grid.toRows)
private def box27034_5_gram220_run0 : Option (Grid 12) := box27034_5_gram220_run0Rows.map Grid.ofRows
private theorem box27034_5_gram220_run0_eq : (box27034_5_gram219_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140)) = box27034_5_gram220_run0 := by decide +kernel

private theorem box27034_5_gram220_run : box27034_5_gram219_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140) = box27034_5_gram220_run0 :=
  box27034_5_gram220_run0_eq

def box27034_5_gram220 : Tree 12 := .close 17 0x6420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140
private theorem box27034_5_gram220_checked : box27034_5_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram219_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram220_run (by decide +kernel)

private def box27034_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram219_right.bind (run row27034Orientation.signs 14 0x6240429692319143936463403240631042b0b460b260216061406120))).map Grid.toRows)
private def box27034_5_gram221_run0 : Option (Grid 12) := box27034_5_gram221_run0Rows.map Grid.ofRows
private theorem box27034_5_gram221_run0_eq : (box27034_5_gram219_right.bind (run row27034Orientation.signs 14 0x6240429692319143936463403240631042b0b460b260216061406120)) = box27034_5_gram221_run0 := by decide +kernel

private theorem box27034_5_gram221_run : box27034_5_gram219_right.bind (run row27034Orientation.signs 14 0x6240429692319143936463403240631042b0b460b260216061406120) = box27034_5_gram221_run0 :=
  box27034_5_gram221_run0_eq

def box27034_5_gram221 : Tree 12 := .close 14 0x6240429692319143936463403240631042b0b460b260216061406120
private theorem box27034_5_gram221_checked : box27034_5_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram219_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram221_run (by decide +kernel)

def box27034_5_gram219 : Tree 12 := .split 1 0xb410 0 6 (135871644451701) box27034_5_gram220 box27034_5_gram221
private theorem box27034_5_gram219_checked : box27034_5_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram218_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram219_run box27034_5_gram219_left_eq box27034_5_gram219_right_eq box27034_5_gram220_checked box27034_5_gram221_checked

private def box27034_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram218_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram222_run0 : Option (Grid 12) := box27034_5_gram222_run0Rows.map Grid.ofRows
private theorem box27034_5_gram222_run0_eq : (box27034_5_gram218_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram222_run0 := by decide +kernel

private theorem box27034_5_gram222_run : box27034_5_gram218_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram222_run0 :=
  box27034_5_gram222_run0_eq

private def box27034_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram222_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram222_left : Option (Grid 12) := box27034_5_gram222_leftRows.map Grid.ofRows
private theorem box27034_5_gram222_left_eq : splitChild? row27034Orientation.signs box27034_5_gram222_run0 0 0 0 6 (135871644451701) false = box27034_5_gram222_left := by decide +kernel

private def box27034_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram222_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram222_right : Option (Grid 12) := box27034_5_gram222_rightRows.map Grid.ofRows
private theorem box27034_5_gram222_right_eq : splitChild? row27034Orientation.signs box27034_5_gram222_run0 0 0 0 6 (135871644451701) true = box27034_5_gram222_right := by decide +kernel

private def box27034_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram222_left.bind (run row27034Orientation.signs 11 0x429692b3b3403240b964936442b0b460b26063406310))).map Grid.toRows)
private def box27034_5_gram223_run0 : Option (Grid 12) := box27034_5_gram223_run0Rows.map Grid.ofRows
private theorem box27034_5_gram223_run0_eq : (box27034_5_gram222_left.bind (run row27034Orientation.signs 11 0x429692b3b3403240b964936442b0b460b26063406310)) = box27034_5_gram223_run0 := by decide +kernel

private theorem box27034_5_gram223_run : box27034_5_gram222_left.bind (run row27034Orientation.signs 11 0x429692b3b3403240b964936442b0b460b26063406310) = box27034_5_gram223_run0 :=
  box27034_5_gram223_run0_eq

def box27034_5_gram223 : Tree 12 := .close 11 0x429692b3b3403240b964936442b0b460b26063406310
private theorem box27034_5_gram223_checked : box27034_5_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram223_run (by decide +kernel)

private def box27034_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram222_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120))).map Grid.toRows)
private def box27034_5_gram224_run0 : Option (Grid 12) := box27034_5_gram224_run0Rows.map Grid.ofRows
private theorem box27034_5_gram224_run0_eq : (box27034_5_gram222_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120)) = box27034_5_gram224_run0 := by decide +kernel

private theorem box27034_5_gram224_run : box27034_5_gram222_right.bind (run row27034Orientation.signs 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120) = box27034_5_gram224_run0 :=
  box27034_5_gram224_run0_eq

def box27034_5_gram224 : Tree 12 := .close 15 0x429692b3b963b3403240936442b0b4606340b4106310b260b16061406120
private theorem box27034_5_gram224_checked : box27034_5_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram224_run (by decide +kernel)

def box27034_5_gram222 : Tree 12 := .split 1 0xb410 0 6 (135871644451701) box27034_5_gram223 box27034_5_gram224
private theorem box27034_5_gram222_checked : box27034_5_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram218_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram222_run box27034_5_gram222_left_eq box27034_5_gram222_right_eq box27034_5_gram223_checked box27034_5_gram224_checked

def box27034_5_gram218 : Tree 12 := .split 0 0x0 0 11 (40100541703651) box27034_5_gram219 box27034_5_gram222
private theorem box27034_5_gram218_checked : box27034_5_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram204_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram218_run box27034_5_gram218_left_eq box27034_5_gram218_right_eq box27034_5_gram219_checked box27034_5_gram222_checked

def box27034_5_gram204 : Tree 12 := .split 2 0x90626140 4 6 (-159249262494504) box27034_5_gram205 box27034_5_gram218
private theorem box27034_5_gram204_checked : box27034_5_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram204_run box27034_5_gram204_left_eq box27034_5_gram204_right_eq box27034_5_gram205_checked box27034_5_gram218_checked

private def box27034_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram203_right.bind (run row27034Orientation.signs 3 0xb140b4606120))).map Grid.toRows)
private def box27034_5_gram225_run0 : Option (Grid 12) := box27034_5_gram225_run0Rows.map Grid.ofRows
private theorem box27034_5_gram225_run0_eq : (box27034_5_gram203_right.bind (run row27034Orientation.signs 3 0xb140b4606120)) = box27034_5_gram225_run0 := by decide +kernel

private theorem box27034_5_gram225_run : box27034_5_gram203_right.bind (run row27034Orientation.signs 3 0xb140b4606120) = box27034_5_gram225_run0 :=
  box27034_5_gram225_run0_eq

private def box27034_5_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram225_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram225_left : Option (Grid 12) := box27034_5_gram225_leftRows.map Grid.ofRows
private theorem box27034_5_gram225_left_eq : splitChild? row27034Orientation.signs box27034_5_gram225_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram225_left := by decide +kernel

private def box27034_5_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram225_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram225_right : Option (Grid 12) := box27034_5_gram225_rightRows.map Grid.ofRows
private theorem box27034_5_gram225_right_eq : splitChild? row27034Orientation.signs box27034_5_gram225_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram225_right := by decide +kernel

private def box27034_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram225_left.bind (run row27034Orientation.signs 32 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2b062b261643121b0b460b14061406310936460b2b062b261643121b0b460b260b1406140631060b2b062b261b4602160b1406140639460b2b261b46021606140))).map Grid.toRows)
private def box27034_5_gram226_run0 : Option (Grid 12) := box27034_5_gram226_run0Rows.map Grid.ofRows
private theorem box27034_5_gram226_run0_eq : (box27034_5_gram225_left.bind (run row27034Orientation.signs 32 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2b062b261643121b0b460b14061406310936460b2b062b261643121b0b460b260b1406140631060b2b062b261b4602160b1406140639460b2b261b46021606140)) = box27034_5_gram226_run0 := by decide +kernel

private def box27034_5_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram226_run0.bind (run row27034Orientation.signs 29 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2))).map Grid.toRows)
private def box27034_5_gram226_run32 : Option (Grid 12) := box27034_5_gram226_run32Rows.map Grid.ofRows
private theorem box27034_5_gram226_run32_eq : (box27034_5_gram226_run0.bind (run row27034Orientation.signs 29 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2)) = box27034_5_gram226_run32 := by decide +kernel

private theorem box27034_5_gram226_run : box27034_5_gram225_left.bind (run row27034Orientation.signs 61 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2b062b261643121b0b460b14061406310936460b2b062b261643121b0b460b260b1406140631060b2b062b261b4602160b1406140639460b2b261b46021606140) = box27034_5_gram226_run32 :=
  run_from_eq row27034Orientation.signs 32 29 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2b062b261643121b0b460b14061406310936460b2b062b261643121b0b460b260b1406140631060b2b062b261b4602160b1406140639460b2b261b46021606140 box27034_5_gram226_run0_eq (box27034_5_gram226_run32_eq)

def box27034_5_gram226 : Tree 12 := .close 61 0x42303210429632969364643192b06140214063104296b963906360b29062b26164319231423121b0b1406140b3106310321042969364914360b2b062b261643121b0b460b14061406310936460b2b062b261643121b0b460b260b1406140631060b2b062b261b4602160b1406140639460b2b261b46021606140
private theorem box27034_5_gram226_checked : box27034_5_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram225_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram226_run (by decide +kernel)

private theorem box27034_5_gram227_run : box27034_5_gram225_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram225_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram225_right

private def box27034_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram225_right 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram227_left : Option (Grid 12) := box27034_5_gram227_leftRows.map Grid.ofRows
private theorem box27034_5_gram227_left_eq : splitChild? row27034Orientation.signs box27034_5_gram225_right 0 0 0 6 (182626880537307) false = box27034_5_gram227_left := by decide +kernel

private def box27034_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram225_right 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram227_right : Option (Grid 12) := box27034_5_gram227_rightRows.map Grid.ofRows
private theorem box27034_5_gram227_right_eq : splitChild? row27034Orientation.signs box27034_5_gram225_right 0 0 0 6 (182626880537307) true = box27034_5_gram227_right := by decide +kernel

private def box27034_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram227_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_5_gram228_run0 : Option (Grid 12) := box27034_5_gram228_run0Rows.map Grid.ofRows
private theorem box27034_5_gram228_run0_eq : (box27034_5_gram227_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_5_gram228_run0 := by decide +kernel

private theorem box27034_5_gram228_run : box27034_5_gram227_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_5_gram228_run0 :=
  box27034_5_gram228_run0_eq

private def box27034_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram228_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram228_left : Option (Grid 12) := box27034_5_gram228_leftRows.map Grid.ofRows
private theorem box27034_5_gram228_left_eq : splitChild? row27034Orientation.signs box27034_5_gram228_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram228_left := by decide +kernel

private def box27034_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram228_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram228_right : Option (Grid 12) := box27034_5_gram228_rightRows.map Grid.ofRows
private theorem box27034_5_gram228_right_eq : splitChild? row27034Orientation.signs box27034_5_gram228_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram228_right := by decide +kernel

private def box27034_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram228_left.bind (run row27034Orientation.signs 10 0x3240423042963296923191439364321063946340))).map Grid.toRows)
private def box27034_5_gram229_run0 : Option (Grid 12) := box27034_5_gram229_run0Rows.map Grid.ofRows
private theorem box27034_5_gram229_run0_eq : (box27034_5_gram228_left.bind (run row27034Orientation.signs 10 0x3240423042963296923191439364321063946340)) = box27034_5_gram229_run0 := by decide +kernel

private theorem box27034_5_gram229_run : box27034_5_gram228_left.bind (run row27034Orientation.signs 10 0x3240423042963296923191439364321063946340) = box27034_5_gram229_run0 :=
  box27034_5_gram229_run0_eq

def box27034_5_gram229 : Tree 12 := .close 10 0x3240423042963296923191439364321063946340
private theorem box27034_5_gram229_checked : box27034_5_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram228_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram229_run (by decide +kernel)

private def box27034_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram228_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_5_gram230_run0 : Option (Grid 12) := box27034_5_gram230_run0Rows.map Grid.ofRows
private theorem box27034_5_gram230_run0_eq : (box27034_5_gram228_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_5_gram230_run0 := by decide +kernel

private theorem box27034_5_gram230_run : box27034_5_gram228_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_5_gram230_run0 :=
  box27034_5_gram230_run0_eq

def box27034_5_gram230 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_5_gram230_checked : box27034_5_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram228_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram230_run (by decide +kernel)

def box27034_5_gram228 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-135871644451701) box27034_5_gram229 box27034_5_gram230
private theorem box27034_5_gram228_checked : box27034_5_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram228_run box27034_5_gram228_left_eq box27034_5_gram228_right_eq box27034_5_gram229_checked box27034_5_gram230_checked

private def box27034_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram227_right.bind (run row27034Orientation.signs 24 0x429692b3b963423121b0b260b160b31063103210936460b2b162b062b26021606140631060b2b062b261216061406120))).map Grid.toRows)
private def box27034_5_gram231_run0 : Option (Grid 12) := box27034_5_gram231_run0Rows.map Grid.ofRows
private theorem box27034_5_gram231_run0_eq : (box27034_5_gram227_right.bind (run row27034Orientation.signs 24 0x429692b3b963423121b0b260b160b31063103210936460b2b162b062b26021606140631060b2b062b261216061406120)) = box27034_5_gram231_run0 := by decide +kernel

private theorem box27034_5_gram231_run : box27034_5_gram227_right.bind (run row27034Orientation.signs 24 0x429692b3b963423121b0b260b160b31063103210936460b2b162b062b26021606140631060b2b062b261216061406120) = box27034_5_gram231_run0 :=
  box27034_5_gram231_run0_eq

def box27034_5_gram231 : Tree 12 := .close 24 0x429692b3b963423121b0b260b160b31063103210936460b2b162b062b26021606140631060b2b062b261216061406120
private theorem box27034_5_gram231_checked : box27034_5_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram231_run (by decide +kernel)

def box27034_5_gram227 : Tree 12 := .split 0 0x0 0 6 (182626880537307) box27034_5_gram228 box27034_5_gram231
private theorem box27034_5_gram227_checked : box27034_5_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram225_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram227_run box27034_5_gram227_left_eq box27034_5_gram227_right_eq box27034_5_gram228_checked box27034_5_gram231_checked

def box27034_5_gram225 : Tree 12 := .split 3 0xb140b4606120 4 6 (-159249262494504) box27034_5_gram226 box27034_5_gram227
private theorem box27034_5_gram225_checked : box27034_5_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram203_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram225_run box27034_5_gram225_left_eq box27034_5_gram225_right_eq box27034_5_gram226_checked box27034_5_gram227_checked

def box27034_5_gram203 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27034_5_gram204 box27034_5_gram225
private theorem box27034_5_gram203_checked : box27034_5_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram202_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram203_run box27034_5_gram203_left_eq box27034_5_gram203_right_eq box27034_5_gram204_checked box27034_5_gram225_checked

private theorem box27034_5_gram232_run : box27034_5_gram202_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram202_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram202_right

private def box27034_5_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_right 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram232_left : Option (Grid 12) := box27034_5_gram232_leftRows.map Grid.ofRows
private theorem box27034_5_gram232_left_eq : splitChild? row27034Orientation.signs box27034_5_gram202_right 0 0 0 6 (159249262494504) false = box27034_5_gram232_left := by decide +kernel

private def box27034_5_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram202_right 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram232_right : Option (Grid 12) := box27034_5_gram232_rightRows.map Grid.ofRows
private theorem box27034_5_gram232_right_eq : splitChild? row27034Orientation.signs box27034_5_gram202_right 0 0 0 6 (159249262494504) true = box27034_5_gram232_right := by decide +kernel

private theorem box27034_5_gram233_run : box27034_5_gram232_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram232_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram232_left

private def box27034_5_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram232_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram233_left : Option (Grid 12) := box27034_5_gram233_leftRows.map Grid.ofRows
private theorem box27034_5_gram233_left_eq : splitChild? row27034Orientation.signs box27034_5_gram232_left 0 0 4 6 (-159249262494504) false = box27034_5_gram233_left := by decide +kernel

private def box27034_5_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram232_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram233_right : Option (Grid 12) := box27034_5_gram233_rightRows.map Grid.ofRows
private theorem box27034_5_gram233_right_eq : splitChild? row27034Orientation.signs box27034_5_gram232_left 0 0 4 6 (-159249262494504) true = box27034_5_gram233_right := by decide +kernel

private def box27034_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram233_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_5_gram234_run0 : Option (Grid 12) := box27034_5_gram234_run0Rows.map Grid.ofRows
private theorem box27034_5_gram234_run0_eq : (box27034_5_gram233_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_5_gram234_run0 := by decide +kernel

private theorem box27034_5_gram234_run : box27034_5_gram233_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_5_gram234_run0 :=
  box27034_5_gram234_run0_eq

private def box27034_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram234_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram234_left : Option (Grid 12) := box27034_5_gram234_leftRows.map Grid.ofRows
private theorem box27034_5_gram234_left_eq : splitChild? row27034Orientation.signs box27034_5_gram234_run0 0 0 0 11 (87501672239782) false = box27034_5_gram234_left := by decide +kernel

private def box27034_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram234_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram234_right : Option (Grid 12) := box27034_5_gram234_rightRows.map Grid.ofRows
private theorem box27034_5_gram234_right_eq : splitChild? row27034Orientation.signs box27034_5_gram234_run0 0 0 0 11 (87501672239782) true = box27034_5_gram234_right := by decide +kernel

private def box27034_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram234_left.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_5_gram235_run0 : Option (Grid 12) := box27034_5_gram235_run0Rows.map Grid.ofRows
private theorem box27034_5_gram235_run0_eq : (box27034_5_gram234_left.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_5_gram235_run0 := by decide +kernel

private theorem box27034_5_gram235_run : box27034_5_gram234_left.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_5_gram235_run0 :=
  box27034_5_gram235_run0_eq

private def box27034_5_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram235_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram235_left : Option (Grid 12) := box27034_5_gram235_leftRows.map Grid.ofRows
private theorem box27034_5_gram235_left_eq : splitChild? row27034Orientation.signs box27034_5_gram235_run0 0 0 0 6 (135871644451701) false = box27034_5_gram235_left := by decide +kernel

private def box27034_5_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram235_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram235_right : Option (Grid 12) := box27034_5_gram235_rightRows.map Grid.ofRows
private theorem box27034_5_gram235_right_eq : splitChild? row27034Orientation.signs box27034_5_gram235_run0 0 0 0 6 (135871644451701) true = box27034_5_gram235_right := by decide +kernel

private def box27034_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram235_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340))).map Grid.toRows)
private def box27034_5_gram236_run0 : Option (Grid 12) := box27034_5_gram236_run0Rows.map Grid.ofRows
private theorem box27034_5_gram236_run0_eq : (box27034_5_gram235_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340)) = box27034_5_gram236_run0 := by decide +kernel

private theorem box27034_5_gram236_run : box27034_5_gram235_left.bind (run row27034Orientation.signs 5 0x3210936421b0b2606340) = box27034_5_gram236_run0 :=
  box27034_5_gram236_run0_eq

private def box27034_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram236_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram236_left : Option (Grid 12) := box27034_5_gram236_leftRows.map Grid.ofRows
private theorem box27034_5_gram236_left_eq : splitChild? row27034Orientation.signs box27034_5_gram236_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram236_left := by decide +kernel

private def box27034_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram236_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram236_right : Option (Grid 12) := box27034_5_gram236_rightRows.map Grid.ofRows
private theorem box27034_5_gram236_right_eq : splitChild? row27034Orientation.signs box27034_5_gram236_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram236_right := by decide +kernel

private def box27034_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram236_left.bind (run row27034Orientation.signs 18 0x4296926492b34231214032104296936492b3b963423121b0b340b140b496639493646340))).map Grid.toRows)
private def box27034_5_gram237_run0 : Option (Grid 12) := box27034_5_gram237_run0Rows.map Grid.ofRows
private theorem box27034_5_gram237_run0_eq : (box27034_5_gram236_left.bind (run row27034Orientation.signs 18 0x4296926492b34231214032104296936492b3b963423121b0b340b140b496639493646340)) = box27034_5_gram237_run0 := by decide +kernel

private theorem box27034_5_gram237_run : box27034_5_gram236_left.bind (run row27034Orientation.signs 18 0x4296926492b34231214032104296936492b3b963423121b0b340b140b496639493646340) = box27034_5_gram237_run0 :=
  box27034_5_gram237_run0_eq

def box27034_5_gram237 : Tree 12 := .close 18 0x4296926492b34231214032104296936492b3b963423121b0b340b140b496639493646340
private theorem box27034_5_gram237_checked : box27034_5_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram236_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram237_run (by decide +kernel)

private def box27034_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram236_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340))).map Grid.toRows)
private def box27034_5_gram238_run0 : Option (Grid 12) := box27034_5_gram238_run0Rows.map Grid.ofRows
private theorem box27034_5_gram238_run0_eq : (box27034_5_gram236_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340)) = box27034_5_gram238_run0 := by decide +kernel

private theorem box27034_5_gram238_run : box27034_5_gram236_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340) = box27034_5_gram238_run0 :=
  box27034_5_gram238_run0_eq

def box27034_5_gram238 : Tree 12 := .close 9 0xb094b96490639062b46092b6b963b4636340
private theorem box27034_5_gram238_checked : box27034_5_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram236_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram238_run (by decide +kernel)

def box27034_5_gram236 : Tree 12 := .split 5 0x3210936421b0b2606340 4 6 (-182626880537307) box27034_5_gram237 box27034_5_gram238
private theorem box27034_5_gram236_checked : box27034_5_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram235_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram236_run box27034_5_gram236_left_eq box27034_5_gram236_right_eq box27034_5_gram237_checked box27034_5_gram238_checked

private def box27034_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram235_right.bind (run row27034Orientation.signs 7 0x92b6b9633210936421b0b2606340))).map Grid.toRows)
private def box27034_5_gram239_run0 : Option (Grid 12) := box27034_5_gram239_run0Rows.map Grid.ofRows
private theorem box27034_5_gram239_run0_eq : (box27034_5_gram235_right.bind (run row27034Orientation.signs 7 0x92b6b9633210936421b0b2606340)) = box27034_5_gram239_run0 := by decide +kernel

private theorem box27034_5_gram239_run : box27034_5_gram235_right.bind (run row27034Orientation.signs 7 0x92b6b9633210936421b0b2606340) = box27034_5_gram239_run0 :=
  box27034_5_gram239_run0_eq

private def box27034_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram239_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram239_left : Option (Grid 12) := box27034_5_gram239_leftRows.map Grid.ofRows
private theorem box27034_5_gram239_left_eq : splitChild? row27034Orientation.signs box27034_5_gram239_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram239_left := by decide +kernel

private def box27034_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram239_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram239_right : Option (Grid 12) := box27034_5_gram239_rightRows.map Grid.ofRows
private theorem box27034_5_gram239_right_eq : splitChild? row27034Orientation.signs box27034_5_gram239_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram239_right := by decide +kernel

private def box27034_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram239_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463423121b0b140b4964296639493646340))).map Grid.toRows)
private def box27034_5_gram240_run0 : Option (Grid 12) := box27034_5_gram240_run0Rows.map Grid.ofRows
private theorem box27034_5_gram240_run0_eq : (box27034_5_gram239_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463423121b0b140b4964296639493646340)) = box27034_5_gram240_run0 := by decide +kernel

private theorem box27034_5_gram240_run : box27034_5_gram239_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463423121b0b140b4964296639493646340) = box27034_5_gram240_run0 :=
  box27034_5_gram240_run0_eq

def box27034_5_gram240 : Tree 12 := .close 17 0x423032104296329692b4936492b3b963b463423121b0b140b4964296639493646340
private theorem box27034_5_gram240_checked : box27034_5_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram239_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram240_run (by decide +kernel)

private def box27034_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram239_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364))).map Grid.toRows)
private def box27034_5_gram241_run0 : Option (Grid 12) := box27034_5_gram241_run0Rows.map Grid.ofRows
private theorem box27034_5_gram241_run0_eq : (box27034_5_gram239_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364)) = box27034_5_gram241_run0 := by decide +kernel

private theorem box27034_5_gram241_run : box27034_5_gram239_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364) = box27034_5_gram241_run0 :=
  box27034_5_gram241_run0_eq

def box27034_5_gram241 : Tree 12 := .close 5 0x429692b3b96342319364
private theorem box27034_5_gram241_checked : box27034_5_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram239_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram241_run (by decide +kernel)

def box27034_5_gram239 : Tree 12 := .split 7 0x92b6b9633210936421b0b2606340 4 6 (-182626880537307) box27034_5_gram240 box27034_5_gram241
private theorem box27034_5_gram239_checked : box27034_5_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram235_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram239_run box27034_5_gram239_left_eq box27034_5_gram239_right_eq box27034_5_gram240_checked box27034_5_gram241_checked

def box27034_5_gram235 : Tree 12 := .split 3 0xb140b410b310 0 6 (135871644451701) box27034_5_gram236 box27034_5_gram239
private theorem box27034_5_gram235_checked : box27034_5_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram234_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram235_run box27034_5_gram235_left_eq box27034_5_gram235_right_eq box27034_5_gram236_checked box27034_5_gram239_checked

private def box27034_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram234_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_5_gram242_run0 : Option (Grid 12) := box27034_5_gram242_run0Rows.map Grid.ofRows
private theorem box27034_5_gram242_run0_eq : (box27034_5_gram234_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_5_gram242_run0 := by decide +kernel

private theorem box27034_5_gram242_run : box27034_5_gram234_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_5_gram242_run0 :=
  box27034_5_gram242_run0_eq

private def box27034_5_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram242_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram242_left : Option (Grid 12) := box27034_5_gram242_leftRows.map Grid.ofRows
private theorem box27034_5_gram242_left_eq : splitChild? row27034Orientation.signs box27034_5_gram242_run0 0 0 0 6 (135871644451701) false = box27034_5_gram242_left := by decide +kernel

private def box27034_5_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram242_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram242_right : Option (Grid 12) := box27034_5_gram242_rightRows.map Grid.ofRows
private theorem box27034_5_gram242_right_eq : splitChild? row27034Orientation.signs box27034_5_gram242_run0 0 0 0 6 (135871644451701) true = box27034_5_gram242_right := by decide +kernel

private def box27034_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram242_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_5_gram243_run0 : Option (Grid 12) := box27034_5_gram243_run0Rows.map Grid.ofRows
private theorem box27034_5_gram243_run0_eq : (box27034_5_gram242_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340)) = box27034_5_gram243_run0 := by decide +kernel

private theorem box27034_5_gram243_run : box27034_5_gram242_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340) = box27034_5_gram243_run0 :=
  box27034_5_gram243_run0_eq

private def box27034_5_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram243_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram243_left : Option (Grid 12) := box27034_5_gram243_leftRows.map Grid.ofRows
private theorem box27034_5_gram243_left_eq : splitChild? row27034Orientation.signs box27034_5_gram243_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram243_left := by decide +kernel

private def box27034_5_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram243_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram243_right : Option (Grid 12) := box27034_5_gram243_rightRows.map Grid.ofRows
private theorem box27034_5_gram243_right_eq : splitChild? row27034Orientation.signs box27034_5_gram243_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram243_right := by decide +kernel

private def box27034_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram243_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340))).map Grid.toRows)
private def box27034_5_gram244_run0 : Option (Grid 12) := box27034_5_gram244_run0Rows.map Grid.ofRows
private theorem box27034_5_gram244_run0_eq : (box27034_5_gram243_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340)) = box27034_5_gram244_run0 := by decide +kernel

private theorem box27034_5_gram244_run : box27034_5_gram243_left.bind (run row27034Orientation.signs 12 0x432132403210429692b3b96321b0b140b496639493646340) = box27034_5_gram244_run0 :=
  box27034_5_gram244_run0_eq

def box27034_5_gram244 : Tree 12 := .close 12 0x432132403210429692b3b96321b0b140b496639493646340
private theorem box27034_5_gram244_checked : box27034_5_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram244_run (by decide +kernel)

private def box27034_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram243_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340))).map Grid.toRows)
private def box27034_5_gram245_run0 : Option (Grid 12) := box27034_5_gram245_run0Rows.map Grid.ofRows
private theorem box27034_5_gram245_run0_eq : (box27034_5_gram243_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340)) = box27034_5_gram245_run0 := by decide +kernel

private theorem box27034_5_gram245_run : box27034_5_gram243_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340) = box27034_5_gram245_run0 :=
  box27034_5_gram245_run0_eq

def box27034_5_gram245 : Tree 12 := .close 6 0x6240429692b3b96342606340
private theorem box27034_5_gram245_checked : box27034_5_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram243_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram245_run (by decide +kernel)

def box27034_5_gram243 : Tree 12 := .split 8 0x4231b310321021b0b1209364b2606340 4 6 (-182626880537307) box27034_5_gram244 box27034_5_gram245
private theorem box27034_5_gram243_checked : box27034_5_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram243_run box27034_5_gram243_left_eq box27034_5_gram243_right_eq box27034_5_gram244_checked box27034_5_gram245_checked

private def box27034_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram242_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_5_gram246_run0 : Option (Grid 12) := box27034_5_gram246_run0Rows.map Grid.ofRows
private theorem box27034_5_gram246_run0_eq : (box27034_5_gram242_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_5_gram246_run0 := by decide +kernel

private theorem box27034_5_gram246_run : box27034_5_gram242_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_5_gram246_run0 :=
  box27034_5_gram246_run0_eq

def box27034_5_gram246 : Tree 12 := .close 19 0x32403210429692b432412140b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_5_gram246_checked : box27034_5_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram242_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram246_run (by decide +kernel)

def box27034_5_gram242 : Tree 12 := .split 1 0xb140 0 6 (135871644451701) box27034_5_gram243 box27034_5_gram246
private theorem box27034_5_gram242_checked : box27034_5_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram234_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram242_run box27034_5_gram242_left_eq box27034_5_gram242_right_eq box27034_5_gram243_checked box27034_5_gram246_checked

def box27034_5_gram234 : Tree 12 := .split 3 0xb49642966394 0 11 (87501672239782) box27034_5_gram235 box27034_5_gram242
private theorem box27034_5_gram234_checked : box27034_5_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram233_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram234_run box27034_5_gram234_left_eq box27034_5_gram234_right_eq box27034_5_gram235_checked box27034_5_gram242_checked

private theorem box27034_5_gram247_run : box27034_5_gram233_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram233_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram233_right

private def box27034_5_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram233_right 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram247_left : Option (Grid 12) := box27034_5_gram247_leftRows.map Grid.ofRows
private theorem box27034_5_gram247_left_eq : splitChild? row27034Orientation.signs box27034_5_gram233_right 0 0 0 11 (87501672239782) false = box27034_5_gram247_left := by decide +kernel

private def box27034_5_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram233_right 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram247_right : Option (Grid 12) := box27034_5_gram247_rightRows.map Grid.ofRows
private theorem box27034_5_gram247_right_eq : splitChild? row27034Orientation.signs box27034_5_gram233_right 0 0 0 11 (87501672239782) true = box27034_5_gram247_right := by decide +kernel

private def box27034_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram247_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_5_gram248_run0 : Option (Grid 12) := box27034_5_gram248_run0Rows.map Grid.ofRows
private theorem box27034_5_gram248_run0_eq : (box27034_5_gram247_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_5_gram248_run0 := by decide +kernel

private theorem box27034_5_gram248_run : box27034_5_gram247_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_5_gram248_run0 :=
  box27034_5_gram248_run0_eq

private def box27034_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram248_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram248_left : Option (Grid 12) := box27034_5_gram248_leftRows.map Grid.ofRows
private theorem box27034_5_gram248_left_eq : splitChild? row27034Orientation.signs box27034_5_gram248_run0 0 0 0 6 (135871644451701) false = box27034_5_gram248_left := by decide +kernel

private def box27034_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram248_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram248_right : Option (Grid 12) := box27034_5_gram248_rightRows.map Grid.ofRows
private theorem box27034_5_gram248_right_eq : splitChild? row27034Orientation.signs box27034_5_gram248_run0 0 0 0 6 (135871644451701) true = box27034_5_gram248_right := by decide +kernel

private def box27034_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram248_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140))).map Grid.toRows)
private def box27034_5_gram249_run0 : Option (Grid 12) := box27034_5_gram249_run0Rows.map Grid.ofRows
private theorem box27034_5_gram249_run0_eq : (box27034_5_gram248_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140)) = box27034_5_gram249_run0 := by decide +kernel

private theorem box27034_5_gram249_run : box27034_5_gram248_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140) = box27034_5_gram249_run0 :=
  box27034_5_gram249_run0_eq

private def box27034_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram249_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram249_left : Option (Grid 12) := box27034_5_gram249_leftRows.map Grid.ofRows
private theorem box27034_5_gram249_left_eq : splitChild? row27034Orientation.signs box27034_5_gram249_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram249_left := by decide +kernel

private def box27034_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram249_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram249_right : Option (Grid 12) := box27034_5_gram249_rightRows.map Grid.ofRows
private theorem box27034_5_gram249_right_eq : splitChild? row27034Orientation.signs box27034_5_gram249_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram249_right := by decide +kernel

private def box27034_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram249_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_5_gram250_run0 : Option (Grid 12) := box27034_5_gram250_run0Rows.map Grid.ofRows
private theorem box27034_5_gram250_run0_eq : (box27034_5_gram249_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_5_gram250_run0 := by decide +kernel

private theorem box27034_5_gram250_run : box27034_5_gram249_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_5_gram250_run0 :=
  box27034_5_gram250_run0_eq

def box27034_5_gram250 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_5_gram250_checked : box27034_5_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram249_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram250_run (by decide +kernel)

private def box27034_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram249_right.bind (run row27034Orientation.signs 13 0xb294b964926492b3b963b942b32142b0b460b160216063406140))).map Grid.toRows)
private def box27034_5_gram251_run0 : Option (Grid 12) := box27034_5_gram251_run0Rows.map Grid.ofRows
private theorem box27034_5_gram251_run0_eq : (box27034_5_gram249_right.bind (run row27034Orientation.signs 13 0xb294b964926492b3b963b942b32142b0b460b160216063406140)) = box27034_5_gram251_run0 := by decide +kernel

private theorem box27034_5_gram251_run : box27034_5_gram249_right.bind (run row27034Orientation.signs 13 0xb294b964926492b3b963b942b32142b0b460b160216063406140) = box27034_5_gram251_run0 :=
  box27034_5_gram251_run0_eq

def box27034_5_gram251 : Tree 12 := .close 13 0xb294b964926492b3b963b942b32142b0b460b160216063406140
private theorem box27034_5_gram251_checked : box27034_5_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram249_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram251_run (by decide +kernel)

def box27034_5_gram249 : Tree 12 := .split 7 0x93646310321021b0b26063406140 4 6 (-135871644451701) box27034_5_gram250 box27034_5_gram251
private theorem box27034_5_gram249_checked : box27034_5_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram248_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram249_run box27034_5_gram249_left_eq box27034_5_gram249_right_eq box27034_5_gram250_checked box27034_5_gram251_checked

private def box27034_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram248_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_5_gram252_run0 : Option (Grid 12) := box27034_5_gram252_run0Rows.map Grid.ofRows
private theorem box27034_5_gram252_run0_eq : (box27034_5_gram248_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120)) = box27034_5_gram252_run0 := by decide +kernel

private theorem box27034_5_gram252_run : box27034_5_gram248_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120) = box27034_5_gram252_run0 :=
  box27034_5_gram252_run0_eq

def box27034_5_gram252 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120
private theorem box27034_5_gram252_checked : box27034_5_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram252_run (by decide +kernel)

def box27034_5_gram248 : Tree 12 := .split 2 0xb140b410 0 6 (135871644451701) box27034_5_gram249 box27034_5_gram252
private theorem box27034_5_gram248_checked : box27034_5_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram248_run box27034_5_gram248_left_eq box27034_5_gram248_right_eq box27034_5_gram249_checked box27034_5_gram252_checked

private def box27034_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram247_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_5_gram253_run0 : Option (Grid 12) := box27034_5_gram253_run0Rows.map Grid.ofRows
private theorem box27034_5_gram253_run0_eq : (box27034_5_gram247_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_5_gram253_run0 := by decide +kernel

private theorem box27034_5_gram253_run : box27034_5_gram247_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_5_gram253_run0 :=
  box27034_5_gram253_run0_eq

private def box27034_5_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram253_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram253_left : Option (Grid 12) := box27034_5_gram253_leftRows.map Grid.ofRows
private theorem box27034_5_gram253_left_eq : splitChild? row27034Orientation.signs box27034_5_gram253_run0 0 0 0 6 (135871644451701) false = box27034_5_gram253_left := by decide +kernel

private def box27034_5_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram253_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram253_right : Option (Grid 12) := box27034_5_gram253_rightRows.map Grid.ofRows
private theorem box27034_5_gram253_right_eq : splitChild? row27034Orientation.signs box27034_5_gram253_run0 0 0 0 6 (135871644451701) true = box27034_5_gram253_right := by decide +kernel

private def box27034_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram253_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140))).map Grid.toRows)
private def box27034_5_gram254_run0 : Option (Grid 12) := box27034_5_gram254_run0Rows.map Grid.ofRows
private theorem box27034_5_gram254_run0_eq : (box27034_5_gram253_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140)) = box27034_5_gram254_run0 := by decide +kernel

private theorem box27034_5_gram254_run : box27034_5_gram253_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140) = box27034_5_gram254_run0 :=
  box27034_5_gram254_run0_eq

private def box27034_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram254_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram254_left : Option (Grid 12) := box27034_5_gram254_leftRows.map Grid.ofRows
private theorem box27034_5_gram254_left_eq : splitChild? row27034Orientation.signs box27034_5_gram254_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram254_left := by decide +kernel

private def box27034_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram254_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram254_right : Option (Grid 12) := box27034_5_gram254_rightRows.map Grid.ofRows
private theorem box27034_5_gram254_right_eq : splitChild? row27034Orientation.signs box27034_5_gram254_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram254_right := by decide +kernel

private def box27034_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram254_left.bind (run row27034Orientation.signs 20 0x9064905495b3b963906390629541504154b0b340634092b66394b964936450b1b460b16063406140))).map Grid.toRows)
private def box27034_5_gram255_run0 : Option (Grid 12) := box27034_5_gram255_run0Rows.map Grid.ofRows
private theorem box27034_5_gram255_run0_eq : (box27034_5_gram254_left.bind (run row27034Orientation.signs 20 0x9064905495b3b963906390629541504154b0b340634092b66394b964936450b1b460b16063406140)) = box27034_5_gram255_run0 := by decide +kernel

private theorem box27034_5_gram255_run : box27034_5_gram254_left.bind (run row27034Orientation.signs 20 0x9064905495b3b963906390629541504154b0b340634092b66394b964936450b1b460b16063406140) = box27034_5_gram255_run0 :=
  box27034_5_gram255_run0_eq

def box27034_5_gram255 : Tree 12 := .close 20 0x9064905495b3b963906390629541504154b0b340634092b66394b964936450b1b460b16063406140
private theorem box27034_5_gram255_checked : box27034_5_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram255_run (by decide +kernel)

private def box27034_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram254_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140))).map Grid.toRows)
private def box27034_5_gram256_run0 : Option (Grid 12) := box27034_5_gram256_run0Rows.map Grid.ofRows
private theorem box27034_5_gram256_run0_eq : (box27034_5_gram254_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140)) = box27034_5_gram256_run0 := by decide +kernel

private theorem box27034_5_gram256_run : box27034_5_gram254_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b32142b0b460b160216063406140) = box27034_5_gram256_run0 :=
  box27034_5_gram256_run0_eq

def box27034_5_gram256 : Tree 12 := .close 12 0xb294b964926492b3b963b32142b0b460b160216063406140
private theorem box27034_5_gram256_checked : box27034_5_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram256_run (by decide +kernel)

def box27034_5_gram254 : Tree 12 := .split 8 0xb4109364b1206310321021b0b2606140 4 6 (-135871644451701) box27034_5_gram255 box27034_5_gram256
private theorem box27034_5_gram254_checked : box27034_5_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram253_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram254_run box27034_5_gram254_left_eq box27034_5_gram254_right_eq box27034_5_gram255_checked box27034_5_gram256_checked

private def box27034_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram253_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120))).map Grid.toRows)
private def box27034_5_gram257_run0 : Option (Grid 12) := box27034_5_gram257_run0Rows.map Grid.ofRows
private theorem box27034_5_gram257_run0_eq : (box27034_5_gram253_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120)) = box27034_5_gram257_run0 := by decide +kernel

private theorem box27034_5_gram257_run : box27034_5_gram253_right.bind (run row27034Orientation.signs 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120) = box27034_5_gram257_run0 :=
  box27034_5_gram257_run0_eq

def box27034_5_gram257 : Tree 12 := .close 14 0x429692b3b963936442b0b4606340b410b3106310b260b16061406120
private theorem box27034_5_gram257_checked : box27034_5_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram257_run (by decide +kernel)

def box27034_5_gram253 : Tree 12 := .split 1 0xb140 0 6 (135871644451701) box27034_5_gram254 box27034_5_gram257
private theorem box27034_5_gram253_checked : box27034_5_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram247_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram253_run box27034_5_gram253_left_eq box27034_5_gram253_right_eq box27034_5_gram254_checked box27034_5_gram257_checked

def box27034_5_gram247 : Tree 12 := .split 0 0x0 0 11 (87501672239782) box27034_5_gram248 box27034_5_gram253
private theorem box27034_5_gram247_checked : box27034_5_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram233_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram247_run box27034_5_gram247_left_eq box27034_5_gram247_right_eq box27034_5_gram248_checked box27034_5_gram253_checked

def box27034_5_gram233 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram234 box27034_5_gram247
private theorem box27034_5_gram233_checked : box27034_5_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram232_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram233_run box27034_5_gram233_left_eq box27034_5_gram233_right_eq box27034_5_gram234_checked box27034_5_gram247_checked

private def box27034_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram232_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_5_gram258_run0 : Option (Grid 12) := box27034_5_gram258_run0Rows.map Grid.ofRows
private theorem box27034_5_gram258_run0_eq : (box27034_5_gram232_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_5_gram258_run0 := by decide +kernel

private theorem box27034_5_gram258_run : box27034_5_gram232_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_5_gram258_run0 :=
  box27034_5_gram258_run0_eq

private def box27034_5_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram258_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram258_left : Option (Grid 12) := box27034_5_gram258_leftRows.map Grid.ofRows
private theorem box27034_5_gram258_left_eq : splitChild? row27034Orientation.signs box27034_5_gram258_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram258_left := by decide +kernel

private def box27034_5_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram258_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram258_right : Option (Grid 12) := box27034_5_gram258_rightRows.map Grid.ofRows
private theorem box27034_5_gram258_right_eq : splitChild? row27034Orientation.signs box27034_5_gram258_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram258_right := by decide +kernel

private def box27034_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140))).map Grid.toRows)
private def box27034_5_gram259_run0 : Option (Grid 12) := box27034_5_gram259_run0Rows.map Grid.ofRows
private theorem box27034_5_gram259_run0_eq : (box27034_5_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140)) = box27034_5_gram259_run0 := by decide +kernel

private theorem box27034_5_gram259_run : box27034_5_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140) = box27034_5_gram259_run0 :=
  box27034_5_gram259_run0_eq

private def box27034_5_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram259_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram259_left : Option (Grid 12) := box27034_5_gram259_leftRows.map Grid.ofRows
private theorem box27034_5_gram259_left_eq : splitChild? row27034Orientation.signs box27034_5_gram259_run0 0 0 0 11 (87501672239782) false = box27034_5_gram259_left := by decide +kernel

private def box27034_5_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram259_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram259_right : Option (Grid 12) := box27034_5_gram259_rightRows.map Grid.ofRows
private theorem box27034_5_gram259_right_eq : splitChild? row27034Orientation.signs box27034_5_gram259_run0 0 0 0 11 (87501672239782) true = box27034_5_gram259_right := by decide +kernel

private def box27034_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram259_left.bind (run row27034Orientation.signs 32 0x42303210429692b4b26132414231b1402140b420429692b092b690639062b2614231602121b0321092b64296b963b26121b0b140b310b26121b0b460b260b140b410))).map Grid.toRows)
private def box27034_5_gram260_run0 : Option (Grid 12) := box27034_5_gram260_run0Rows.map Grid.ofRows
private theorem box27034_5_gram260_run0_eq : (box27034_5_gram259_left.bind (run row27034Orientation.signs 32 0x42303210429692b4b26132414231b1402140b420429692b092b690639062b2614231602121b0321092b64296b963b26121b0b140b310b26121b0b460b260b140b410)) = box27034_5_gram260_run0 := by decide +kernel

private def box27034_5_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram260_run0.bind (run row27034Orientation.signs 1 0x4230))).map Grid.toRows)
private def box27034_5_gram260_run32 : Option (Grid 12) := box27034_5_gram260_run32Rows.map Grid.ofRows
private theorem box27034_5_gram260_run32_eq : (box27034_5_gram260_run0.bind (run row27034Orientation.signs 1 0x4230)) = box27034_5_gram260_run32 := by decide +kernel

private theorem box27034_5_gram260_run : box27034_5_gram259_left.bind (run row27034Orientation.signs 33 0x42303210429692b4b26132414231b1402140b420429692b092b690639062b2614231602121b0321092b64296b963b26121b0b140b310b26121b0b460b260b140b410) = box27034_5_gram260_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x42303210429692b4b26132414231b1402140b420429692b092b690639062b2614231602121b0321092b64296b963b26121b0b140b310b26121b0b460b260b140b410 box27034_5_gram260_run0_eq (box27034_5_gram260_run32_eq)

def box27034_5_gram260 : Tree 12 := .close 33 0x42303210429692b4b26132414231b1402140b420429692b092b690639062b2614231602121b0321092b64296b963b26121b0b140b310b26121b0b460b260b140b410
private theorem box27034_5_gram260_checked : box27034_5_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram259_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram260_run (by decide +kernel)

private def box27034_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram259_right.bind (run row27034Orientation.signs 32 0x9143936291626132632192b03240214042303210429690623241602192b0614021404296b9639062423192b0b31063103210429692b3b96390639062602121b0b2606140b1206310321092b6b963602121b0b260b140b310))).map Grid.toRows)
private def box27034_5_gram261_run0 : Option (Grid 12) := box27034_5_gram261_run0Rows.map Grid.ofRows
private theorem box27034_5_gram261_run0_eq : (box27034_5_gram259_right.bind (run row27034Orientation.signs 32 0x9143936291626132632192b03240214042303210429690623241602192b0614021404296b9639062423192b0b31063103210429692b3b96390639062602121b0b2606140b1206310321092b6b963602121b0b260b140b310)) = box27034_5_gram261_run0 := by decide +kernel

private def box27034_5_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram261_run0.bind (run row27034Orientation.signs 12 0x9143936291626132632192b0324021404230321042969062))).map Grid.toRows)
private def box27034_5_gram261_run32 : Option (Grid 12) := box27034_5_gram261_run32Rows.map Grid.ofRows
private theorem box27034_5_gram261_run32_eq : (box27034_5_gram261_run0.bind (run row27034Orientation.signs 12 0x9143936291626132632192b0324021404230321042969062)) = box27034_5_gram261_run32 := by decide +kernel

private theorem box27034_5_gram261_run : box27034_5_gram259_right.bind (run row27034Orientation.signs 44 0x9143936291626132632192b03240214042303210429690623241602192b0614021404296b9639062423192b0b31063103210429692b3b96390639062602121b0b2606140b1206310321092b6b963602121b0b260b140b310) = box27034_5_gram261_run32 :=
  run_from_eq row27034Orientation.signs 32 12 0x9143936291626132632192b03240214042303210429690623241602192b0614021404296b9639062423192b0b31063103210429692b3b96390639062602121b0b2606140b1206310321092b6b963602121b0b260b140b310 box27034_5_gram261_run0_eq (box27034_5_gram261_run32_eq)

def box27034_5_gram261 : Tree 12 := .close 44 0x9143936291626132632192b03240214042303210429690623241602192b0614021404296b9639062423192b0b31063103210429692b3b96390639062602121b0b2606140b1206310321092b6b963602121b0b260b140b310
private theorem box27034_5_gram261_checked : box27034_5_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram259_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram261_run (by decide +kernel)

def box27034_5_gram259 : Tree 12 := .split 5 0x9364b496639463406140 0 11 (87501672239782) box27034_5_gram260 box27034_5_gram261
private theorem box27034_5_gram259_checked : box27034_5_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram259_run box27034_5_gram259_left_eq box27034_5_gram259_right_eq box27034_5_gram260_checked box27034_5_gram261_checked

private theorem box27034_5_gram262_run : box27034_5_gram258_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram258_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram258_right

private def box27034_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram258_right 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram262_left : Option (Grid 12) := box27034_5_gram262_leftRows.map Grid.ofRows
private theorem box27034_5_gram262_left_eq : splitChild? row27034Orientation.signs box27034_5_gram258_right 0 0 0 11 (87501672239782) false = box27034_5_gram262_left := by decide +kernel

private def box27034_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram258_right 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram262_right : Option (Grid 12) := box27034_5_gram262_rightRows.map Grid.ofRows
private theorem box27034_5_gram262_right_eq : splitChild? row27034Orientation.signs box27034_5_gram258_right 0 0 0 11 (87501672239782) true = box27034_5_gram262_right := by decide +kernel

private def box27034_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram262_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_5_gram263_run0 : Option (Grid 12) := box27034_5_gram263_run0Rows.map Grid.ofRows
private theorem box27034_5_gram263_run0_eq : (box27034_5_gram262_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_5_gram263_run0 := by decide +kernel

private theorem box27034_5_gram263_run : box27034_5_gram262_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_5_gram263_run0 :=
  box27034_5_gram263_run0_eq

private def box27034_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram263_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram263_left : Option (Grid 12) := box27034_5_gram263_leftRows.map Grid.ofRows
private theorem box27034_5_gram263_left_eq : splitChild? row27034Orientation.signs box27034_5_gram263_run0 0 0 0 6 (182626880537307) false = box27034_5_gram263_left := by decide +kernel

private def box27034_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram263_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram263_right : Option (Grid 12) := box27034_5_gram263_rightRows.map Grid.ofRows
private theorem box27034_5_gram263_right_eq : splitChild? row27034Orientation.signs box27034_5_gram263_run0 0 0 0 6 (182626880537307) true = box27034_5_gram263_right := by decide +kernel

private def box27034_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram263_left.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_5_gram264_run0 : Option (Grid 12) := box27034_5_gram264_run0Rows.map Grid.ofRows
private theorem box27034_5_gram264_run0_eq : (box27034_5_gram263_left.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_5_gram264_run0 := by decide +kernel

private theorem box27034_5_gram264_run : box27034_5_gram263_left.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_5_gram264_run0 :=
  box27034_5_gram264_run0_eq

private def box27034_5_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram264_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram264_left : Option (Grid 12) := box27034_5_gram264_leftRows.map Grid.ofRows
private theorem box27034_5_gram264_left_eq : splitChild? row27034Orientation.signs box27034_5_gram264_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram264_left := by decide +kernel

private def box27034_5_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram264_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram264_right : Option (Grid 12) := box27034_5_gram264_rightRows.map Grid.ofRows
private theorem box27034_5_gram264_right_eq : splitChild? row27034Orientation.signs box27034_5_gram264_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram264_right := by decide +kernel

private def box27034_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram264_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_5_gram265_run0 : Option (Grid 12) := box27034_5_gram265_run0Rows.map Grid.ofRows
private theorem box27034_5_gram265_run0_eq : (box27034_5_gram264_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_5_gram265_run0 := by decide +kernel

private theorem box27034_5_gram265_run : box27034_5_gram264_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_5_gram265_run0 :=
  box27034_5_gram265_run0_eq

def box27034_5_gram265 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_5_gram265_checked : box27034_5_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram265_run (by decide +kernel)

private def box27034_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram264_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340))).map Grid.toRows)
private def box27034_5_gram266_run0 : Option (Grid 12) := box27034_5_gram266_run0Rows.map Grid.ofRows
private theorem box27034_5_gram266_run0_eq : (box27034_5_gram264_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340)) = box27034_5_gram266_run0 := by decide +kernel

private theorem box27034_5_gram266_run : box27034_5_gram264_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340) = box27034_5_gram266_run0 :=
  box27034_5_gram266_run0_eq

def box27034_5_gram266 : Tree 12 := .close 8 0x429692b3b96342b0b4609364b4636340
private theorem box27034_5_gram266_checked : box27034_5_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram264_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram266_run (by decide +kernel)

def box27034_5_gram264 : Tree 12 := .split 2 0xb310b260 4 6 (-135871644451701) box27034_5_gram265 box27034_5_gram266
private theorem box27034_5_gram264_checked : box27034_5_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram263_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram264_run box27034_5_gram264_left_eq box27034_5_gram264_right_eq box27034_5_gram265_checked box27034_5_gram266_checked

private def box27034_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram263_right.bind (run row27034Orientation.signs 10 0x60b24231b260321060b221b0b260b140b4606120))).map Grid.toRows)
private def box27034_5_gram267_run0 : Option (Grid 12) := box27034_5_gram267_run0Rows.map Grid.ofRows
private theorem box27034_5_gram267_run0_eq : (box27034_5_gram263_right.bind (run row27034Orientation.signs 10 0x60b24231b260321060b221b0b260b140b4606120)) = box27034_5_gram267_run0 := by decide +kernel

private theorem box27034_5_gram267_run : box27034_5_gram263_right.bind (run row27034Orientation.signs 10 0x60b24231b260321060b221b0b260b140b4606120) = box27034_5_gram267_run0 :=
  box27034_5_gram267_run0_eq

private def box27034_5_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram267_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram267_left : Option (Grid 12) := box27034_5_gram267_leftRows.map Grid.ofRows
private theorem box27034_5_gram267_left_eq : splitChild? row27034Orientation.signs box27034_5_gram267_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram267_left := by decide +kernel

private def box27034_5_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram267_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram267_right : Option (Grid 12) := box27034_5_gram267_rightRows.map Grid.ofRows
private theorem box27034_5_gram267_right_eq : splitChild? row27034Orientation.signs box27034_5_gram267_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram267_right := by decide +kernel

private def box27034_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram267_left.bind (run row27034Orientation.signs 18 0x9364649393623261923121b0b14063103210639493649164634121b0b460b16063406140))).map Grid.toRows)
private def box27034_5_gram268_run0 : Option (Grid 12) := box27034_5_gram268_run0Rows.map Grid.ofRows
private theorem box27034_5_gram268_run0_eq : (box27034_5_gram267_left.bind (run row27034Orientation.signs 18 0x9364649393623261923121b0b14063103210639493649164634121b0b460b16063406140)) = box27034_5_gram268_run0 := by decide +kernel

private theorem box27034_5_gram268_run : box27034_5_gram267_left.bind (run row27034Orientation.signs 18 0x9364649393623261923121b0b14063103210639493649164634121b0b460b16063406140) = box27034_5_gram268_run0 :=
  box27034_5_gram268_run0_eq

def box27034_5_gram268 : Tree 12 := .close 18 0x9364649393623261923121b0b14063103210639493649164634121b0b460b16063406140
private theorem box27034_5_gram268_checked : box27034_5_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram268_run (by decide +kernel)

private def box27034_5_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram267_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_5_gram269_run0 : Option (Grid 12) := box27034_5_gram269_run0Rows.map Grid.ofRows
private theorem box27034_5_gram269_run0_eq : (box27034_5_gram267_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_5_gram269_run0 := by decide +kernel

private theorem box27034_5_gram269_run : box27034_5_gram267_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_5_gram269_run0 :=
  box27034_5_gram269_run0_eq

def box27034_5_gram269 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_5_gram269_checked : box27034_5_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram267_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram269_run (by decide +kernel)

def box27034_5_gram267 : Tree 12 := .split 10 0x60b24231b260321060b221b0b260b140b4606120 4 6 (-135871644451701) box27034_5_gram268 box27034_5_gram269
private theorem box27034_5_gram267_checked : box27034_5_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram263_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram267_run box27034_5_gram267_left_eq box27034_5_gram267_right_eq box27034_5_gram268_checked box27034_5_gram269_checked

def box27034_5_gram263 : Tree 12 := .split 3 0x421021b0b260 0 6 (182626880537307) box27034_5_gram264 box27034_5_gram267
private theorem box27034_5_gram263_checked : box27034_5_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram262_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram263_run box27034_5_gram263_left_eq box27034_5_gram263_right_eq box27034_5_gram264_checked box27034_5_gram267_checked

private theorem box27034_5_gram270_run : box27034_5_gram262_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram262_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram262_right

private def box27034_5_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram262_right 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram270_left : Option (Grid 12) := box27034_5_gram270_leftRows.map Grid.ofRows
private theorem box27034_5_gram270_left_eq : splitChild? row27034Orientation.signs box27034_5_gram262_right 0 0 0 6 (182626880537307) false = box27034_5_gram270_left := by decide +kernel

private def box27034_5_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram262_right 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram270_right : Option (Grid 12) := box27034_5_gram270_rightRows.map Grid.ofRows
private theorem box27034_5_gram270_right_eq : splitChild? row27034Orientation.signs box27034_5_gram262_right 0 0 0 6 (182626880537307) true = box27034_5_gram270_right := by decide +kernel

private def box27034_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram270_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_5_gram271_run0 : Option (Grid 12) := box27034_5_gram271_run0Rows.map Grid.ofRows
private theorem box27034_5_gram271_run0_eq : (box27034_5_gram270_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340)) = box27034_5_gram271_run0 := by decide +kernel

private theorem box27034_5_gram271_run : box27034_5_gram270_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340) = box27034_5_gram271_run0 :=
  box27034_5_gram271_run0_eq

private def box27034_5_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram271_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram271_left : Option (Grid 12) := box27034_5_gram271_leftRows.map Grid.ofRows
private theorem box27034_5_gram271_left_eq : splitChild? row27034Orientation.signs box27034_5_gram271_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram271_left := by decide +kernel

private def box27034_5_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram271_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram271_right : Option (Grid 12) := box27034_5_gram271_rightRows.map Grid.ofRows
private theorem box27034_5_gram271_right_eq : splitChild? row27034Orientation.signs box27034_5_gram271_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram271_right := by decide +kernel

private def box27034_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram271_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340))).map Grid.toRows)
private def box27034_5_gram272_run0 : Option (Grid 12) := box27034_5_gram272_run0Rows.map Grid.ofRows
private theorem box27034_5_gram272_run0_eq : (box27034_5_gram271_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340)) = box27034_5_gram272_run0 := by decide +kernel

private theorem box27034_5_gram272_run : box27034_5_gram271_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340) = box27034_5_gram272_run0 :=
  box27034_5_gram272_run0_eq

def box27034_5_gram272 : Tree 12 := .close 13 0x432132403210429692b3b96342b021b0b140b496639493646340
private theorem box27034_5_gram272_checked : box27034_5_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram271_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram272_run (by decide +kernel)

private def box27034_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram271_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_5_gram273_run0 : Option (Grid 12) := box27034_5_gram273_run0Rows.map Grid.ofRows
private theorem box27034_5_gram273_run0_eq : (box27034_5_gram271_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340)) = box27034_5_gram273_run0 := by decide +kernel

private theorem box27034_5_gram273_run : box27034_5_gram271_right.bind (run row27034Orientation.signs 7 0x6240429692b3b96342b0b4606340) = box27034_5_gram273_run0 :=
  box27034_5_gram273_run0_eq

def box27034_5_gram273 : Tree 12 := .close 7 0x6240429692b3b96342b0b4606340
private theorem box27034_5_gram273_checked : box27034_5_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram271_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram273_run (by decide +kernel)

def box27034_5_gram271 : Tree 12 := .split 8 0xb410b310321021b0b1209364b2606340 4 6 (-135871644451701) box27034_5_gram272 box27034_5_gram273
private theorem box27034_5_gram271_checked : box27034_5_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram271_run box27034_5_gram271_left_eq box27034_5_gram271_right_eq box27034_5_gram272_checked box27034_5_gram273_checked

private def box27034_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram270_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b140b120b460b2606120))).map Grid.toRows)
private def box27034_5_gram274_run0 : Option (Grid 12) := box27034_5_gram274_run0Rows.map Grid.ofRows
private theorem box27034_5_gram274_run0_eq : (box27034_5_gram270_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b140b120b460b2606120)) = box27034_5_gram274_run0 := by decide +kernel

private theorem box27034_5_gram274_run : box27034_5_gram270_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b140b120b460b2606120) = box27034_5_gram274_run0 :=
  box27034_5_gram274_run0_eq

private def box27034_5_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram274_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram274_left : Option (Grid 12) := box27034_5_gram274_leftRows.map Grid.ofRows
private theorem box27034_5_gram274_left_eq : splitChild? row27034Orientation.signs box27034_5_gram274_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram274_left := by decide +kernel

private def box27034_5_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram274_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram274_right : Option (Grid 12) := box27034_5_gram274_rightRows.map Grid.ofRows
private theorem box27034_5_gram274_right_eq : splitChild? row27034Orientation.signs box27034_5_gram274_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram274_right := by decide +kernel

private def box27034_5_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram274_left.bind (run row27034Orientation.signs 11 0x63949362923163949364916432616341216063406140))).map Grid.toRows)
private def box27034_5_gram275_run0 : Option (Grid 12) := box27034_5_gram275_run0Rows.map Grid.ofRows
private theorem box27034_5_gram275_run0_eq : (box27034_5_gram274_left.bind (run row27034Orientation.signs 11 0x63949362923163949364916432616341216063406140)) = box27034_5_gram275_run0 := by decide +kernel

private theorem box27034_5_gram275_run : box27034_5_gram274_left.bind (run row27034Orientation.signs 11 0x63949362923163949364916432616341216063406140) = box27034_5_gram275_run0 :=
  box27034_5_gram275_run0_eq

def box27034_5_gram275 : Tree 12 := .close 11 0x63949362923163949364916432616341216063406140
private theorem box27034_5_gram275_checked : box27034_5_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram274_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram275_run (by decide +kernel)

private def box27034_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram274_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340))).map Grid.toRows)
private def box27034_5_gram276_run0 : Option (Grid 12) := box27034_5_gram276_run0Rows.map Grid.ofRows
private theorem box27034_5_gram276_run0_eq : (box27034_5_gram274_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340)) = box27034_5_gram276_run0 := by decide +kernel

private theorem box27034_5_gram276_run : box27034_5_gram274_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340) = box27034_5_gram276_run0 :=
  box27034_5_gram276_run0_eq

def box27034_5_gram276 : Tree 12 := .close 5 0x429692b3b96393646340
private theorem box27034_5_gram276_checked : box27034_5_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram274_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram276_run (by decide +kernel)

def box27034_5_gram274 : Tree 12 := .split 11 0x423142b0b410b310321021b0b140b120b460b2606120 4 6 (-135871644451701) box27034_5_gram275 box27034_5_gram276
private theorem box27034_5_gram274_checked : box27034_5_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram274_run box27034_5_gram274_left_eq box27034_5_gram274_right_eq box27034_5_gram275_checked box27034_5_gram276_checked

def box27034_5_gram270 : Tree 12 := .split 0 0x0 0 6 (182626880537307) box27034_5_gram271 box27034_5_gram274
private theorem box27034_5_gram270_checked : box27034_5_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram262_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram270_run box27034_5_gram270_left_eq box27034_5_gram270_right_eq box27034_5_gram271_checked box27034_5_gram274_checked

def box27034_5_gram262 : Tree 12 := .split 0 0x0 0 11 (87501672239782) box27034_5_gram263 box27034_5_gram270
private theorem box27034_5_gram262_checked : box27034_5_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram262_run box27034_5_gram262_left_eq box27034_5_gram262_right_eq box27034_5_gram263_checked box27034_5_gram270_checked

def box27034_5_gram258 : Tree 12 := .split 1 0x6120 4 6 (-159249262494504) box27034_5_gram259 box27034_5_gram262
private theorem box27034_5_gram258_checked : box27034_5_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram232_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram258_run box27034_5_gram258_left_eq box27034_5_gram258_right_eq box27034_5_gram259_checked box27034_5_gram262_checked

def box27034_5_gram232 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27034_5_gram233 box27034_5_gram258
private theorem box27034_5_gram232_checked : box27034_5_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram202_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram232_run box27034_5_gram232_left_eq box27034_5_gram232_right_eq box27034_5_gram233_checked box27034_5_gram258_checked

def box27034_5_gram202 : Tree 12 := .split 2 0xb4966394 0 11 (63801106971717) box27034_5_gram203 box27034_5_gram232
theorem box27034_5_gram202_checked : box27034_5_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram201_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram202_run box27034_5_gram202_left_eq box27034_5_gram202_right_eq box27034_5_gram203_checked box27034_5_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
