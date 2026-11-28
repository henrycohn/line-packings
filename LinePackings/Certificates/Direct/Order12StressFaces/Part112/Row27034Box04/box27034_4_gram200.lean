module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram199_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_4_gram200_run0 : Option (Grid 12) := box27034_4_gram200_run0Rows.map Grid.ofRows
private theorem box27034_4_gram200_run0_eq : (box27034_4_gram199_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_4_gram200_run0 := by decide +kernel

private theorem box27034_4_gram200_run : box27034_4_gram199_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_4_gram200_run0 :=
  box27034_4_gram200_run0_eq

private def box27034_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_run0 0 0 0 11 (63135425826827) false).map Grid.toRows)
private def box27034_4_gram200_left : Option (Grid 12) := box27034_4_gram200_leftRows.map Grid.ofRows
private theorem box27034_4_gram200_left_eq : splitChild? row27034Orientation.signs box27034_4_gram200_run0 0 0 0 11 (63135425826827) false = box27034_4_gram200_left := by decide +kernel

private def box27034_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_run0 0 0 0 11 (63135425826827) true).map Grid.toRows)
private def box27034_4_gram200_right : Option (Grid 12) := box27034_4_gram200_rightRows.map Grid.ofRows
private theorem box27034_4_gram200_right_eq : splitChild? row27034Orientation.signs box27034_4_gram200_run0 0 0 0 11 (63135425826827) true = box27034_4_gram200_right := by decide +kernel

private theorem box27034_4_gram201_run : box27034_4_gram200_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram200_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram200_left

private def box27034_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram201_left : Option (Grid 12) := box27034_4_gram201_leftRows.map Grid.ofRows
private theorem box27034_4_gram201_left_eq : splitChild? row27034Orientation.signs box27034_4_gram200_left 0 0 0 6 (158702531986860) false = box27034_4_gram201_left := by decide +kernel

private def box27034_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram201_right : Option (Grid 12) := box27034_4_gram201_rightRows.map Grid.ofRows
private theorem box27034_4_gram201_right_eq : splitChild? row27034Orientation.signs box27034_4_gram200_left 0 0 0 6 (158702531986860) true = box27034_4_gram201_right := by decide +kernel

private def box27034_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram201_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_4_gram202_run0 : Option (Grid 12) := box27034_4_gram202_run0Rows.map Grid.ofRows
private theorem box27034_4_gram202_run0_eq : (box27034_4_gram201_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_4_gram202_run0 := by decide +kernel

private theorem box27034_4_gram202_run : box27034_4_gram201_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_4_gram202_run0 :=
  box27034_4_gram202_run0_eq

private def box27034_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram202_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram202_left : Option (Grid 12) := box27034_4_gram202_leftRows.map Grid.ofRows
private theorem box27034_4_gram202_left_eq : splitChild? row27034Orientation.signs box27034_4_gram202_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram202_left := by decide +kernel

private def box27034_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram202_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram202_right : Option (Grid 12) := box27034_4_gram202_rightRows.map Grid.ofRows
private theorem box27034_4_gram202_right_eq : splitChild? row27034Orientation.signs box27034_4_gram202_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram202_right := by decide +kernel

private def box27034_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram202_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_4_gram203_run0 : Option (Grid 12) := box27034_4_gram203_run0Rows.map Grid.ofRows
private theorem box27034_4_gram203_run0_eq : (box27034_4_gram202_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_4_gram203_run0 := by decide +kernel

private theorem box27034_4_gram203_run : box27034_4_gram202_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_4_gram203_run0 :=
  box27034_4_gram203_run0_eq

private def box27034_4_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram203_run0 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram203_left : Option (Grid 12) := box27034_4_gram203_leftRows.map Grid.ofRows
private theorem box27034_4_gram203_left_eq : splitChild? row27034Orientation.signs box27034_4_gram203_run0 0 0 0 11 (39385486352435) false = box27034_4_gram203_left := by decide +kernel

private def box27034_4_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram203_run0 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram203_right : Option (Grid 12) := box27034_4_gram203_rightRows.map Grid.ofRows
private theorem box27034_4_gram203_right_eq : splitChild? row27034Orientation.signs box27034_4_gram203_run0 0 0 0 11 (39385486352435) true = box27034_4_gram203_right := by decide +kernel

private def box27034_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram203_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram204_run0 : Option (Grid 12) := box27034_4_gram204_run0Rows.map Grid.ofRows
private theorem box27034_4_gram204_run0_eq : (box27034_4_gram203_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram204_run0 := by decide +kernel

private theorem box27034_4_gram204_run : box27034_4_gram203_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram204_run0 :=
  box27034_4_gram204_run0_eq

private def box27034_4_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram204_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram204_left : Option (Grid 12) := box27034_4_gram204_leftRows.map Grid.ofRows
private theorem box27034_4_gram204_left_eq : splitChild? row27034Orientation.signs box27034_4_gram204_run0 0 0 0 6 (135236266643701) false = box27034_4_gram204_left := by decide +kernel

private def box27034_4_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram204_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram204_right : Option (Grid 12) := box27034_4_gram204_rightRows.map Grid.ofRows
private theorem box27034_4_gram204_right_eq : splitChild? row27034Orientation.signs box27034_4_gram204_run0 0 0 0 6 (135236266643701) true = box27034_4_gram204_right := by decide +kernel

private def box27034_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram204_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_4_gram205_run0 : Option (Grid 12) := box27034_4_gram205_run0Rows.map Grid.ofRows
private theorem box27034_4_gram205_run0_eq : (box27034_4_gram204_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_4_gram205_run0 := by decide +kernel

private theorem box27034_4_gram205_run : box27034_4_gram204_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_4_gram205_run0 :=
  box27034_4_gram205_run0_eq

private def box27034_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram205_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram205_left : Option (Grid 12) := box27034_4_gram205_leftRows.map Grid.ofRows
private theorem box27034_4_gram205_left_eq : splitChild? row27034Orientation.signs box27034_4_gram205_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram205_left := by decide +kernel

private def box27034_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram205_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram205_right : Option (Grid 12) := box27034_4_gram205_rightRows.map Grid.ofRows
private theorem box27034_4_gram205_right_eq : splitChild? row27034Orientation.signs box27034_4_gram205_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram205_right := by decide +kernel

private def box27034_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram205_left.bind (run row27034Orientation.signs 8 0xb940b410b094906292b090b6b964b460))).map Grid.toRows)
private def box27034_4_gram206_run0 : Option (Grid 12) := box27034_4_gram206_run0Rows.map Grid.ofRows
private theorem box27034_4_gram206_run0_eq : (box27034_4_gram205_left.bind (run row27034Orientation.signs 8 0xb940b410b094906292b090b6b964b460)) = box27034_4_gram206_run0 := by decide +kernel

private theorem box27034_4_gram206_run : box27034_4_gram205_left.bind (run row27034Orientation.signs 8 0xb940b410b094906292b090b6b964b460) = box27034_4_gram206_run0 :=
  box27034_4_gram206_run0_eq

def box27034_4_gram206 : Tree 12 := .close 8 0xb940b410b094906292b090b6b964b460
private theorem box27034_4_gram206_checked : box27034_4_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram205_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram206_run (by decide +kernel)

private def box27034_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram205_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram207_run0 : Option (Grid 12) := box27034_4_gram207_run0Rows.map Grid.ofRows
private theorem box27034_4_gram207_run0_eq : (box27034_4_gram205_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_4_gram207_run0 := by decide +kernel

private theorem box27034_4_gram207_run : box27034_4_gram205_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_4_gram207_run0 :=
  box27034_4_gram207_run0_eq

def box27034_4_gram207 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_4_gram207_checked : box27034_4_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram205_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram207_run (by decide +kernel)

def box27034_4_gram205 : Tree 12 := .split 3 0x90b69062b260 4 6 (-182168797330019) box27034_4_gram206 box27034_4_gram207
private theorem box27034_4_gram205_checked : box27034_4_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram204_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram205_run box27034_4_gram205_left_eq box27034_4_gram205_right_eq box27034_4_gram206_checked box27034_4_gram207_checked

private def box27034_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram204_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_4_gram208_run0 : Option (Grid 12) := box27034_4_gram208_run0Rows.map Grid.ofRows
private theorem box27034_4_gram208_run0_eq : (box27034_4_gram204_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_4_gram208_run0 := by decide +kernel

private theorem box27034_4_gram208_run : box27034_4_gram204_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_4_gram208_run0 :=
  box27034_4_gram208_run0_eq

private def box27034_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram208_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram208_left : Option (Grid 12) := box27034_4_gram208_leftRows.map Grid.ofRows
private theorem box27034_4_gram208_left_eq : splitChild? row27034Orientation.signs box27034_4_gram208_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram208_left := by decide +kernel

private def box27034_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram208_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram208_right : Option (Grid 12) := box27034_4_gram208_rightRows.map Grid.ofRows
private theorem box27034_4_gram208_right_eq : splitChild? row27034Orientation.signs box27034_4_gram208_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram208_right := by decide +kernel

private def box27034_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram208_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_4_gram209_run0 : Option (Grid 12) := box27034_4_gram209_run0Rows.map Grid.ofRows
private theorem box27034_4_gram209_run0_eq : (box27034_4_gram208_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_4_gram209_run0 := by decide +kernel

private theorem box27034_4_gram209_run : box27034_4_gram208_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_4_gram209_run0 :=
  box27034_4_gram209_run0_eq

def box27034_4_gram209 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_4_gram209_checked : box27034_4_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram209_run (by decide +kernel)

private def box27034_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram208_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964))).map Grid.toRows)
private def box27034_4_gram210_run0 : Option (Grid 12) := box27034_4_gram210_run0Rows.map Grid.ofRows
private theorem box27034_4_gram210_run0_eq : (box27034_4_gram208_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964)) = box27034_4_gram210_run0 := by decide +kernel

private theorem box27034_4_gram210_run : box27034_4_gram208_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964) = box27034_4_gram210_run0 :=
  box27034_4_gram210_run0_eq

def box27034_4_gram210 : Tree 12 := .close 7 0x60949064906292b092b690b4b964
private theorem box27034_4_gram210_checked : box27034_4_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram210_run (by decide +kernel)

def box27034_4_gram208 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-182168797330019) box27034_4_gram209 box27034_4_gram210
private theorem box27034_4_gram208_checked : box27034_4_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram204_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram208_run box27034_4_gram208_left_eq box27034_4_gram208_right_eq box27034_4_gram209_checked box27034_4_gram210_checked

def box27034_4_gram204 : Tree 12 := .split 1 0xb410 0 6 (135236266643701) box27034_4_gram205 box27034_4_gram208
private theorem box27034_4_gram204_checked : box27034_4_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram204_run box27034_4_gram204_left_eq box27034_4_gram204_right_eq box27034_4_gram205_checked box27034_4_gram208_checked

private def box27034_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram203_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_4_gram211_run0 : Option (Grid 12) := box27034_4_gram211_run0Rows.map Grid.ofRows
private theorem box27034_4_gram211_run0_eq : (box27034_4_gram203_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_4_gram211_run0 := by decide +kernel

private theorem box27034_4_gram211_run : box27034_4_gram203_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_4_gram211_run0 :=
  box27034_4_gram211_run0_eq

private def box27034_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram211_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram211_left : Option (Grid 12) := box27034_4_gram211_leftRows.map Grid.ofRows
private theorem box27034_4_gram211_left_eq : splitChild? row27034Orientation.signs box27034_4_gram211_run0 0 0 0 6 (135236266643701) false = box27034_4_gram211_left := by decide +kernel

private def box27034_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram211_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram211_right : Option (Grid 12) := box27034_4_gram211_rightRows.map Grid.ofRows
private theorem box27034_4_gram211_right_eq : splitChild? row27034Orientation.signs box27034_4_gram211_run0 0 0 0 6 (135236266643701) true = box27034_4_gram211_right := by decide +kernel

private def box27034_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram211_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_4_gram212_run0 : Option (Grid 12) := box27034_4_gram212_run0Rows.map Grid.ofRows
private theorem box27034_4_gram212_run0_eq : (box27034_4_gram211_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_4_gram212_run0 := by decide +kernel

private theorem box27034_4_gram212_run : box27034_4_gram211_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_4_gram212_run0 :=
  box27034_4_gram212_run0_eq

private def box27034_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram212_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram212_left : Option (Grid 12) := box27034_4_gram212_leftRows.map Grid.ofRows
private theorem box27034_4_gram212_left_eq : splitChild? row27034Orientation.signs box27034_4_gram212_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram212_left := by decide +kernel

private def box27034_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram212_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram212_right : Option (Grid 12) := box27034_4_gram212_rightRows.map Grid.ofRows
private theorem box27034_4_gram212_right_eq : splitChild? row27034Orientation.signs box27034_4_gram212_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram212_right := by decide +kernel

private def box27034_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram212_left.bind (run row27034Orientation.signs 17 0x109491439162906292b0b96090b49364b963906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_4_gram213_run0 : Option (Grid 12) := box27034_4_gram213_run0Rows.map Grid.ofRows
private theorem box27034_4_gram213_run0_eq : (box27034_4_gram212_left.bind (run row27034Orientation.signs 17 0x109491439162906292b0b96090b49364b963906321b0b140b4966394936463406140)) = box27034_4_gram213_run0 := by decide +kernel

private theorem box27034_4_gram213_run : box27034_4_gram212_left.bind (run row27034Orientation.signs 17 0x109491439162906292b0b96090b49364b963906321b0b140b4966394936463406140) = box27034_4_gram213_run0 :=
  box27034_4_gram213_run0_eq

def box27034_4_gram213 : Tree 12 := .close 17 0x109491439162906292b0b96090b49364b963906321b0b140b4966394936463406140
private theorem box27034_4_gram213_checked : box27034_4_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram212_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram213_run (by decide +kernel)

private def box27034_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram212_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram214_run0 : Option (Grid 12) := box27034_4_gram214_run0Rows.map Grid.ofRows
private theorem box27034_4_gram214_run0_eq : (box27034_4_gram212_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_4_gram214_run0 := by decide +kernel

private theorem box27034_4_gram214_run : box27034_4_gram212_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_4_gram214_run0 :=
  box27034_4_gram214_run0_eq

def box27034_4_gram214 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_4_gram214_checked : box27034_4_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram212_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram214_run (by decide +kernel)

def box27034_4_gram212 : Tree 12 := .split 3 0x90b69062b260 4 6 (-182168797330019) box27034_4_gram213 box27034_4_gram214
private theorem box27034_4_gram212_checked : box27034_4_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram212_run box27034_4_gram212_left_eq box27034_4_gram212_right_eq box27034_4_gram213_checked box27034_4_gram214_checked

private def box27034_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram211_right.bind (run row27034Orientation.signs 32 0x4230429692b43240b42042963241423192b021b0b140b420321090b64296b96392b021b0b310b9639062b340b140b420429692b0906292b690b6b9639364b2606340))).map Grid.toRows)
private def box27034_4_gram215_run0 : Option (Grid 12) := box27034_4_gram215_run0Rows.map Grid.ofRows
private theorem box27034_4_gram215_run0_eq : (box27034_4_gram211_right.bind (run row27034Orientation.signs 32 0x4230429692b43240b42042963241423192b021b0b140b420321090b64296b96392b021b0b310b9639062b340b140b420429692b0906292b690b6b9639364b2606340)) = box27034_4_gram215_run0 := by decide +kernel

private def box27034_4_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram215_run0.bind (run row27034Orientation.signs 1 0x4230))).map Grid.toRows)
private def box27034_4_gram215_run32 : Option (Grid 12) := box27034_4_gram215_run32Rows.map Grid.ofRows
private theorem box27034_4_gram215_run32_eq : (box27034_4_gram215_run0.bind (run row27034Orientation.signs 1 0x4230)) = box27034_4_gram215_run32 := by decide +kernel

private theorem box27034_4_gram215_run : box27034_4_gram211_right.bind (run row27034Orientation.signs 33 0x4230429692b43240b42042963241423192b021b0b140b420321090b64296b96392b021b0b310b9639062b340b140b420429692b0906292b690b6b9639364b2606340) = box27034_4_gram215_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x4230429692b43240b42042963241423192b021b0b140b420321090b64296b96392b021b0b310b9639062b340b140b420429692b0906292b690b6b9639364b2606340 box27034_4_gram215_run0_eq (box27034_4_gram215_run32_eq)

def box27034_4_gram215 : Tree 12 := .close 33 0x4230429692b43240b42042963241423192b021b0b140b420321090b64296b96392b021b0b310b9639062b340b140b420429692b0906292b690b6b9639364b2606340
private theorem box27034_4_gram215_checked : box27034_4_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram211_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram215_run (by decide +kernel)

def box27034_4_gram211 : Tree 12 := .split 3 0xb310b140b410 0 6 (135236266643701) box27034_4_gram212 box27034_4_gram215
private theorem box27034_4_gram211_checked : box27034_4_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram203_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram211_run box27034_4_gram211_left_eq box27034_4_gram211_right_eq box27034_4_gram212_checked box27034_4_gram215_checked

def box27034_4_gram203 : Tree 12 := .split 2 0xb4966394 0 11 (39385486352435) box27034_4_gram204 box27034_4_gram211
private theorem box27034_4_gram203_checked : box27034_4_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram202_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram203_run box27034_4_gram203_left_eq box27034_4_gram203_right_eq box27034_4_gram204_checked box27034_4_gram211_checked

private theorem box27034_4_gram216_run : box27034_4_gram202_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram202_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram202_right

private def box27034_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram202_right 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram216_left : Option (Grid 12) := box27034_4_gram216_leftRows.map Grid.ofRows
private theorem box27034_4_gram216_left_eq : splitChild? row27034Orientation.signs box27034_4_gram202_right 0 0 0 11 (39385486352435) false = box27034_4_gram216_left := by decide +kernel

private def box27034_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram202_right 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram216_right : Option (Grid 12) := box27034_4_gram216_rightRows.map Grid.ofRows
private theorem box27034_4_gram216_right_eq : splitChild? row27034Orientation.signs box27034_4_gram202_right 0 0 0 11 (39385486352435) true = box27034_4_gram216_right := by decide +kernel

private def box27034_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram216_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram217_run0 : Option (Grid 12) := box27034_4_gram217_run0Rows.map Grid.ofRows
private theorem box27034_4_gram217_run0_eq : (box27034_4_gram216_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram217_run0 := by decide +kernel

private theorem box27034_4_gram217_run : box27034_4_gram216_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram217_run0 :=
  box27034_4_gram217_run0_eq

private def box27034_4_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram217_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram217_left : Option (Grid 12) := box27034_4_gram217_leftRows.map Grid.ofRows
private theorem box27034_4_gram217_left_eq : splitChild? row27034Orientation.signs box27034_4_gram217_run0 0 0 0 6 (135236266643701) false = box27034_4_gram217_left := by decide +kernel

private def box27034_4_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram217_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram217_right : Option (Grid 12) := box27034_4_gram217_rightRows.map Grid.ofRows
private theorem box27034_4_gram217_right_eq : splitChild? row27034Orientation.signs box27034_4_gram217_run0 0 0 0 6 (135236266643701) true = box27034_4_gram217_right := by decide +kernel

private def box27034_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram217_left.bind (run row27034Orientation.signs 10 0xb94090b6b496b964b942b496b94242b0b460b260))).map Grid.toRows)
private def box27034_4_gram218_run0 : Option (Grid 12) := box27034_4_gram218_run0Rows.map Grid.ofRows
private theorem box27034_4_gram218_run0_eq : (box27034_4_gram217_left.bind (run row27034Orientation.signs 10 0xb94090b6b496b964b942b496b94242b0b460b260)) = box27034_4_gram218_run0 := by decide +kernel

private theorem box27034_4_gram218_run : box27034_4_gram217_left.bind (run row27034Orientation.signs 10 0xb94090b6b496b964b942b496b94242b0b460b260) = box27034_4_gram218_run0 :=
  box27034_4_gram218_run0_eq

def box27034_4_gram218 : Tree 12 := .close 10 0xb94090b6b496b964b942b496b94242b0b460b260
private theorem box27034_4_gram218_checked : box27034_4_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram217_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram218_run (by decide +kernel)

private def box27034_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram217_right.bind (run row27034Orientation.signs 14 0x6420429692319143936463403240631042b0b460b260216061406120))).map Grid.toRows)
private def box27034_4_gram219_run0 : Option (Grid 12) := box27034_4_gram219_run0Rows.map Grid.ofRows
private theorem box27034_4_gram219_run0_eq : (box27034_4_gram217_right.bind (run row27034Orientation.signs 14 0x6420429692319143936463403240631042b0b460b260216061406120)) = box27034_4_gram219_run0 := by decide +kernel

private theorem box27034_4_gram219_run : box27034_4_gram217_right.bind (run row27034Orientation.signs 14 0x6420429692319143936463403240631042b0b460b260216061406120) = box27034_4_gram219_run0 :=
  box27034_4_gram219_run0_eq

def box27034_4_gram219 : Tree 12 := .close 14 0x6420429692319143936463403240631042b0b460b260216061406120
private theorem box27034_4_gram219_checked : box27034_4_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram219_run (by decide +kernel)

def box27034_4_gram217 : Tree 12 := .split 1 0xb410 0 6 (135236266643701) box27034_4_gram218 box27034_4_gram219
private theorem box27034_4_gram217_checked : box27034_4_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram216_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram217_run box27034_4_gram217_left_eq box27034_4_gram217_right_eq box27034_4_gram218_checked box27034_4_gram219_checked

private def box27034_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram216_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram220_run0 : Option (Grid 12) := box27034_4_gram220_run0Rows.map Grid.ofRows
private theorem box27034_4_gram220_run0_eq : (box27034_4_gram216_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram220_run0 := by decide +kernel

private theorem box27034_4_gram220_run : box27034_4_gram216_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram220_run0 :=
  box27034_4_gram220_run0_eq

private def box27034_4_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram220_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram220_left : Option (Grid 12) := box27034_4_gram220_leftRows.map Grid.ofRows
private theorem box27034_4_gram220_left_eq : splitChild? row27034Orientation.signs box27034_4_gram220_run0 0 0 0 6 (135236266643701) false = box27034_4_gram220_left := by decide +kernel

private def box27034_4_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram220_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram220_right : Option (Grid 12) := box27034_4_gram220_rightRows.map Grid.ofRows
private theorem box27034_4_gram220_right_eq : splitChild? row27034Orientation.signs box27034_4_gram220_run0 0 0 0 6 (135236266643701) true = box27034_4_gram220_right := by decide +kernel

private def box27034_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram220_left.bind (run row27034Orientation.signs 17 0x209692b490b4b96492b3b940b340324090b6b496b9649364b94242b0b460b2606310))).map Grid.toRows)
private def box27034_4_gram221_run0 : Option (Grid 12) := box27034_4_gram221_run0Rows.map Grid.ofRows
private theorem box27034_4_gram221_run0_eq : (box27034_4_gram220_left.bind (run row27034Orientation.signs 17 0x209692b490b4b96492b3b940b340324090b6b496b9649364b94242b0b460b2606310)) = box27034_4_gram221_run0 := by decide +kernel

private theorem box27034_4_gram221_run : box27034_4_gram220_left.bind (run row27034Orientation.signs 17 0x209692b490b4b96492b3b940b340324090b6b496b9649364b94242b0b460b2606310) = box27034_4_gram221_run0 :=
  box27034_4_gram221_run0_eq

def box27034_4_gram221 : Tree 12 := .close 17 0x209692b490b4b96492b3b940b340324090b6b496b9649364b94242b0b460b2606310
private theorem box27034_4_gram221_checked : box27034_4_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram220_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram221_run (by decide +kernel)

private def box27034_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram220_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_4_gram222_run0 : Option (Grid 12) := box27034_4_gram222_run0Rows.map Grid.ofRows
private theorem box27034_4_gram222_run0_eq : (box27034_4_gram220_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120)) = box27034_4_gram222_run0 := by decide +kernel

private theorem box27034_4_gram222_run : box27034_4_gram220_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120) = box27034_4_gram222_run0 :=
  box27034_4_gram222_run0_eq

def box27034_4_gram222 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120
private theorem box27034_4_gram222_checked : box27034_4_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram220_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram222_run (by decide +kernel)

def box27034_4_gram220 : Tree 12 := .split 1 0xb410 0 6 (135236266643701) box27034_4_gram221 box27034_4_gram222
private theorem box27034_4_gram220_checked : box27034_4_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram216_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram220_run box27034_4_gram220_left_eq box27034_4_gram220_right_eq box27034_4_gram221_checked box27034_4_gram222_checked

def box27034_4_gram216 : Tree 12 := .split 0 0x0 0 11 (39385486352435) box27034_4_gram217 box27034_4_gram220
private theorem box27034_4_gram216_checked : box27034_4_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram202_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram216_run box27034_4_gram216_left_eq box27034_4_gram216_right_eq box27034_4_gram217_checked box27034_4_gram220_checked

def box27034_4_gram202 : Tree 12 := .split 2 0x90626140 4 6 (-158702531986861) box27034_4_gram203 box27034_4_gram216
private theorem box27034_4_gram202_checked : box27034_4_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram201_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram202_run box27034_4_gram202_left_eq box27034_4_gram202_right_eq box27034_4_gram203_checked box27034_4_gram216_checked

private def box27034_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram201_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram223_run0 : Option (Grid 12) := box27034_4_gram223_run0Rows.map Grid.ofRows
private theorem box27034_4_gram223_run0_eq : (box27034_4_gram201_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram223_run0 := by decide +kernel

private theorem box27034_4_gram223_run : box27034_4_gram201_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram223_run0 :=
  box27034_4_gram223_run0_eq

private def box27034_4_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram223_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram223_left : Option (Grid 12) := box27034_4_gram223_leftRows.map Grid.ofRows
private theorem box27034_4_gram223_left_eq : splitChild? row27034Orientation.signs box27034_4_gram223_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram223_left := by decide +kernel

private def box27034_4_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram223_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram223_right : Option (Grid 12) := box27034_4_gram223_rightRows.map Grid.ofRows
private theorem box27034_4_gram223_right_eq : splitChild? row27034Orientation.signs box27034_4_gram223_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram223_right := by decide +kernel

private def box27034_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram223_left.bind (run row27034Orientation.signs 32 0x3240423032104296329692b092b6b96390639062b261423121b0b140b310631092b69364b96360b2b062b261643121b0b460b1406140b3106310936460b2b062b2616431b46021606140631060b2b2612160b140614042966394b460))).map Grid.toRows)
private def box27034_4_gram224_run0 : Option (Grid 12) := box27034_4_gram224_run0Rows.map Grid.ofRows
private theorem box27034_4_gram224_run0_eq : (box27034_4_gram223_left.bind (run row27034Orientation.signs 32 0x3240423032104296329692b092b6b96390639062b261423121b0b140b310631092b69364b96360b2b062b261643121b0b460b1406140b3106310936460b2b062b2616431b46021606140631060b2b2612160b140614042966394b460)) = box27034_4_gram224_run0 := by decide +kernel

private def box27034_4_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram224_run0.bind (run row27034Orientation.signs 14 0x3240423032104296329692b092b6b96390639062b261423121b0b140))).map Grid.toRows)
private def box27034_4_gram224_run32 : Option (Grid 12) := box27034_4_gram224_run32Rows.map Grid.ofRows
private theorem box27034_4_gram224_run32_eq : (box27034_4_gram224_run0.bind (run row27034Orientation.signs 14 0x3240423032104296329692b092b6b96390639062b261423121b0b140)) = box27034_4_gram224_run32 := by decide +kernel

private theorem box27034_4_gram224_run : box27034_4_gram223_left.bind (run row27034Orientation.signs 46 0x3240423032104296329692b092b6b96390639062b261423121b0b140b310631092b69364b96360b2b062b261643121b0b460b1406140b3106310936460b2b062b2616431b46021606140631060b2b2612160b140614042966394b460) = box27034_4_gram224_run32 :=
  run_from_eq row27034Orientation.signs 32 14 0x3240423032104296329692b092b6b96390639062b261423121b0b140b310631092b69364b96360b2b062b261643121b0b460b1406140b3106310936460b2b062b2616431b46021606140631060b2b2612160b140614042966394b460 box27034_4_gram224_run0_eq (box27034_4_gram224_run32_eq)

def box27034_4_gram224 : Tree 12 := .close 46 0x3240423032104296329692b092b6b96390639062b261423121b0b140b310631092b69364b96360b2b062b261643121b0b460b1406140b3106310936460b2b062b2616431b46021606140631060b2b2612160b140614042966394b460
private theorem box27034_4_gram224_checked : box27034_4_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram223_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram224_run (by decide +kernel)

private theorem box27034_4_gram225_run : box27034_4_gram223_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram223_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram223_right

private def box27034_4_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram223_right 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram225_left : Option (Grid 12) := box27034_4_gram225_leftRows.map Grid.ofRows
private theorem box27034_4_gram225_left_eq : splitChild? row27034Orientation.signs box27034_4_gram223_right 0 0 0 6 (182168797330018) false = box27034_4_gram225_left := by decide +kernel

private def box27034_4_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram223_right 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram225_right : Option (Grid 12) := box27034_4_gram225_rightRows.map Grid.ofRows
private theorem box27034_4_gram225_right_eq : splitChild? row27034Orientation.signs box27034_4_gram223_right 0 0 0 6 (182168797330018) true = box27034_4_gram225_right := by decide +kernel

private def box27034_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram225_left.bind (run row27034Orientation.signs 6 0x42b0b260b410421021606140))).map Grid.toRows)
private def box27034_4_gram226_run0 : Option (Grid 12) := box27034_4_gram226_run0Rows.map Grid.ofRows
private theorem box27034_4_gram226_run0_eq : (box27034_4_gram225_left.bind (run row27034Orientation.signs 6 0x42b0b260b410421021606140)) = box27034_4_gram226_run0 := by decide +kernel

private theorem box27034_4_gram226_run : box27034_4_gram225_left.bind (run row27034Orientation.signs 6 0x42b0b260b410421021606140) = box27034_4_gram226_run0 :=
  box27034_4_gram226_run0_eq

private def box27034_4_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram226_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram226_left : Option (Grid 12) := box27034_4_gram226_leftRows.map Grid.ofRows
private theorem box27034_4_gram226_left_eq : splitChild? row27034Orientation.signs box27034_4_gram226_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram226_left := by decide +kernel

private def box27034_4_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram226_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram226_right : Option (Grid 12) := box27034_4_gram226_rightRows.map Grid.ofRows
private theorem box27034_4_gram226_right_eq : splitChild? row27034Orientation.signs box27034_4_gram226_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram226_right := by decide +kernel

private def box27034_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram226_left.bind (run row27034Orientation.signs 11 0x64204296923191439364321063944260216063406140))).map Grid.toRows)
private def box27034_4_gram227_run0 : Option (Grid 12) := box27034_4_gram227_run0Rows.map Grid.ofRows
private theorem box27034_4_gram227_run0_eq : (box27034_4_gram226_left.bind (run row27034Orientation.signs 11 0x64204296923191439364321063944260216063406140)) = box27034_4_gram227_run0 := by decide +kernel

private theorem box27034_4_gram227_run : box27034_4_gram226_left.bind (run row27034Orientation.signs 11 0x64204296923191439364321063944260216063406140) = box27034_4_gram227_run0 :=
  box27034_4_gram227_run0_eq

def box27034_4_gram227 : Tree 12 := .close 11 0x64204296923191439364321063944260216063406140
private theorem box27034_4_gram227_checked : box27034_4_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram226_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram227_run (by decide +kernel)

private def box27034_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram226_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_4_gram228_run0 : Option (Grid 12) := box27034_4_gram228_run0Rows.map Grid.ofRows
private theorem box27034_4_gram228_run0_eq : (box27034_4_gram226_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_4_gram228_run0 := by decide +kernel

private theorem box27034_4_gram228_run : box27034_4_gram226_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_4_gram228_run0 :=
  box27034_4_gram228_run0_eq

def box27034_4_gram228 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_4_gram228_checked : box27034_4_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram226_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram228_run (by decide +kernel)

def box27034_4_gram226 : Tree 12 := .split 6 0x42b0b260b410421021606140 4 6 (-135236266643703) box27034_4_gram227 box27034_4_gram228
private theorem box27034_4_gram226_checked : box27034_4_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram225_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram226_run box27034_4_gram226_left_eq box27034_4_gram226_right_eq box27034_4_gram227_checked box27034_4_gram228_checked

private def box27034_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram225_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b1606140b31063103210936460b2b062b26021606140631060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_4_gram229_run0 : Option (Grid 12) := box27034_4_gram229_run0Rows.map Grid.ofRows
private theorem box27034_4_gram229_run0_eq : (box27034_4_gram225_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b1606140b31063103210936460b2b062b26021606140631060b2b062b261b160216061406120)) = box27034_4_gram229_run0 := by decide +kernel

private theorem box27034_4_gram229_run : box27034_4_gram225_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b1606140b31063103210936460b2b062b26021606140631060b2b062b261b160216061406120) = box27034_4_gram229_run0 :=
  box27034_4_gram229_run0_eq

def box27034_4_gram229 : Tree 12 := .close 25 0x429692b3b963423121b0b260b1606140b31063103210936460b2b062b26021606140631060b2b062b261b160216061406120
private theorem box27034_4_gram229_checked : box27034_4_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram225_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram229_run (by decide +kernel)

def box27034_4_gram225 : Tree 12 := .split 0 0x0 0 6 (182168797330018) box27034_4_gram226 box27034_4_gram229
private theorem box27034_4_gram225_checked : box27034_4_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram225_run box27034_4_gram225_left_eq box27034_4_gram225_right_eq box27034_4_gram226_checked box27034_4_gram229_checked

def box27034_4_gram223 : Tree 12 := .split 1 0x6120 4 6 (-158702531986861) box27034_4_gram224 box27034_4_gram225
private theorem box27034_4_gram223_checked : box27034_4_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram201_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram223_run box27034_4_gram223_left_eq box27034_4_gram223_right_eq box27034_4_gram224_checked box27034_4_gram225_checked

def box27034_4_gram201 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27034_4_gram202 box27034_4_gram223
private theorem box27034_4_gram201_checked : box27034_4_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram200_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram201_run box27034_4_gram201_left_eq box27034_4_gram201_right_eq box27034_4_gram202_checked box27034_4_gram223_checked

private theorem box27034_4_gram230_run : box27034_4_gram200_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram200_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram200_right

private def box27034_4_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_right 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram230_left : Option (Grid 12) := box27034_4_gram230_leftRows.map Grid.ofRows
private theorem box27034_4_gram230_left_eq : splitChild? row27034Orientation.signs box27034_4_gram200_right 0 0 0 6 (158702531986860) false = box27034_4_gram230_left := by decide +kernel

private def box27034_4_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram200_right 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram230_right : Option (Grid 12) := box27034_4_gram230_rightRows.map Grid.ofRows
private theorem box27034_4_gram230_right_eq : splitChild? row27034Orientation.signs box27034_4_gram200_right 0 0 0 6 (158702531986860) true = box27034_4_gram230_right := by decide +kernel

private theorem box27034_4_gram231_run : box27034_4_gram230_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram230_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram230_left

private def box27034_4_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram230_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram231_left : Option (Grid 12) := box27034_4_gram231_leftRows.map Grid.ofRows
private theorem box27034_4_gram231_left_eq : splitChild? row27034Orientation.signs box27034_4_gram230_left 0 0 4 6 (-158702531986861) false = box27034_4_gram231_left := by decide +kernel

private def box27034_4_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram230_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram231_right : Option (Grid 12) := box27034_4_gram231_rightRows.map Grid.ofRows
private theorem box27034_4_gram231_right_eq : splitChild? row27034Orientation.signs box27034_4_gram230_left 0 0 4 6 (-158702531986861) true = box27034_4_gram231_right := by decide +kernel

private def box27034_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram231_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_4_gram232_run0 : Option (Grid 12) := box27034_4_gram232_run0Rows.map Grid.ofRows
private theorem box27034_4_gram232_run0_eq : (box27034_4_gram231_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_4_gram232_run0 := by decide +kernel

private theorem box27034_4_gram232_run : box27034_4_gram231_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_4_gram232_run0 :=
  box27034_4_gram232_run0_eq

private def box27034_4_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram232_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram232_left : Option (Grid 12) := box27034_4_gram232_leftRows.map Grid.ofRows
private theorem box27034_4_gram232_left_eq : splitChild? row27034Orientation.signs box27034_4_gram232_run0 0 0 0 11 (86885365301218) false = box27034_4_gram232_left := by decide +kernel

private def box27034_4_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram232_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram232_right : Option (Grid 12) := box27034_4_gram232_rightRows.map Grid.ofRows
private theorem box27034_4_gram232_right_eq : splitChild? row27034Orientation.signs box27034_4_gram232_run0 0 0 0 11 (86885365301218) true = box27034_4_gram232_right := by decide +kernel

private def box27034_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram232_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_4_gram233_run0 : Option (Grid 12) := box27034_4_gram233_run0Rows.map Grid.ofRows
private theorem box27034_4_gram233_run0_eq : (box27034_4_gram232_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_4_gram233_run0 := by decide +kernel

private theorem box27034_4_gram233_run : box27034_4_gram232_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_4_gram233_run0 :=
  box27034_4_gram233_run0_eq

private def box27034_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram233_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram233_left : Option (Grid 12) := box27034_4_gram233_leftRows.map Grid.ofRows
private theorem box27034_4_gram233_left_eq : splitChild? row27034Orientation.signs box27034_4_gram233_run0 0 0 0 6 (135236266643701) false = box27034_4_gram233_left := by decide +kernel

private def box27034_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram233_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram233_right : Option (Grid 12) := box27034_4_gram233_rightRows.map Grid.ofRows
private theorem box27034_4_gram233_right_eq : splitChild? row27034Orientation.signs box27034_4_gram233_run0 0 0 0 6 (135236266643701) true = box27034_4_gram233_right := by decide +kernel

private def box27034_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram233_left.bind (run row27034Orientation.signs 3 0x9364b2606340))).map Grid.toRows)
private def box27034_4_gram234_run0 : Option (Grid 12) := box27034_4_gram234_run0Rows.map Grid.ofRows
private theorem box27034_4_gram234_run0_eq : (box27034_4_gram233_left.bind (run row27034Orientation.signs 3 0x9364b2606340)) = box27034_4_gram234_run0 := by decide +kernel

private theorem box27034_4_gram234_run : box27034_4_gram233_left.bind (run row27034Orientation.signs 3 0x9364b2606340) = box27034_4_gram234_run0 :=
  box27034_4_gram234_run0_eq

private def box27034_4_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram234_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram234_left : Option (Grid 12) := box27034_4_gram234_leftRows.map Grid.ofRows
private theorem box27034_4_gram234_left_eq : splitChild? row27034Orientation.signs box27034_4_gram234_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram234_left := by decide +kernel

private def box27034_4_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram234_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram234_right : Option (Grid 12) := box27034_4_gram234_rightRows.map Grid.ofRows
private theorem box27034_4_gram234_right_eq : splitChild? row27034Orientation.signs box27034_4_gram234_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram234_right := by decide +kernel

private def box27034_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram234_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_4_gram235_run0 : Option (Grid 12) := box27034_4_gram235_run0Rows.map Grid.ofRows
private theorem box27034_4_gram235_run0_eq : (box27034_4_gram234_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340)) = box27034_4_gram235_run0 := by decide +kernel

private theorem box27034_4_gram235_run : box27034_4_gram234_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340) = box27034_4_gram235_run0 :=
  box27034_4_gram235_run0_eq

def box27034_4_gram235 : Tree 12 := .close 12 0x429692b3b9634231b3103210936421b0b140b49663946340
private theorem box27034_4_gram235_checked : box27034_4_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram234_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram235_run (by decide +kernel)

private def box27034_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram234_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340))).map Grid.toRows)
private def box27034_4_gram236_run0 : Option (Grid 12) := box27034_4_gram236_run0Rows.map Grid.ofRows
private theorem box27034_4_gram236_run0_eq : (box27034_4_gram234_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340)) = box27034_4_gram236_run0 := by decide +kernel

private theorem box27034_4_gram236_run : box27034_4_gram234_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340) = box27034_4_gram236_run0 :=
  box27034_4_gram236_run0_eq

def box27034_4_gram236 : Tree 12 := .close 9 0xb094b96490639062b46092b6b963b4636340
private theorem box27034_4_gram236_checked : box27034_4_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram234_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram236_run (by decide +kernel)

def box27034_4_gram234 : Tree 12 := .split 3 0x9364b2606340 4 6 (-182168797330019) box27034_4_gram235 box27034_4_gram236
private theorem box27034_4_gram234_checked : box27034_4_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram233_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram234_run box27034_4_gram234_left_eq box27034_4_gram234_right_eq box27034_4_gram235_checked box27034_4_gram236_checked

private def box27034_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram233_right.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_4_gram237_run0 : Option (Grid 12) := box27034_4_gram237_run0Rows.map Grid.ofRows
private theorem box27034_4_gram237_run0_eq : (box27034_4_gram233_right.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340)) = box27034_4_gram237_run0 := by decide +kernel

private theorem box27034_4_gram237_run : box27034_4_gram233_right.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340) = box27034_4_gram237_run0 :=
  box27034_4_gram237_run0_eq

private def box27034_4_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram237_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram237_left : Option (Grid 12) := box27034_4_gram237_leftRows.map Grid.ofRows
private theorem box27034_4_gram237_left_eq : splitChild? row27034Orientation.signs box27034_4_gram237_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram237_left := by decide +kernel

private def box27034_4_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram237_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram237_right : Option (Grid 12) := box27034_4_gram237_rightRows.map Grid.ofRows
private theorem box27034_4_gram237_right_eq : splitChild? row27034Orientation.signs box27034_4_gram237_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram237_right := by decide +kernel

private def box27034_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram237_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463214042966394936492b3b963b4606340))).map Grid.toRows)
private def box27034_4_gram238_run0 : Option (Grid 12) := box27034_4_gram238_run0Rows.map Grid.ofRows
private theorem box27034_4_gram238_run0_eq : (box27034_4_gram237_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463214042966394936492b3b963b4606340)) = box27034_4_gram238_run0 := by decide +kernel

private theorem box27034_4_gram238_run : box27034_4_gram237_left.bind (run row27034Orientation.signs 17 0x423032104296329692b4936492b3b963b463214042966394936492b3b963b4606340) = box27034_4_gram238_run0 :=
  box27034_4_gram238_run0_eq

def box27034_4_gram238 : Tree 12 := .close 17 0x423032104296329692b4936492b3b963b463214042966394936492b3b963b4606340
private theorem box27034_4_gram238_checked : box27034_4_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram237_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram238_run (by decide +kernel)

private def box27034_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram237_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340))).map Grid.toRows)
private def box27034_4_gram239_run0 : Option (Grid 12) := box27034_4_gram239_run0Rows.map Grid.ofRows
private theorem box27034_4_gram239_run0_eq : (box27034_4_gram237_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340)) = box27034_4_gram239_run0 := by decide +kernel

private theorem box27034_4_gram239_run : box27034_4_gram237_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340) = box27034_4_gram239_run0 :=
  box27034_4_gram239_run0_eq

def box27034_4_gram239 : Tree 12 := .close 10 0x6294926492b3423121404296936492b3b9636340
private theorem box27034_4_gram239_checked : box27034_4_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram237_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram239_run (by decide +kernel)

def box27034_4_gram237 : Tree 12 := .split 8 0xb3104231b1203210936421b0b2606340 4 6 (-182168797330019) box27034_4_gram238 box27034_4_gram239
private theorem box27034_4_gram237_checked : box27034_4_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram233_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram237_run box27034_4_gram237_left_eq box27034_4_gram237_right_eq box27034_4_gram238_checked box27034_4_gram239_checked

def box27034_4_gram233 : Tree 12 := .split 2 0xb140b310 0 6 (135236266643701) box27034_4_gram234 box27034_4_gram237
private theorem box27034_4_gram233_checked : box27034_4_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram232_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram233_run box27034_4_gram233_left_eq box27034_4_gram233_right_eq box27034_4_gram234_checked box27034_4_gram237_checked

private def box27034_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram232_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_4_gram240_run0 : Option (Grid 12) := box27034_4_gram240_run0Rows.map Grid.ofRows
private theorem box27034_4_gram240_run0_eq : (box27034_4_gram232_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_4_gram240_run0 := by decide +kernel

private theorem box27034_4_gram240_run : box27034_4_gram232_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_4_gram240_run0 :=
  box27034_4_gram240_run0_eq

private def box27034_4_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram240_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram240_left : Option (Grid 12) := box27034_4_gram240_leftRows.map Grid.ofRows
private theorem box27034_4_gram240_left_eq : splitChild? row27034Orientation.signs box27034_4_gram240_run0 0 0 0 6 (135236266643701) false = box27034_4_gram240_left := by decide +kernel

private def box27034_4_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram240_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram240_right : Option (Grid 12) := box27034_4_gram240_rightRows.map Grid.ofRows
private theorem box27034_4_gram240_right_eq : splitChild? row27034Orientation.signs box27034_4_gram240_run0 0 0 0 6 (135236266643701) true = box27034_4_gram240_right := by decide +kernel

private def box27034_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram240_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_4_gram241_run0 : Option (Grid 12) := box27034_4_gram241_run0Rows.map Grid.ofRows
private theorem box27034_4_gram241_run0_eq : (box27034_4_gram240_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340)) = box27034_4_gram241_run0 := by decide +kernel

private theorem box27034_4_gram241_run : box27034_4_gram240_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340) = box27034_4_gram241_run0 :=
  box27034_4_gram241_run0_eq

private def box27034_4_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram241_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram241_left : Option (Grid 12) := box27034_4_gram241_leftRows.map Grid.ofRows
private theorem box27034_4_gram241_left_eq : splitChild? row27034Orientation.signs box27034_4_gram241_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram241_left := by decide +kernel

private def box27034_4_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram241_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram241_right : Option (Grid 12) := box27034_4_gram241_rightRows.map Grid.ofRows
private theorem box27034_4_gram241_right_eq : splitChild? row27034Orientation.signs box27034_4_gram241_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram241_right := by decide +kernel

private def box27034_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram241_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340))).map Grid.toRows)
private def box27034_4_gram242_run0 : Option (Grid 12) := box27034_4_gram242_run0Rows.map Grid.ofRows
private theorem box27034_4_gram242_run0_eq : (box27034_4_gram241_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340)) = box27034_4_gram242_run0 := by decide +kernel

private theorem box27034_4_gram242_run : box27034_4_gram241_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340) = box27034_4_gram242_run0 :=
  box27034_4_gram242_run0_eq

def box27034_4_gram242 : Tree 12 := .close 8 0x43213240429692b3b963639493646340
private theorem box27034_4_gram242_checked : box27034_4_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram241_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram242_run (by decide +kernel)

private def box27034_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram241_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_4_gram243_run0 : Option (Grid 12) := box27034_4_gram243_run0Rows.map Grid.ofRows
private theorem box27034_4_gram243_run0_eq : (box27034_4_gram241_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_4_gram243_run0 := by decide +kernel

private theorem box27034_4_gram243_run : box27034_4_gram241_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_4_gram243_run0 :=
  box27034_4_gram243_run0_eq

def box27034_4_gram243 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_4_gram243_checked : box27034_4_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram243_run (by decide +kernel)

def box27034_4_gram241 : Tree 12 := .split 8 0x4231b310321021b0b1209364b2606340 4 6 (-182168797330019) box27034_4_gram242 box27034_4_gram243
private theorem box27034_4_gram241_checked : box27034_4_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram241_run box27034_4_gram241_left_eq box27034_4_gram241_right_eq box27034_4_gram242_checked box27034_4_gram243_checked

private def box27034_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram240_right.bind (run row27034Orientation.signs 18 0x3240429692b432414231b420b410429692b3b963b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_4_gram244_run0 : Option (Grid 12) := box27034_4_gram244_run0Rows.map Grid.ofRows
private theorem box27034_4_gram244_run0_eq : (box27034_4_gram240_right.bind (run row27034Orientation.signs 18 0x3240429692b432414231b420b410429692b3b963b3103210936421b0b260b16063406120)) = box27034_4_gram244_run0 := by decide +kernel

private theorem box27034_4_gram244_run : box27034_4_gram240_right.bind (run row27034Orientation.signs 18 0x3240429692b432414231b420b410429692b3b963b3103210936421b0b260b16063406120) = box27034_4_gram244_run0 :=
  box27034_4_gram244_run0_eq

def box27034_4_gram244 : Tree 12 := .close 18 0x3240429692b432414231b420b410429692b3b963b3103210936421b0b260b16063406120
private theorem box27034_4_gram244_checked : box27034_4_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram244_run (by decide +kernel)

def box27034_4_gram240 : Tree 12 := .split 1 0xb140 0 6 (135236266643701) box27034_4_gram241 box27034_4_gram244
private theorem box27034_4_gram240_checked : box27034_4_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram232_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram240_run box27034_4_gram240_left_eq box27034_4_gram240_right_eq box27034_4_gram241_checked box27034_4_gram244_checked

def box27034_4_gram232 : Tree 12 := .split 3 0xb49642966394 0 11 (86885365301218) box27034_4_gram233 box27034_4_gram240
private theorem box27034_4_gram232_checked : box27034_4_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram231_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram232_run box27034_4_gram232_left_eq box27034_4_gram232_right_eq box27034_4_gram233_checked box27034_4_gram240_checked

private theorem box27034_4_gram245_run : box27034_4_gram231_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram231_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram231_right

private def box27034_4_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram231_right 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram245_left : Option (Grid 12) := box27034_4_gram245_leftRows.map Grid.ofRows
private theorem box27034_4_gram245_left_eq : splitChild? row27034Orientation.signs box27034_4_gram231_right 0 0 0 11 (86885365301218) false = box27034_4_gram245_left := by decide +kernel

private def box27034_4_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram231_right 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram245_right : Option (Grid 12) := box27034_4_gram245_rightRows.map Grid.ofRows
private theorem box27034_4_gram245_right_eq : splitChild? row27034Orientation.signs box27034_4_gram231_right 0 0 0 11 (86885365301218) true = box27034_4_gram245_right := by decide +kernel

private def box27034_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram245_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_4_gram246_run0 : Option (Grid 12) := box27034_4_gram246_run0Rows.map Grid.ofRows
private theorem box27034_4_gram246_run0_eq : (box27034_4_gram245_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_4_gram246_run0 := by decide +kernel

private theorem box27034_4_gram246_run : box27034_4_gram245_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_4_gram246_run0 :=
  box27034_4_gram246_run0_eq

private def box27034_4_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram246_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram246_left : Option (Grid 12) := box27034_4_gram246_leftRows.map Grid.ofRows
private theorem box27034_4_gram246_left_eq : splitChild? row27034Orientation.signs box27034_4_gram246_run0 0 0 0 6 (135236266643701) false = box27034_4_gram246_left := by decide +kernel

private def box27034_4_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram246_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram246_right : Option (Grid 12) := box27034_4_gram246_rightRows.map Grid.ofRows
private theorem box27034_4_gram246_right_eq : splitChild? row27034Orientation.signs box27034_4_gram246_run0 0 0 0 6 (135236266643701) true = box27034_4_gram246_right := by decide +kernel

private def box27034_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram246_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140))).map Grid.toRows)
private def box27034_4_gram247_run0 : Option (Grid 12) := box27034_4_gram247_run0Rows.map Grid.ofRows
private theorem box27034_4_gram247_run0_eq : (box27034_4_gram246_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140)) = box27034_4_gram247_run0 := by decide +kernel

private theorem box27034_4_gram247_run : box27034_4_gram246_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140) = box27034_4_gram247_run0 :=
  box27034_4_gram247_run0_eq

private def box27034_4_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram247_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram247_left : Option (Grid 12) := box27034_4_gram247_leftRows.map Grid.ofRows
private theorem box27034_4_gram247_left_eq : splitChild? row27034Orientation.signs box27034_4_gram247_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram247_left := by decide +kernel

private def box27034_4_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram247_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram247_right : Option (Grid 12) := box27034_4_gram247_rightRows.map Grid.ofRows
private theorem box27034_4_gram247_right_eq : splitChild? row27034Orientation.signs box27034_4_gram247_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram247_right := by decide +kernel

private def box27034_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram247_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_4_gram248_run0 : Option (Grid 12) := box27034_4_gram248_run0Rows.map Grid.ofRows
private theorem box27034_4_gram248_run0_eq : (box27034_4_gram247_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_4_gram248_run0 := by decide +kernel

private theorem box27034_4_gram248_run : box27034_4_gram247_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_4_gram248_run0 :=
  box27034_4_gram248_run0_eq

def box27034_4_gram248 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_4_gram248_checked : box27034_4_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram247_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram248_run (by decide +kernel)

private def box27034_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram247_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b942b32142b0b460b16063406140))).map Grid.toRows)
private def box27034_4_gram249_run0 : Option (Grid 12) := box27034_4_gram249_run0Rows.map Grid.ofRows
private theorem box27034_4_gram249_run0_eq : (box27034_4_gram247_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b942b32142b0b460b16063406140)) = box27034_4_gram249_run0 := by decide +kernel

private theorem box27034_4_gram249_run : box27034_4_gram247_right.bind (run row27034Orientation.signs 12 0xb294b964926492b3b963b942b32142b0b460b16063406140) = box27034_4_gram249_run0 :=
  box27034_4_gram249_run0_eq

def box27034_4_gram249 : Tree 12 := .close 12 0xb294b964926492b3b963b942b32142b0b460b16063406140
private theorem box27034_4_gram249_checked : box27034_4_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram249_run (by decide +kernel)

def box27034_4_gram247 : Tree 12 := .split 7 0x93646310321021b0b26063406140 4 6 (-135236266643703) box27034_4_gram248 box27034_4_gram249
private theorem box27034_4_gram247_checked : box27034_4_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram246_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram247_run box27034_4_gram247_left_eq box27034_4_gram247_right_eq box27034_4_gram248_checked box27034_4_gram249_checked

private def box27034_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram246_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_4_gram250_run0 : Option (Grid 12) := box27034_4_gram250_run0Rows.map Grid.ofRows
private theorem box27034_4_gram250_run0_eq : (box27034_4_gram246_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120)) = box27034_4_gram250_run0 := by decide +kernel

private theorem box27034_4_gram250_run : box27034_4_gram246_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120) = box27034_4_gram250_run0 :=
  box27034_4_gram250_run0_eq

def box27034_4_gram250 : Tree 12 := .close 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120
private theorem box27034_4_gram250_checked : box27034_4_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram250_run (by decide +kernel)

def box27034_4_gram246 : Tree 12 := .split 2 0xb140b410 0 6 (135236266643701) box27034_4_gram247 box27034_4_gram250
private theorem box27034_4_gram246_checked : box27034_4_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram245_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram246_run box27034_4_gram246_left_eq box27034_4_gram246_right_eq box27034_4_gram247_checked box27034_4_gram250_checked

private theorem box27034_4_gram251_run : box27034_4_gram245_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram245_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram245_right

private def box27034_4_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram245_right 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram251_left : Option (Grid 12) := box27034_4_gram251_leftRows.map Grid.ofRows
private theorem box27034_4_gram251_left_eq : splitChild? row27034Orientation.signs box27034_4_gram245_right 0 0 0 6 (135236266643701) false = box27034_4_gram251_left := by decide +kernel

private def box27034_4_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram245_right 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram251_right : Option (Grid 12) := box27034_4_gram251_rightRows.map Grid.ofRows
private theorem box27034_4_gram251_right_eq : splitChild? row27034Orientation.signs box27034_4_gram245_right 0 0 0 6 (135236266643701) true = box27034_4_gram251_right := by decide +kernel

private def box27034_4_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram251_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_4_gram252_run0 : Option (Grid 12) := box27034_4_gram252_run0Rows.map Grid.ofRows
private theorem box27034_4_gram252_run0_eq : (box27034_4_gram251_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140)) = box27034_4_gram252_run0 := by decide +kernel

private theorem box27034_4_gram252_run : box27034_4_gram251_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140) = box27034_4_gram252_run0 :=
  box27034_4_gram252_run0_eq

private def box27034_4_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram252_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram252_left : Option (Grid 12) := box27034_4_gram252_leftRows.map Grid.ofRows
private theorem box27034_4_gram252_left_eq : splitChild? row27034Orientation.signs box27034_4_gram252_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram252_left := by decide +kernel

private def box27034_4_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram252_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram252_right : Option (Grid 12) := box27034_4_gram252_rightRows.map Grid.ofRows
private theorem box27034_4_gram252_right_eq : splitChild? row27034Orientation.signs box27034_4_gram252_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram252_right := by decide +kernel

private def box27034_4_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram252_left.bind (run row27034Orientation.signs 19 0x9064905495b3b963906390629541504154b0b340634064b992b6b964936450b1b460b1606140))).map Grid.toRows)
private def box27034_4_gram253_run0 : Option (Grid 12) := box27034_4_gram253_run0Rows.map Grid.ofRows
private theorem box27034_4_gram253_run0_eq : (box27034_4_gram252_left.bind (run row27034Orientation.signs 19 0x9064905495b3b963906390629541504154b0b340634064b992b6b964936450b1b460b1606140)) = box27034_4_gram253_run0 := by decide +kernel

private theorem box27034_4_gram253_run : box27034_4_gram252_left.bind (run row27034Orientation.signs 19 0x9064905495b3b963906390629541504154b0b340634064b992b6b964936450b1b460b1606140) = box27034_4_gram253_run0 :=
  box27034_4_gram253_run0_eq

def box27034_4_gram253 : Tree 12 := .close 19 0x9064905495b3b963906390629541504154b0b340634064b992b6b964936450b1b460b1606140
private theorem box27034_4_gram253_checked : box27034_4_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram252_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram253_run (by decide +kernel)

private def box27034_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram252_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140))).map Grid.toRows)
private def box27034_4_gram254_run0 : Option (Grid 12) := box27034_4_gram254_run0Rows.map Grid.ofRows
private theorem box27034_4_gram254_run0_eq : (box27034_4_gram252_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140)) = box27034_4_gram254_run0 := by decide +kernel

private theorem box27034_4_gram254_run : box27034_4_gram252_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140) = box27034_4_gram254_run0 :=
  box27034_4_gram254_run0_eq

def box27034_4_gram254 : Tree 12 := .close 11 0xb294b964926492b3b963b34142b0b460b16063406140
private theorem box27034_4_gram254_checked : box27034_4_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram254_run (by decide +kernel)

def box27034_4_gram252 : Tree 12 := .split 9 0xb4109364b1206310321021b0b26063406140 4 6 (-135236266643703) box27034_4_gram253 box27034_4_gram254
private theorem box27034_4_gram252_checked : box27034_4_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram251_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram252_run box27034_4_gram252_left_eq box27034_4_gram252_right_eq box27034_4_gram253_checked box27034_4_gram254_checked

private def box27034_4_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram251_right.bind (run row27034Orientation.signs 17 0x209690b492b3b963b34090b69364b4606340b4106310321021b0b260b16061406120))).map Grid.toRows)
private def box27034_4_gram255_run0 : Option (Grid 12) := box27034_4_gram255_run0Rows.map Grid.ofRows
private theorem box27034_4_gram255_run0_eq : (box27034_4_gram251_right.bind (run row27034Orientation.signs 17 0x209690b492b3b963b34090b69364b4606340b4106310321021b0b260b16061406120)) = box27034_4_gram255_run0 := by decide +kernel

private theorem box27034_4_gram255_run : box27034_4_gram251_right.bind (run row27034Orientation.signs 17 0x209690b492b3b963b34090b69364b4606340b4106310321021b0b260b16061406120) = box27034_4_gram255_run0 :=
  box27034_4_gram255_run0_eq

def box27034_4_gram255 : Tree 12 := .close 17 0x209690b492b3b963b34090b69364b4606340b4106310321021b0b260b16061406120
private theorem box27034_4_gram255_checked : box27034_4_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram251_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram255_run (by decide +kernel)

def box27034_4_gram251 : Tree 12 := .split 0 0x0 0 6 (135236266643701) box27034_4_gram252 box27034_4_gram255
private theorem box27034_4_gram251_checked : box27034_4_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram251_run box27034_4_gram251_left_eq box27034_4_gram251_right_eq box27034_4_gram252_checked box27034_4_gram255_checked

def box27034_4_gram245 : Tree 12 := .split 0 0x0 0 11 (86885365301218) box27034_4_gram246 box27034_4_gram251
private theorem box27034_4_gram245_checked : box27034_4_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram231_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram245_run box27034_4_gram245_left_eq box27034_4_gram245_right_eq box27034_4_gram246_checked box27034_4_gram251_checked

def box27034_4_gram231 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram232 box27034_4_gram245
private theorem box27034_4_gram231_checked : box27034_4_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram230_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram231_run box27034_4_gram231_left_eq box27034_4_gram231_right_eq box27034_4_gram232_checked box27034_4_gram245_checked

private def box27034_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram230_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram256_run0 : Option (Grid 12) := box27034_4_gram256_run0Rows.map Grid.ofRows
private theorem box27034_4_gram256_run0_eq : (box27034_4_gram230_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram256_run0 := by decide +kernel

private theorem box27034_4_gram256_run : box27034_4_gram230_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram256_run0 :=
  box27034_4_gram256_run0_eq

private def box27034_4_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram256_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram256_left : Option (Grid 12) := box27034_4_gram256_leftRows.map Grid.ofRows
private theorem box27034_4_gram256_left_eq : splitChild? row27034Orientation.signs box27034_4_gram256_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram256_left := by decide +kernel

private def box27034_4_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram256_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram256_right : Option (Grid 12) := box27034_4_gram256_rightRows.map Grid.ofRows
private theorem box27034_4_gram256_right_eq : splitChild? row27034Orientation.signs box27034_4_gram256_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram256_right := by decide +kernel

private def box27034_4_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram256_left.bind (run row27034Orientation.signs 6 0x429693646310b49663946140))).map Grid.toRows)
private def box27034_4_gram257_run0 : Option (Grid 12) := box27034_4_gram257_run0Rows.map Grid.ofRows
private theorem box27034_4_gram257_run0_eq : (box27034_4_gram256_left.bind (run row27034Orientation.signs 6 0x429693646310b49663946140)) = box27034_4_gram257_run0 := by decide +kernel

private theorem box27034_4_gram257_run : box27034_4_gram256_left.bind (run row27034Orientation.signs 6 0x429693646310b49663946140) = box27034_4_gram257_run0 :=
  box27034_4_gram257_run0_eq

private def box27034_4_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram257_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram257_left : Option (Grid 12) := box27034_4_gram257_leftRows.map Grid.ofRows
private theorem box27034_4_gram257_left_eq : splitChild? row27034Orientation.signs box27034_4_gram257_run0 0 0 0 11 (86885365301218) false = box27034_4_gram257_left := by decide +kernel

private def box27034_4_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram257_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram257_right : Option (Grid 12) := box27034_4_gram257_rightRows.map Grid.ofRows
private theorem box27034_4_gram257_right_eq : splitChild? row27034Orientation.signs box27034_4_gram257_run0 0 0 0 11 (86885365301218) true = box27034_4_gram257_right := by decide +kernel

private def box27034_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram257_left.bind (run row27034Orientation.signs 32 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364b963b261602121b0b460b1406140b3106310b261602121b0b460b1406140b261602121b0b4606140b261602121b0b26121b0b140b26121b0b460b260b140b410))).map Grid.toRows)
private def box27034_4_gram258_run0 : Option (Grid 12) := box27034_4_gram258_run0Rows.map Grid.ofRows
private theorem box27034_4_gram258_run0_eq : (box27034_4_gram257_left.bind (run row27034Orientation.signs 32 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364b963b261602121b0b460b1406140b3106310b261602121b0b460b1406140b261602121b0b4606140b261602121b0b26121b0b140b26121b0b460b260b140b410)) = box27034_4_gram258_run0 := by decide +kernel

private def box27034_4_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram258_run0.bind (run row27034Orientation.signs 24 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364))).map Grid.toRows)
private def box27034_4_gram258_run32 : Option (Grid 12) := box27034_4_gram258_run32Rows.map Grid.ofRows
private theorem box27034_4_gram258_run32_eq : (box27034_4_gram258_run0.bind (run row27034Orientation.signs 24 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364)) = box27034_4_gram258_run32 := by decide +kernel

private theorem box27034_4_gram258_run : box27034_4_gram257_left.bind (run row27034Orientation.signs 56 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364b963b261602121b0b460b1406140b3106310b261602121b0b460b1406140b261602121b0b4606140b261602121b0b26121b0b140b26121b0b460b260b140b410) = box27034_4_gram258_run32 :=
  run_from_eq row27034Orientation.signs 32 24 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364b963b261602121b0b460b1406140b3106310b261602121b0b460b1406140b261602121b0b4606140b261602121b0b26121b0b140b26121b0b460b260b140b410 box27034_4_gram258_run0_eq (box27034_4_gram258_run32_eq)

def box27034_4_gram258 : Tree 12 := .close 56 0x42303210429692b4324142312140b420429692b092b6b96390639062b2614231602121b0b14061406310321092b69364b963b261602121b0b460b1406140b3106310b261602121b0b460b1406140b261602121b0b4606140b261602121b0b26121b0b140b26121b0b460b260b140b410
private theorem box27034_4_gram258_checked : box27034_4_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram257_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram258_run (by decide +kernel)

private def box27034_4_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram257_right.bind (run row27034Orientation.signs 32 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140b3104296936492b3b9639063906242316021b26061402140b120b31063103210429692b3b9634231602121b0b2606140b120b31063103210602121b0b260b140))).map Grid.toRows)
private def box27034_4_gram259_run0 : Option (Grid 12) := box27034_4_gram259_run0Rows.map Grid.ofRows
private theorem box27034_4_gram259_run0_eq : (box27034_4_gram257_right.bind (run row27034Orientation.signs 32 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140b3104296936492b3b9639063906242316021b26061402140b120b31063103210429692b3b9634231602121b0b2606140b120b31063103210602121b0b260b140)) = box27034_4_gram259_run0 := by decide +kernel

private def box27034_4_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram259_run0.bind (run row27034Orientation.signs 19 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140))).map Grid.toRows)
private def box27034_4_gram259_run32 : Option (Grid 12) := box27034_4_gram259_run32Rows.map Grid.ofRows
private theorem box27034_4_gram259_run32_eq : (box27034_4_gram259_run0.bind (run row27034Orientation.signs 19 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140)) = box27034_4_gram259_run32 := by decide +kernel

private theorem box27034_4_gram259_run : box27034_4_gram257_right.bind (run row27034Orientation.signs 51 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140b3104296936492b3b9639063906242316021b26061402140b120b31063103210429692b3b9634231602121b0b2606140b120b31063103210602121b0b260b140) = box27034_4_gram259_run32 :=
  run_from_eq row27034Orientation.signs 32 19 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140b3104296936492b3b9639063906242316021b26061402140b120b31063103210429692b3b9634231602121b0b2606140b120b31063103210602121b0b260b140 box27034_4_gram259_run0_eq (box27034_4_gram259_run32_eq)

def box27034_4_gram259 : Tree 12 := .close 51 0x4032423132402140423032104296324192b021404296b963906390624231602192b061402140b3104296936492b3b9639063906242316021b26061402140b120b31063103210429692b3b9634231602121b0b2606140b120b31063103210602121b0b260b140
private theorem box27034_4_gram259_checked : box27034_4_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram257_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram259_run (by decide +kernel)

def box27034_4_gram257 : Tree 12 := .split 6 0x429693646310b49663946140 0 11 (86885365301218) box27034_4_gram258 box27034_4_gram259
private theorem box27034_4_gram257_checked : box27034_4_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram256_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram257_run box27034_4_gram257_left_eq box27034_4_gram257_right_eq box27034_4_gram258_checked box27034_4_gram259_checked

private theorem box27034_4_gram260_run : box27034_4_gram256_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram256_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram256_right

private def box27034_4_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram256_right 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram260_left : Option (Grid 12) := box27034_4_gram260_leftRows.map Grid.ofRows
private theorem box27034_4_gram260_left_eq : splitChild? row27034Orientation.signs box27034_4_gram256_right 0 0 0 11 (86885365301218) false = box27034_4_gram260_left := by decide +kernel

private def box27034_4_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram256_right 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram260_right : Option (Grid 12) := box27034_4_gram260_rightRows.map Grid.ofRows
private theorem box27034_4_gram260_right_eq : splitChild? row27034Orientation.signs box27034_4_gram256_right 0 0 0 11 (86885365301218) true = box27034_4_gram260_right := by decide +kernel

private def box27034_4_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram260_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_4_gram261_run0 : Option (Grid 12) := box27034_4_gram261_run0Rows.map Grid.ofRows
private theorem box27034_4_gram261_run0_eq : (box27034_4_gram260_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_4_gram261_run0 := by decide +kernel

private theorem box27034_4_gram261_run : box27034_4_gram260_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_4_gram261_run0 :=
  box27034_4_gram261_run0_eq

private def box27034_4_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram261_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram261_left : Option (Grid 12) := box27034_4_gram261_leftRows.map Grid.ofRows
private theorem box27034_4_gram261_left_eq : splitChild? row27034Orientation.signs box27034_4_gram261_run0 0 0 0 6 (182168797330018) false = box27034_4_gram261_left := by decide +kernel

private def box27034_4_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram261_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram261_right : Option (Grid 12) := box27034_4_gram261_rightRows.map Grid.ofRows
private theorem box27034_4_gram261_right_eq : splitChild? row27034Orientation.signs box27034_4_gram261_run0 0 0 0 6 (182168797330018) true = box27034_4_gram261_right := by decide +kernel

private def box27034_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram261_left.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_4_gram262_run0 : Option (Grid 12) := box27034_4_gram262_run0Rows.map Grid.ofRows
private theorem box27034_4_gram262_run0_eq : (box27034_4_gram261_left.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_4_gram262_run0 := by decide +kernel

private theorem box27034_4_gram262_run : box27034_4_gram261_left.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_4_gram262_run0 :=
  box27034_4_gram262_run0_eq

private def box27034_4_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram262_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram262_left : Option (Grid 12) := box27034_4_gram262_leftRows.map Grid.ofRows
private theorem box27034_4_gram262_left_eq : splitChild? row27034Orientation.signs box27034_4_gram262_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram262_left := by decide +kernel

private def box27034_4_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram262_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram262_right : Option (Grid 12) := box27034_4_gram262_rightRows.map Grid.ofRows
private theorem box27034_4_gram262_right_eq : splitChild? row27034Orientation.signs box27034_4_gram262_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram262_right := by decide +kernel

private def box27034_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram262_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_4_gram263_run0 : Option (Grid 12) := box27034_4_gram263_run0Rows.map Grid.ofRows
private theorem box27034_4_gram263_run0_eq : (box27034_4_gram262_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_4_gram263_run0 := by decide +kernel

private theorem box27034_4_gram263_run : box27034_4_gram262_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_4_gram263_run0 :=
  box27034_4_gram263_run0_eq

def box27034_4_gram263 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_4_gram263_checked : box27034_4_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram262_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram263_run (by decide +kernel)

private def box27034_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram262_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340))).map Grid.toRows)
private def box27034_4_gram264_run0 : Option (Grid 12) := box27034_4_gram264_run0Rows.map Grid.ofRows
private theorem box27034_4_gram264_run0_eq : (box27034_4_gram262_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340)) = box27034_4_gram264_run0 := by decide +kernel

private theorem box27034_4_gram264_run : box27034_4_gram262_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340) = box27034_4_gram264_run0 :=
  box27034_4_gram264_run0_eq

def box27034_4_gram264 : Tree 12 := .close 8 0x429692b3b96342b0b4609364b4636340
private theorem box27034_4_gram264_checked : box27034_4_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram262_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram264_run (by decide +kernel)

def box27034_4_gram262 : Tree 12 := .split 2 0xb310b260 4 6 (-135236266643703) box27034_4_gram263 box27034_4_gram264
private theorem box27034_4_gram262_checked : box27034_4_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram261_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram262_run box27034_4_gram262_left_eq box27034_4_gram262_right_eq box27034_4_gram263_checked box27034_4_gram264_checked

private def box27034_4_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram261_right.bind (run row27034Orientation.signs 11 0x4231321021b0b260b14060b2b460b26060b2b2606120))).map Grid.toRows)
private def box27034_4_gram265_run0 : Option (Grid 12) := box27034_4_gram265_run0Rows.map Grid.ofRows
private theorem box27034_4_gram265_run0_eq : (box27034_4_gram261_right.bind (run row27034Orientation.signs 11 0x4231321021b0b260b14060b2b460b26060b2b2606120)) = box27034_4_gram265_run0 := by decide +kernel

private theorem box27034_4_gram265_run : box27034_4_gram261_right.bind (run row27034Orientation.signs 11 0x4231321021b0b260b14060b2b460b26060b2b2606120) = box27034_4_gram265_run0 :=
  box27034_4_gram265_run0_eq

private def box27034_4_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram265_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram265_left : Option (Grid 12) := box27034_4_gram265_leftRows.map Grid.ofRows
private theorem box27034_4_gram265_left_eq : splitChild? row27034Orientation.signs box27034_4_gram265_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram265_left := by decide +kernel

private def box27034_4_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram265_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram265_right : Option (Grid 12) := box27034_4_gram265_rightRows.map Grid.ofRows
private theorem box27034_4_gram265_right_eq : splitChild? row27034Orientation.signs box27034_4_gram265_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram265_right := by decide +kernel

private def box27034_4_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram265_left.bind (run row27034Orientation.signs 16 0x63949362923121b0b14032106394936491643261632121b0b460b16063406140))).map Grid.toRows)
private def box27034_4_gram266_run0 : Option (Grid 12) := box27034_4_gram266_run0Rows.map Grid.ofRows
private theorem box27034_4_gram266_run0_eq : (box27034_4_gram265_left.bind (run row27034Orientation.signs 16 0x63949362923121b0b14032106394936491643261632121b0b460b16063406140)) = box27034_4_gram266_run0 := by decide +kernel

private theorem box27034_4_gram266_run : box27034_4_gram265_left.bind (run row27034Orientation.signs 16 0x63949362923121b0b14032106394936491643261632121b0b460b16063406140) = box27034_4_gram266_run0 :=
  box27034_4_gram266_run0_eq

def box27034_4_gram266 : Tree 12 := .close 16 0x63949362923121b0b14032106394936491643261632121b0b460b16063406140
private theorem box27034_4_gram266_checked : box27034_4_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram265_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram266_run (by decide +kernel)

private def box27034_4_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram265_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_4_gram267_run0 : Option (Grid 12) := box27034_4_gram267_run0Rows.map Grid.ofRows
private theorem box27034_4_gram267_run0_eq : (box27034_4_gram265_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_4_gram267_run0 := by decide +kernel

private theorem box27034_4_gram267_run : box27034_4_gram265_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_4_gram267_run0 :=
  box27034_4_gram267_run0_eq

def box27034_4_gram267 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_4_gram267_checked : box27034_4_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram265_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram267_run (by decide +kernel)

def box27034_4_gram265 : Tree 12 := .split 11 0x4231321021b0b260b14060b2b460b26060b2b2606120 4 6 (-135236266643703) box27034_4_gram266 box27034_4_gram267
private theorem box27034_4_gram265_checked : box27034_4_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram261_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram265_run box27034_4_gram265_left_eq box27034_4_gram265_right_eq box27034_4_gram266_checked box27034_4_gram267_checked

def box27034_4_gram261 : Tree 12 := .split 3 0x421021b0b260 0 6 (182168797330018) box27034_4_gram262 box27034_4_gram265
private theorem box27034_4_gram261_checked : box27034_4_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram260_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram261_run box27034_4_gram261_left_eq box27034_4_gram261_right_eq box27034_4_gram262_checked box27034_4_gram265_checked

private def box27034_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram260_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_4_gram268_run0 : Option (Grid 12) := box27034_4_gram268_run0Rows.map Grid.ofRows
private theorem box27034_4_gram268_run0_eq : (box27034_4_gram260_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_4_gram268_run0 := by decide +kernel

private theorem box27034_4_gram268_run : box27034_4_gram260_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_4_gram268_run0 :=
  box27034_4_gram268_run0_eq

private def box27034_4_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram268_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram268_left : Option (Grid 12) := box27034_4_gram268_leftRows.map Grid.ofRows
private theorem box27034_4_gram268_left_eq : splitChild? row27034Orientation.signs box27034_4_gram268_run0 0 0 0 6 (182168797330018) false = box27034_4_gram268_left := by decide +kernel

private def box27034_4_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram268_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram268_right : Option (Grid 12) := box27034_4_gram268_rightRows.map Grid.ofRows
private theorem box27034_4_gram268_right_eq : splitChild? row27034Orientation.signs box27034_4_gram268_run0 0 0 0 6 (182168797330018) true = box27034_4_gram268_right := by decide +kernel

private def box27034_4_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram268_left.bind (run row27034Orientation.signs 9 0xb410b3103210936421b0b1206310b2606140))).map Grid.toRows)
private def box27034_4_gram269_run0 : Option (Grid 12) := box27034_4_gram269_run0Rows.map Grid.ofRows
private theorem box27034_4_gram269_run0_eq : (box27034_4_gram268_left.bind (run row27034Orientation.signs 9 0xb410b3103210936421b0b1206310b2606140)) = box27034_4_gram269_run0 := by decide +kernel

private theorem box27034_4_gram269_run : box27034_4_gram268_left.bind (run row27034Orientation.signs 9 0xb410b3103210936421b0b1206310b2606140) = box27034_4_gram269_run0 :=
  box27034_4_gram269_run0_eq

private def box27034_4_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram269_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram269_left : Option (Grid 12) := box27034_4_gram269_leftRows.map Grid.ofRows
private theorem box27034_4_gram269_left_eq : splitChild? row27034Orientation.signs box27034_4_gram269_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram269_left := by decide +kernel

private def box27034_4_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram269_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram269_right : Option (Grid 12) := box27034_4_gram269_rightRows.map Grid.ofRows
private theorem box27034_4_gram269_right_eq : splitChild? row27034Orientation.signs box27034_4_gram269_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram269_right := by decide +kernel

private def box27034_4_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram269_left.bind (run row27034Orientation.signs 11 0x3240423042963296936492b3b96342b0639493646340))).map Grid.toRows)
private def box27034_4_gram270_run0 : Option (Grid 12) := box27034_4_gram270_run0Rows.map Grid.ofRows
private theorem box27034_4_gram270_run0_eq : (box27034_4_gram269_left.bind (run row27034Orientation.signs 11 0x3240423042963296936492b3b96342b0639493646340)) = box27034_4_gram270_run0 := by decide +kernel

private theorem box27034_4_gram270_run : box27034_4_gram269_left.bind (run row27034Orientation.signs 11 0x3240423042963296936492b3b96342b0639493646340) = box27034_4_gram270_run0 :=
  box27034_4_gram270_run0_eq

def box27034_4_gram270 : Tree 12 := .close 11 0x3240423042963296936492b3b96342b0639493646340
private theorem box27034_4_gram270_checked : box27034_4_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram270_run (by decide +kernel)

private def box27034_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_4_gram271_run0 : Option (Grid 12) := box27034_4_gram271_run0Rows.map Grid.ofRows
private theorem box27034_4_gram271_run0_eq : (box27034_4_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340)) = box27034_4_gram271_run0 := by decide +kernel

private theorem box27034_4_gram271_run : box27034_4_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340) = box27034_4_gram271_run0 :=
  box27034_4_gram271_run0_eq

def box27034_4_gram271 : Tree 12 := .close 6 0x429692b3b96342b0b4606340
private theorem box27034_4_gram271_checked : box27034_4_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram271_run (by decide +kernel)

def box27034_4_gram269 : Tree 12 := .split 9 0xb410b3103210936421b0b1206310b2606140 4 6 (-135236266643703) box27034_4_gram270 box27034_4_gram271
private theorem box27034_4_gram269_checked : box27034_4_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram268_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram269_run box27034_4_gram269_left_eq box27034_4_gram269_right_eq box27034_4_gram270_checked box27034_4_gram271_checked

private def box27034_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram268_right.bind (run row27034Orientation.signs 10 0x423142b0b410b310321021b0b140b120b460b260))).map Grid.toRows)
private def box27034_4_gram272_run0 : Option (Grid 12) := box27034_4_gram272_run0Rows.map Grid.ofRows
private theorem box27034_4_gram272_run0_eq : (box27034_4_gram268_right.bind (run row27034Orientation.signs 10 0x423142b0b410b310321021b0b140b120b460b260)) = box27034_4_gram272_run0 := by decide +kernel

private theorem box27034_4_gram272_run : box27034_4_gram268_right.bind (run row27034Orientation.signs 10 0x423142b0b410b310321021b0b140b120b460b260) = box27034_4_gram272_run0 :=
  box27034_4_gram272_run0_eq

private def box27034_4_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram272_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram272_left : Option (Grid 12) := box27034_4_gram272_leftRows.map Grid.ofRows
private theorem box27034_4_gram272_left_eq : splitChild? row27034Orientation.signs box27034_4_gram272_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram272_left := by decide +kernel

private def box27034_4_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram272_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram272_right : Option (Grid 12) := box27034_4_gram272_rightRows.map Grid.ofRows
private theorem box27034_4_gram272_right_eq : splitChild? row27034Orientation.signs box27034_4_gram272_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram272_right := by decide +kernel

private def box27034_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram272_left.bind (run row27034Orientation.signs 14 0x4320321042963296936492b3b963423121b0b14063949364b4606340))).map Grid.toRows)
private def box27034_4_gram273_run0 : Option (Grid 12) := box27034_4_gram273_run0Rows.map Grid.ofRows
private theorem box27034_4_gram273_run0_eq : (box27034_4_gram272_left.bind (run row27034Orientation.signs 14 0x4320321042963296936492b3b963423121b0b14063949364b4606340)) = box27034_4_gram273_run0 := by decide +kernel

private theorem box27034_4_gram273_run : box27034_4_gram272_left.bind (run row27034Orientation.signs 14 0x4320321042963296936492b3b963423121b0b14063949364b4606340) = box27034_4_gram273_run0 :=
  box27034_4_gram273_run0_eq

def box27034_4_gram273 : Tree 12 := .close 14 0x4320321042963296936492b3b963423121b0b14063949364b4606340
private theorem box27034_4_gram273_checked : box27034_4_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram273_run (by decide +kernel)

private def box27034_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram272_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340))).map Grid.toRows)
private def box27034_4_gram274_run0 : Option (Grid 12) := box27034_4_gram274_run0Rows.map Grid.ofRows
private theorem box27034_4_gram274_run0_eq : (box27034_4_gram272_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340)) = box27034_4_gram274_run0 := by decide +kernel

private theorem box27034_4_gram274_run : box27034_4_gram272_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340) = box27034_4_gram274_run0 :=
  box27034_4_gram274_run0_eq

def box27034_4_gram274 : Tree 12 := .close 5 0x429692b3b96393646340
private theorem box27034_4_gram274_checked : box27034_4_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram274_run (by decide +kernel)

def box27034_4_gram272 : Tree 12 := .split 10 0x423142b0b410b310321021b0b140b120b460b260 4 6 (-135236266643703) box27034_4_gram273 box27034_4_gram274
private theorem box27034_4_gram272_checked : box27034_4_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram268_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram272_run box27034_4_gram272_left_eq box27034_4_gram272_right_eq box27034_4_gram273_checked box27034_4_gram274_checked

def box27034_4_gram268 : Tree 12 := .split 1 0xb140 0 6 (182168797330018) box27034_4_gram269 box27034_4_gram272
private theorem box27034_4_gram268_checked : box27034_4_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram260_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram268_run box27034_4_gram268_left_eq box27034_4_gram268_right_eq box27034_4_gram269_checked box27034_4_gram272_checked

def box27034_4_gram260 : Tree 12 := .split 0 0x0 0 11 (86885365301218) box27034_4_gram261 box27034_4_gram268
private theorem box27034_4_gram260_checked : box27034_4_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram256_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram260_run box27034_4_gram260_left_eq box27034_4_gram260_right_eq box27034_4_gram261_checked box27034_4_gram268_checked

def box27034_4_gram256 : Tree 12 := .split 1 0x6120 4 6 (-158702531986861) box27034_4_gram257 box27034_4_gram260
private theorem box27034_4_gram256_checked : box27034_4_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram230_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram256_run box27034_4_gram256_left_eq box27034_4_gram256_right_eq box27034_4_gram257_checked box27034_4_gram260_checked

def box27034_4_gram230 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27034_4_gram231 box27034_4_gram256
private theorem box27034_4_gram230_checked : box27034_4_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram230_run box27034_4_gram230_left_eq box27034_4_gram230_right_eq box27034_4_gram231_checked box27034_4_gram256_checked

def box27034_4_gram200 : Tree 12 := .split 2 0xb4966394 0 11 (63135425826827) box27034_4_gram201 box27034_4_gram230
theorem box27034_4_gram200_checked : box27034_4_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram200_run box27034_4_gram200_left_eq box27034_4_gram200_right_eq box27034_4_gram201_checked box27034_4_gram230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
