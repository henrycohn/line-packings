module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27135_5_start : Option (Grid 12) := box27135_5_startRows.map Grid.ofRows
private theorem box27135_5_start_eq : (some (angleStart row27135Pattern row27135Cuts (205635062673177, 206004498580110))) = box27135_5_start := by decide +kernel

private def box27135_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_start.bind (run row27135Orientation.signs 9 0x21303210213032102130321064a9a0439041))).map Grid.toRows)
private def box27135_5_gram0_run0 : Option (Grid 12) := box27135_5_gram0_run0Rows.map Grid.ofRows
private theorem box27135_5_gram0_run0_eq : (box27135_5_start.bind (run row27135Orientation.signs 9 0x21303210213032102130321064a9a0439041)) = box27135_5_gram0_run0 := by decide +kernel

private theorem box27135_5_gram0_run : box27135_5_start.bind (run row27135Orientation.signs 9 0x21303210213032102130321064a9a0439041) = box27135_5_gram0_run0 :=
  box27135_5_gram0_run0_eq

private def box27135_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram0_run0 0 0 0 9 (-72194065966156) false).map Grid.toRows)
private def box27135_5_gram0_left : Option (Grid 12) := box27135_5_gram0_leftRows.map Grid.ofRows
private theorem box27135_5_gram0_left_eq : splitChild? row27135Orientation.signs box27135_5_gram0_run0 0 0 0 9 (-72194065966156) false = box27135_5_gram0_left := by decide +kernel

private def box27135_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram0_run0 0 0 0 9 (-72194065966156) true).map Grid.toRows)
private def box27135_5_gram0_right : Option (Grid 12) := box27135_5_gram0_rightRows.map Grid.ofRows
private theorem box27135_5_gram0_right_eq : splitChild? row27135Orientation.signs box27135_5_gram0_run0 0 0 0 9 (-72194065966156) true = box27135_5_gram0_right := by decide +kernel

private theorem box27135_5_gram1_run : box27135_5_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_5_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_5_gram0_left

private def box27135_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram0_left 0 0 4 6 (-96776882242099) false).map Grid.toRows)
private def box27135_5_gram1_left : Option (Grid 12) := box27135_5_gram1_leftRows.map Grid.ofRows
private theorem box27135_5_gram1_left_eq : splitChild? row27135Orientation.signs box27135_5_gram0_left 0 0 4 6 (-96776882242099) false = box27135_5_gram1_left := by decide +kernel

private def box27135_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram0_left 0 0 4 6 (-96776882242099) true).map Grid.toRows)
private def box27135_5_gram1_right : Option (Grid 12) := box27135_5_gram1_rightRows.map Grid.ofRows
private theorem box27135_5_gram1_right_eq : splitChild? row27135Orientation.signs box27135_5_gram0_left 0 0 4 6 (-96776882242099) true = box27135_5_gram1_right := by decide +kernel

private def box27135_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram1_left.bind (run row27135Orientation.signs 10 0x742042a64296706464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_5_gram2_run0 : Option (Grid 12) := box27135_5_gram2_run0Rows.map Grid.ofRows
private theorem box27135_5_gram2_run0_eq : (box27135_5_gram1_left.bind (run row27135Orientation.signs 10 0x742042a64296706464a992a676a4a69464a9a694)) = box27135_5_gram2_run0 := by decide +kernel

private theorem box27135_5_gram2_run : box27135_5_gram1_left.bind (run row27135Orientation.signs 10 0x742042a64296706464a992a676a4a69464a9a694) = box27135_5_gram2_run0 :=
  box27135_5_gram2_run0_eq

def box27135_5_gram2 : Tree 12 := .close 10 0x742042a64296706464a992a676a4a69464a9a694
private theorem box27135_5_gram2_checked : box27135_5_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram2_run (by decide +kernel)

private theorem box27135_5_gram3_run : box27135_5_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_5_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_5_gram1_right

private def box27135_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram1_right 0 0 0 9 (-121926479023710) false).map Grid.toRows)
private def box27135_5_gram3_left : Option (Grid 12) := box27135_5_gram3_leftRows.map Grid.ofRows
private theorem box27135_5_gram3_left_eq : splitChild? row27135Orientation.signs box27135_5_gram1_right 0 0 0 9 (-121926479023710) false = box27135_5_gram3_left := by decide +kernel

private def box27135_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram1_right 0 0 0 9 (-121926479023710) true).map Grid.toRows)
private def box27135_5_gram3_right : Option (Grid 12) := box27135_5_gram3_rightRows.map Grid.ofRows
private theorem box27135_5_gram3_right_eq : splitChild? row27135Orientation.signs box27135_5_gram1_right 0 0 0 9 (-121926479023710) true = box27135_5_gram3_right := by decide +kernel

private def box27135_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_5_gram4_run0 : Option (Grid 12) := box27135_5_gram4_run0Rows.map Grid.ofRows
private theorem box27135_5_gram4_run0_eq : (box27135_5_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_5_gram4_run0 := by decide +kernel

private theorem box27135_5_gram4_run : box27135_5_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_5_gram4_run0 :=
  box27135_5_gram4_run0_eq

private def box27135_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram4_run0 0 0 4 6 (-57880218239893) false).map Grid.toRows)
private def box27135_5_gram4_left : Option (Grid 12) := box27135_5_gram4_leftRows.map Grid.ofRows
private theorem box27135_5_gram4_left_eq : splitChild? row27135Orientation.signs box27135_5_gram4_run0 0 0 4 6 (-57880218239893) false = box27135_5_gram4_left := by decide +kernel

private def box27135_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram4_run0 0 0 4 6 (-57880218239893) true).map Grid.toRows)
private def box27135_5_gram4_right : Option (Grid 12) := box27135_5_gram4_rightRows.map Grid.ofRows
private theorem box27135_5_gram4_right_eq : splitChild? row27135Orientation.signs box27135_5_gram4_run0 0 0 4 6 (-57880218239893) true = box27135_5_gram4_right := by decide +kernel

private theorem box27135_5_gram5_run : box27135_5_gram4_left.bind (run row27135Orientation.signs 0 0x0) = box27135_5_gram4_left :=
  run_from_zero row27135Orientation.signs 0 box27135_5_gram4_left

private def box27135_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram4_left 0 0 4 6 (-77328550240996) false).map Grid.toRows)
private def box27135_5_gram5_left : Option (Grid 12) := box27135_5_gram5_leftRows.map Grid.ofRows
private theorem box27135_5_gram5_left_eq : splitChild? row27135Orientation.signs box27135_5_gram4_left 0 0 4 6 (-77328550240996) false = box27135_5_gram5_left := by decide +kernel

private def box27135_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram4_left 0 0 4 6 (-77328550240996) true).map Grid.toRows)
private def box27135_5_gram5_right : Option (Grid 12) := box27135_5_gram5_rightRows.map Grid.ofRows
private theorem box27135_5_gram5_right_eq : splitChild? row27135Orientation.signs box27135_5_gram4_left 0 0 4 6 (-77328550240996) true = box27135_5_gram5_right := by decide +kernel

private def box27135_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_5_gram6_run0 : Option (Grid 12) := box27135_5_gram6_run0Rows.map Grid.ofRows
private theorem box27135_5_gram6_run0_eq : (box27135_5_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_5_gram6_run0 := by decide +kernel

private theorem box27135_5_gram6_run : box27135_5_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_5_gram6_run0 :=
  box27135_5_gram6_run0_eq

def box27135_5_gram6 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_5_gram6_checked : box27135_5_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram6_run (by decide +kernel)

private def box27135_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_5_gram7_run0 : Option (Grid 12) := box27135_5_gram7_run0Rows.map Grid.ofRows
private theorem box27135_5_gram7_run0_eq : (box27135_5_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_5_gram7_run0 := by decide +kernel

private theorem box27135_5_gram7_run : box27135_5_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_5_gram7_run0 :=
  box27135_5_gram7_run0_eq

def box27135_5_gram7 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_5_gram7_checked : box27135_5_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram7_run (by decide +kernel)

def box27135_5_gram5 : Tree 12 := .split 0 0x0 4 6 (-77328550240996) box27135_5_gram6 box27135_5_gram7
private theorem box27135_5_gram5_checked : box27135_5_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_5_gram5_run box27135_5_gram5_left_eq box27135_5_gram5_right_eq box27135_5_gram6_checked box27135_5_gram7_checked

private def box27135_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram4_right.bind (run row27135Orientation.signs 4 0xa064a69461946094))).map Grid.toRows)
private def box27135_5_gram8_run0 : Option (Grid 12) := box27135_5_gram8_run0Rows.map Grid.ofRows
private theorem box27135_5_gram8_run0_eq : (box27135_5_gram4_right.bind (run row27135Orientation.signs 4 0xa064a69461946094)) = box27135_5_gram8_run0 := by decide +kernel

private theorem box27135_5_gram8_run : box27135_5_gram4_right.bind (run row27135Orientation.signs 4 0xa064a69461946094) = box27135_5_gram8_run0 :=
  box27135_5_gram8_run0_eq

private def box27135_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram8_run0 0 0 0 9 (-146488707550109) false).map Grid.toRows)
private def box27135_5_gram8_left : Option (Grid 12) := box27135_5_gram8_leftRows.map Grid.ofRows
private theorem box27135_5_gram8_left_eq : splitChild? row27135Orientation.signs box27135_5_gram8_run0 0 0 0 9 (-146488707550109) false = box27135_5_gram8_left := by decide +kernel

private def box27135_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram8_run0 0 0 0 9 (-146488707550109) true).map Grid.toRows)
private def box27135_5_gram8_right : Option (Grid 12) := box27135_5_gram8_rightRows.map Grid.ofRows
private theorem box27135_5_gram8_right_eq : splitChild? row27135Orientation.signs box27135_5_gram8_run0 0 0 0 9 (-146488707550109) true = box27135_5_gram8_right := by decide +kernel

private def box27135_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_5_gram9_run0 : Option (Grid 12) := box27135_5_gram9_run0Rows.map Grid.ofRows
private theorem box27135_5_gram9_run0_eq : (box27135_5_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_5_gram9_run0 := by decide +kernel

private theorem box27135_5_gram9_run : box27135_5_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_5_gram9_run0 :=
  box27135_5_gram9_run0_eq

def box27135_5_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_5_gram9_checked : box27135_5_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram9_run (by decide +kernel)

private def box27135_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram8_right.bind (run row27135Orientation.signs 6 0x61a4a1406394a094a1939340))).map Grid.toRows)
private def box27135_5_gram10_run0 : Option (Grid 12) := box27135_5_gram10_run0Rows.map Grid.ofRows
private theorem box27135_5_gram10_run0_eq : (box27135_5_gram8_right.bind (run row27135Orientation.signs 6 0x61a4a1406394a094a1939340)) = box27135_5_gram10_run0 := by decide +kernel

private theorem box27135_5_gram10_run : box27135_5_gram8_right.bind (run row27135Orientation.signs 6 0x61a4a1406394a094a1939340) = box27135_5_gram10_run0 :=
  box27135_5_gram10_run0_eq

private def box27135_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram10_run0 0 0 4 6 (-38431886238790) false).map Grid.toRows)
private def box27135_5_gram10_left : Option (Grid 12) := box27135_5_gram10_leftRows.map Grid.ofRows
private theorem box27135_5_gram10_left_eq : splitChild? row27135Orientation.signs box27135_5_gram10_run0 0 0 4 6 (-38431886238790) false = box27135_5_gram10_left := by decide +kernel

private def box27135_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram10_run0 0 0 4 6 (-38431886238790) true).map Grid.toRows)
private def box27135_5_gram10_right : Option (Grid 12) := box27135_5_gram10_rightRows.map Grid.ofRows
private theorem box27135_5_gram10_right_eq : splitChild? row27135Orientation.signs box27135_5_gram10_run0 0 0 4 6 (-38431886238790) true = box27135_5_gram10_right := by decide +kernel

private def box27135_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram10_left.bind (run row27135Orientation.signs 13 0x906292319340213032103296906221606340631092a661a4a694))).map Grid.toRows)
private def box27135_5_gram11_run0 : Option (Grid 12) := box27135_5_gram11_run0Rows.map Grid.ofRows
private theorem box27135_5_gram11_run0_eq : (box27135_5_gram10_left.bind (run row27135Orientation.signs 13 0x906292319340213032103296906221606340631092a661a4a694)) = box27135_5_gram11_run0 := by decide +kernel

private theorem box27135_5_gram11_run : box27135_5_gram10_left.bind (run row27135Orientation.signs 13 0x906292319340213032103296906221606340631092a661a4a694) = box27135_5_gram11_run0 :=
  box27135_5_gram11_run0_eq

def box27135_5_gram11 : Tree 12 := .close 13 0x906292319340213032103296906221606340631092a661a4a694
private theorem box27135_5_gram11_checked : box27135_5_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram11_run (by decide +kernel)

private def box27135_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram10_right.bind (run row27135Orientation.signs 5 0x90629231216061406094))).map Grid.toRows)
private def box27135_5_gram12_run0 : Option (Grid 12) := box27135_5_gram12_run0Rows.map Grid.ofRows
private theorem box27135_5_gram12_run0_eq : (box27135_5_gram10_right.bind (run row27135Orientation.signs 5 0x90629231216061406094)) = box27135_5_gram12_run0 := by decide +kernel

private theorem box27135_5_gram12_run : box27135_5_gram10_right.bind (run row27135Orientation.signs 5 0x90629231216061406094) = box27135_5_gram12_run0 :=
  box27135_5_gram12_run0_eq

def box27135_5_gram12 : Tree 12 := .close 5 0x90629231216061406094
private theorem box27135_5_gram12_checked : box27135_5_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram12_run (by decide +kernel)

def box27135_5_gram10 : Tree 12 := .split 6 0x61a4a1406394a094a1939340 4 6 (-38431886238790) box27135_5_gram11 box27135_5_gram12
private theorem box27135_5_gram10_checked : box27135_5_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram10_run box27135_5_gram10_left_eq box27135_5_gram10_right_eq box27135_5_gram11_checked box27135_5_gram12_checked

def box27135_5_gram8 : Tree 12 := .split 4 0xa064a69461946094 0 9 (-146488707550109) box27135_5_gram9 box27135_5_gram10
private theorem box27135_5_gram8_checked : box27135_5_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram8_run box27135_5_gram8_left_eq box27135_5_gram8_right_eq box27135_5_gram9_checked box27135_5_gram10_checked

def box27135_5_gram4 : Tree 12 := .split 1 0x6094 4 6 (-57880218239893) box27135_5_gram5 box27135_5_gram8
private theorem box27135_5_gram4_checked : box27135_5_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_5_gram4_run box27135_5_gram4_left_eq box27135_5_gram4_right_eq box27135_5_gram5_checked box27135_5_gram8_checked

private def box27135_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491))).map Grid.toRows)
private def box27135_5_gram13_run0 : Option (Grid 12) := box27135_5_gram13_run0Rows.map Grid.ofRows
private theorem box27135_5_gram13_run0_eq : (box27135_5_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491)) = box27135_5_gram13_run0 := by decide +kernel

private theorem box27135_5_gram13_run : box27135_5_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491) = box27135_5_gram13_run0 :=
  box27135_5_gram13_run0_eq

private def box27135_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram13_run0 0 0 4 6 (-57880218239893) false).map Grid.toRows)
private def box27135_5_gram13_left : Option (Grid 12) := box27135_5_gram13_leftRows.map Grid.ofRows
private theorem box27135_5_gram13_left_eq : splitChild? row27135Orientation.signs box27135_5_gram13_run0 0 0 4 6 (-57880218239893) false = box27135_5_gram13_left := by decide +kernel

private def box27135_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram13_run0 0 0 4 6 (-57880218239893) true).map Grid.toRows)
private def box27135_5_gram13_right : Option (Grid 12) := box27135_5_gram13_rightRows.map Grid.ofRows
private theorem box27135_5_gram13_right_eq : splitChild? row27135Orientation.signs box27135_5_gram13_run0 0 0 4 6 (-57880218239893) true = box27135_5_gram13_right := by decide +kernel

private def box27135_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_5_gram14_run0 : Option (Grid 12) := box27135_5_gram14_run0Rows.map Grid.ofRows
private theorem box27135_5_gram14_run0_eq : (box27135_5_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_5_gram14_run0 := by decide +kernel

private theorem box27135_5_gram14_run : box27135_5_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_5_gram14_run0 :=
  box27135_5_gram14_run0_eq

private def box27135_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram14_run0 0 0 0 9 (-97060272494933) false).map Grid.toRows)
private def box27135_5_gram14_left : Option (Grid 12) := box27135_5_gram14_leftRows.map Grid.ofRows
private theorem box27135_5_gram14_left_eq : splitChild? row27135Orientation.signs box27135_5_gram14_run0 0 0 0 9 (-97060272494933) false = box27135_5_gram14_left := by decide +kernel

private def box27135_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram14_run0 0 0 0 9 (-97060272494933) true).map Grid.toRows)
private def box27135_5_gram14_right : Option (Grid 12) := box27135_5_gram14_rightRows.map Grid.ofRows
private theorem box27135_5_gram14_right_eq : splitChild? row27135Orientation.signs box27135_5_gram14_run0 0 0 0 9 (-97060272494933) true = box27135_5_gram14_right := by decide +kernel

private def box27135_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram14_left.bind (run row27135Orientation.signs 32 0x70627642704260424231325021402130521042a642969253a2313250213052103250213052b665a36043325052b665a4a394639454a09340a14093105210a0945391509193409140))).map Grid.toRows)
private def box27135_5_gram15_run0 : Option (Grid 12) := box27135_5_gram15_run0Rows.map Grid.ofRows
private theorem box27135_5_gram15_run0_eq : (box27135_5_gram14_left.bind (run row27135Orientation.signs 32 0x70627642704260424231325021402130521042a642969253a2313250213052103250213052b665a36043325052b665a4a394639454a09340a14093105210a0945391509193409140)) = box27135_5_gram15_run0 := by decide +kernel

private def box27135_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram15_run0.bind (run row27135Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box27135_5_gram15_run32 : Option (Grid 12) := box27135_5_gram15_run32Rows.map Grid.ofRows
private theorem box27135_5_gram15_run32_eq : (box27135_5_gram15_run0.bind (run row27135Orientation.signs 4 0x7062764270426042)) = box27135_5_gram15_run32 := by decide +kernel

private theorem box27135_5_gram15_run : box27135_5_gram14_left.bind (run row27135Orientation.signs 36 0x70627642704260424231325021402130521042a642969253a2313250213052103250213052b665a36043325052b665a4a394639454a09340a14093105210a0945391509193409140) = box27135_5_gram15_run32 :=
  run_from_eq row27135Orientation.signs 32 4 0x70627642704260424231325021402130521042a642969253a2313250213052103250213052b665a36043325052b665a4a394639454a09340a14093105210a0945391509193409140 box27135_5_gram15_run0_eq (box27135_5_gram15_run32_eq)

def box27135_5_gram15 : Tree 12 := .close 36 0x70627642704260424231325021402130521042a642969253a2313250213052103250213052b665a36043325052b665a4a394639454a09340a14093105210a0945391509193409140
private theorem box27135_5_gram15_checked : box27135_5_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram15_run (by decide +kernel)

private def box27135_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140))).map Grid.toRows)
private def box27135_5_gram16_run0 : Option (Grid 12) := box27135_5_gram16_run0Rows.map Grid.ofRows
private theorem box27135_5_gram16_run0_eq : (box27135_5_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140)) = box27135_5_gram16_run0 := by decide +kernel

private theorem box27135_5_gram16_run : box27135_5_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140) = box27135_5_gram16_run0 :=
  box27135_5_gram16_run0_eq

def box27135_5_gram16 : Tree 12 := .close 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140
private theorem box27135_5_gram16_checked : box27135_5_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram16_run (by decide +kernel)

def box27135_5_gram14 : Tree 12 := .split 2 0x92a6a694 0 9 (-97060272494933) box27135_5_gram15 box27135_5_gram16
private theorem box27135_5_gram14_checked : box27135_5_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_5_gram14_run box27135_5_gram14_left_eq box27135_5_gram14_right_eq box27135_5_gram15_checked box27135_5_gram16_checked

private theorem box27135_5_gram17_run : box27135_5_gram13_right.bind (run row27135Orientation.signs 0 0x0) = box27135_5_gram13_right :=
  run_from_zero row27135Orientation.signs 0 box27135_5_gram13_right

private def box27135_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram13_right 0 0 0 9 (-97060272494933) false).map Grid.toRows)
private def box27135_5_gram17_left : Option (Grid 12) := box27135_5_gram17_leftRows.map Grid.ofRows
private theorem box27135_5_gram17_left_eq : splitChild? row27135Orientation.signs box27135_5_gram13_right 0 0 0 9 (-97060272494933) false = box27135_5_gram17_left := by decide +kernel

private def box27135_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram13_right 0 0 0 9 (-97060272494933) true).map Grid.toRows)
private def box27135_5_gram17_right : Option (Grid 12) := box27135_5_gram17_rightRows.map Grid.ofRows
private theorem box27135_5_gram17_right_eq : splitChild? row27135Orientation.signs box27135_5_gram13_right 0 0 0 9 (-97060272494933) true = box27135_5_gram17_right := by decide +kernel

private def box27135_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram17_left.bind (run row27135Orientation.signs 7 0xa394934093105210609450919140))).map Grid.toRows)
private def box27135_5_gram18_run0 : Option (Grid 12) := box27135_5_gram18_run0Rows.map Grid.ofRows
private theorem box27135_5_gram18_run0_eq : (box27135_5_gram17_left.bind (run row27135Orientation.signs 7 0xa394934093105210609450919140)) = box27135_5_gram18_run0 := by decide +kernel

private theorem box27135_5_gram18_run : box27135_5_gram17_left.bind (run row27135Orientation.signs 7 0xa394934093105210609450919140) = box27135_5_gram18_run0 :=
  box27135_5_gram18_run0_eq

private def box27135_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram18_run0 0 0 4 6 (-38431886238790) false).map Grid.toRows)
private def box27135_5_gram18_left : Option (Grid 12) := box27135_5_gram18_leftRows.map Grid.ofRows
private theorem box27135_5_gram18_left_eq : splitChild? row27135Orientation.signs box27135_5_gram18_run0 0 0 4 6 (-38431886238790) false = box27135_5_gram18_left := by decide +kernel

private def box27135_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram18_run0 0 0 4 6 (-38431886238790) true).map Grid.toRows)
private def box27135_5_gram18_right : Option (Grid 12) := box27135_5_gram18_rightRows.map Grid.ofRows
private theorem box27135_5_gram18_right_eq : splitChild? row27135Orientation.signs box27135_5_gram18_run0 0 0 4 6 (-38431886238790) true = box27135_5_gram18_right := by decide +kernel

private def box27135_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram18_left.bind (run row27135Orientation.signs 21 0x403232414231219092503250914052104296906292504230213052b665a39253325052b665a4a6946394))).map Grid.toRows)
private def box27135_5_gram19_run0 : Option (Grid 12) := box27135_5_gram19_run0Rows.map Grid.ofRows
private theorem box27135_5_gram19_run0_eq : (box27135_5_gram18_left.bind (run row27135Orientation.signs 21 0x403232414231219092503250914052104296906292504230213052b665a39253325052b665a4a6946394)) = box27135_5_gram19_run0 := by decide +kernel

private theorem box27135_5_gram19_run : box27135_5_gram18_left.bind (run row27135Orientation.signs 21 0x403232414231219092503250914052104296906292504230213052b665a39253325052b665a4a6946394) = box27135_5_gram19_run0 :=
  box27135_5_gram19_run0_eq

def box27135_5_gram19 : Tree 12 := .close 21 0x403232414231219092503250914052104296906292504230213052b665a39253325052b665a4a6946394
private theorem box27135_5_gram19_checked : box27135_5_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram19_run (by decide +kernel)

private def box27135_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram18_right.bind (run row27135Orientation.signs 4 0x6340a69463946094))).map Grid.toRows)
private def box27135_5_gram20_run0 : Option (Grid 12) := box27135_5_gram20_run0Rows.map Grid.ofRows
private theorem box27135_5_gram20_run0_eq : (box27135_5_gram18_right.bind (run row27135Orientation.signs 4 0x6340a69463946094)) = box27135_5_gram20_run0 := by decide +kernel

private theorem box27135_5_gram20_run : box27135_5_gram18_right.bind (run row27135Orientation.signs 4 0x6340a69463946094) = box27135_5_gram20_run0 :=
  box27135_5_gram20_run0_eq

private def box27135_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram20_run0 0 0 0 9 (-109493375759322) false).map Grid.toRows)
private def box27135_5_gram20_left : Option (Grid 12) := box27135_5_gram20_leftRows.map Grid.ofRows
private theorem box27135_5_gram20_left_eq : splitChild? row27135Orientation.signs box27135_5_gram20_run0 0 0 0 9 (-109493375759322) false = box27135_5_gram20_left := by decide +kernel

private def box27135_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram20_run0 0 0 0 9 (-109493375759322) true).map Grid.toRows)
private def box27135_5_gram20_right : Option (Grid 12) := box27135_5_gram20_rightRows.map Grid.ofRows
private theorem box27135_5_gram20_right_eq : splitChild? row27135Orientation.signs box27135_5_gram20_run0 0 0 0 9 (-109493375759322) true = box27135_5_gram20_right := by decide +kernel

private def box27135_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram20_left.bind (run row27135Orientation.signs 10 0x90629231325052b665a3a6935391509193409140))).map Grid.toRows)
private def box27135_5_gram21_run0 : Option (Grid 12) := box27135_5_gram21_run0Rows.map Grid.ofRows
private theorem box27135_5_gram21_run0_eq : (box27135_5_gram20_left.bind (run row27135Orientation.signs 10 0x90629231325052b665a3a6935391509193409140)) = box27135_5_gram21_run0 := by decide +kernel

private theorem box27135_5_gram21_run : box27135_5_gram20_left.bind (run row27135Orientation.signs 10 0x90629231325052b665a3a6935391509193409140) = box27135_5_gram21_run0 :=
  box27135_5_gram21_run0_eq

def box27135_5_gram21 : Tree 12 := .close 10 0x90629231325052b665a3a6935391509193409140
private theorem box27135_5_gram21_checked : box27135_5_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram21_run (by decide +kernel)

private def box27135_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram20_right.bind (run row27135Orientation.signs 11 0x906292313250521052b665a353915091219093409140))).map Grid.toRows)
private def box27135_5_gram22_run0 : Option (Grid 12) := box27135_5_gram22_run0Rows.map Grid.ofRows
private theorem box27135_5_gram22_run0_eq : (box27135_5_gram20_right.bind (run row27135Orientation.signs 11 0x906292313250521052b665a353915091219093409140)) = box27135_5_gram22_run0 := by decide +kernel

private theorem box27135_5_gram22_run : box27135_5_gram20_right.bind (run row27135Orientation.signs 11 0x906292313250521052b665a353915091219093409140) = box27135_5_gram22_run0 :=
  box27135_5_gram22_run0_eq

def box27135_5_gram22 : Tree 12 := .close 11 0x906292313250521052b665a353915091219093409140
private theorem box27135_5_gram22_checked : box27135_5_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram22_run (by decide +kernel)

def box27135_5_gram20 : Tree 12 := .split 4 0x6340a69463946094 0 9 (-109493375759322) box27135_5_gram21 box27135_5_gram22
private theorem box27135_5_gram20_checked : box27135_5_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram20_run box27135_5_gram20_left_eq box27135_5_gram20_right_eq box27135_5_gram21_checked box27135_5_gram22_checked

def box27135_5_gram18 : Tree 12 := .split 7 0xa394934093105210609450919140 4 6 (-38431886238790) box27135_5_gram19 box27135_5_gram20
private theorem box27135_5_gram18_checked : box27135_5_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27135_5_gram18_run box27135_5_gram18_left_eq box27135_5_gram18_right_eq box27135_5_gram19_checked box27135_5_gram20_checked

private def box27135_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram17_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310))).map Grid.toRows)
private def box27135_5_gram23_run0 : Option (Grid 12) := box27135_5_gram23_run0Rows.map Grid.ofRows
private theorem box27135_5_gram23_run0_eq : (box27135_5_gram17_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310)) = box27135_5_gram23_run0 := by decide +kernel

private theorem box27135_5_gram23_run : box27135_5_gram17_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310) = box27135_5_gram23_run0 :=
  box27135_5_gram23_run0_eq

private def box27135_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram23_run0 0 0 4 6 (-38431886238790) false).map Grid.toRows)
private def box27135_5_gram23_left : Option (Grid 12) := box27135_5_gram23_leftRows.map Grid.ofRows
private theorem box27135_5_gram23_left_eq : splitChild? row27135Orientation.signs box27135_5_gram23_run0 0 0 4 6 (-38431886238790) false = box27135_5_gram23_left := by decide +kernel

private def box27135_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram23_run0 0 0 4 6 (-38431886238790) true).map Grid.toRows)
private def box27135_5_gram23_right : Option (Grid 12) := box27135_5_gram23_rightRows.map Grid.ofRows
private theorem box27135_5_gram23_right_eq : splitChild? row27135Orientation.signs box27135_5_gram23_run0 0 0 4 6 (-38431886238790) true = box27135_5_gram23_right := by decide +kernel

private def box27135_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram23_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694))).map Grid.toRows)
private def box27135_5_gram24_run0 : Option (Grid 12) := box27135_5_gram24_run0Rows.map Grid.ofRows
private theorem box27135_5_gram24_run0_eq : (box27135_5_gram23_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694)) = box27135_5_gram24_run0 := by decide +kernel

private theorem box27135_5_gram24_run : box27135_5_gram23_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694) = box27135_5_gram24_run0 :=
  box27135_5_gram24_run0_eq

def box27135_5_gram24 : Tree 12 := .close 11 0x20966094607476a2a2319250325060a952b665a4a694
private theorem box27135_5_gram24_checked : box27135_5_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram24_run (by decide +kernel)

private def box27135_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram23_right.bind (run row27135Orientation.signs 23 0xa0727062a23132a0a14060747064a072a23132502130762052b66074706432506540762052b66074706465406094))).map Grid.toRows)
private def box27135_5_gram25_run0 : Option (Grid 12) := box27135_5_gram25_run0Rows.map Grid.ofRows
private theorem box27135_5_gram25_run0_eq : (box27135_5_gram23_right.bind (run row27135Orientation.signs 23 0xa0727062a23132a0a14060747064a072a23132502130762052b66074706432506540762052b66074706465406094)) = box27135_5_gram25_run0 := by decide +kernel

private theorem box27135_5_gram25_run : box27135_5_gram23_right.bind (run row27135Orientation.signs 23 0xa0727062a23132a0a14060747064a072a23132502130762052b66074706432506540762052b66074706465406094) = box27135_5_gram25_run0 :=
  box27135_5_gram25_run0_eq

def box27135_5_gram25 : Tree 12 := .close 23 0xa0727062a23132a0a14060747064a072a23132502130762052b66074706432506540762052b66074706465406094
private theorem box27135_5_gram25_checked : box27135_5_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram25_run (by decide +kernel)

def box27135_5_gram23 : Tree 12 := .split 12 0x52105091a14095a3534154a070a4a394a094934091409310 4 6 (-38431886238790) box27135_5_gram24 box27135_5_gram25
private theorem box27135_5_gram23_checked : box27135_5_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram23_run box27135_5_gram23_left_eq box27135_5_gram23_right_eq box27135_5_gram24_checked box27135_5_gram25_checked

def box27135_5_gram17 : Tree 12 := .split 0 0x0 0 9 (-97060272494933) box27135_5_gram18 box27135_5_gram23
private theorem box27135_5_gram17_checked : box27135_5_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram17_run box27135_5_gram17_left_eq box27135_5_gram17_right_eq box27135_5_gram18_checked box27135_5_gram23_checked

def box27135_5_gram13 : Tree 12 := .split 5 0x504154a0a09450435491 4 6 (-57880218239893) box27135_5_gram14 box27135_5_gram17
private theorem box27135_5_gram13_checked : box27135_5_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram13_run box27135_5_gram13_left_eq box27135_5_gram13_right_eq box27135_5_gram14_checked box27135_5_gram17_checked

def box27135_5_gram3 : Tree 12 := .split 0 0x0 0 9 (-121926479023710) box27135_5_gram4 box27135_5_gram13
private theorem box27135_5_gram3_checked : box27135_5_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram3_run box27135_5_gram3_left_eq box27135_5_gram3_right_eq box27135_5_gram4_checked box27135_5_gram13_checked

def box27135_5_gram1 : Tree 12 := .split 0 0x0 4 6 (-96776882242099) box27135_5_gram2 box27135_5_gram3
private theorem box27135_5_gram1_checked : box27135_5_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_5_gram1_run box27135_5_gram1_left_eq box27135_5_gram1_right_eq box27135_5_gram2_checked box27135_5_gram3_checked

private def box27135_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a09490a5a094a05353415041549090a5a09490a5a09450919310))).map Grid.toRows)
private def box27135_5_gram26_run0 : Option (Grid 12) := box27135_5_gram26_run0Rows.map Grid.ofRows
private theorem box27135_5_gram26_run0_eq : (box27135_5_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a09490a5a094a05353415041549090a5a09490a5a09450919310)) = box27135_5_gram26_run0 := by decide +kernel

private def box27135_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram26_run0.bind (run row27135Orientation.signs 31 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a05353415041))).map Grid.toRows)
private def box27135_5_gram26_run32 : Option (Grid 12) := box27135_5_gram26_run32Rows.map Grid.ofRows
private theorem box27135_5_gram26_run32_eq : (box27135_5_gram26_run0.bind (run row27135Orientation.signs 31 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a05353415041)) = box27135_5_gram26_run32 := by decide +kernel

private theorem box27135_5_gram26_run : box27135_5_gram0_right.bind (run row27135Orientation.signs 63 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a09490a5a094a05353415041549090a5a09490a5a09450919310) = box27135_5_gram26_run32 :=
  run_from_eq row27135Orientation.signs 32 31 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a09490a5a094a05353415041549090a5a09490a5a09450919310 box27135_5_gram26_run0_eq (box27135_5_gram26_run32_eq)

private def box27135_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram26_run32 0 0 4 6 (-96776882242099) false).map Grid.toRows)
private def box27135_5_gram26_left : Option (Grid 12) := box27135_5_gram26_leftRows.map Grid.ofRows
private theorem box27135_5_gram26_left_eq : splitChild? row27135Orientation.signs box27135_5_gram26_run32 0 0 4 6 (-96776882242099) false = box27135_5_gram26_left := by decide +kernel

private def box27135_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram26_run32 0 0 4 6 (-96776882242099) true).map Grid.toRows)
private def box27135_5_gram26_right : Option (Grid 12) := box27135_5_gram26_rightRows.map Grid.ofRows
private theorem box27135_5_gram26_right_eq : splitChild? row27135Orientation.signs box27135_5_gram26_run32 0 0 4 6 (-96776882242099) true = box27135_5_gram26_right := by decide +kernel

private def box27135_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram26_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_5_gram27_run0 : Option (Grid 12) := box27135_5_gram27_run0Rows.map Grid.ofRows
private theorem box27135_5_gram27_run0_eq : (box27135_5_gram26_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_5_gram27_run0 := by decide +kernel

private theorem box27135_5_gram27_run : box27135_5_gram26_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_5_gram27_run0 :=
  box27135_5_gram27_run0_eq

def box27135_5_gram27 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_5_gram27_checked : box27135_5_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram27_run (by decide +kernel)

private def box27135_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram26_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a05490))).map Grid.toRows)
private def box27135_5_gram28_run0 : Option (Grid 12) := box27135_5_gram28_run0Rows.map Grid.ofRows
private theorem box27135_5_gram28_run0_eq : (box27135_5_gram26_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a05490)) = box27135_5_gram28_run0 := by decide +kernel

private def box27135_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram28_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394))).map Grid.toRows)
private def box27135_5_gram28_run32 : Option (Grid 12) := box27135_5_gram28_run32Rows.map Grid.ofRows
private theorem box27135_5_gram28_run32_eq : (box27135_5_gram28_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394)) = box27135_5_gram28_run32 := by decide +kernel

private def box27135_5_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram28_run32.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a05353415041))).map Grid.toRows)
private def box27135_5_gram28_run64 : Option (Grid 12) := box27135_5_gram28_run64Rows.map Grid.ofRows
private theorem box27135_5_gram28_run64_eq : (box27135_5_gram28_run32.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a05353415041)) = box27135_5_gram28_run64 := by decide +kernel

private def box27135_5_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram28_run64.bind (run row27135Orientation.signs 10 0x90a5a394a094a0535341504195a05490934090a5))).map Grid.toRows)
private def box27135_5_gram28_run96 : Option (Grid 12) := box27135_5_gram28_run96Rows.map Grid.ofRows
private theorem box27135_5_gram28_run96_eq : (box27135_5_gram28_run64.bind (run row27135Orientation.signs 10 0x90a5a394a094a0535341504195a05490934090a5)) = box27135_5_gram28_run96 := by decide +kernel

private theorem box27135_5_gram28_run : box27135_5_gram26_right.bind (run row27135Orientation.signs 106 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a05490) = box27135_5_gram28_run96 :=
  run_from_eq row27135Orientation.signs 32 74 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a05490 box27135_5_gram28_run0_eq (run_from_eq row27135Orientation.signs 32 42 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394 box27135_5_gram28_run32_eq (run_from_eq row27135Orientation.signs 32 10 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a05353415041 box27135_5_gram28_run64_eq (box27135_5_gram28_run96_eq)))

private def box27135_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram28_run96 0 0 4 6 (-57880218239893) false).map Grid.toRows)
private def box27135_5_gram28_left : Option (Grid 12) := box27135_5_gram28_leftRows.map Grid.ofRows
private theorem box27135_5_gram28_left_eq : splitChild? row27135Orientation.signs box27135_5_gram28_run96 0 0 4 6 (-57880218239893) false = box27135_5_gram28_left := by decide +kernel

private def box27135_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_5_gram28_run96 0 0 4 6 (-57880218239893) true).map Grid.toRows)
private def box27135_5_gram28_right : Option (Grid 12) := box27135_5_gram28_rightRows.map Grid.ofRows
private theorem box27135_5_gram28_right_eq : splitChild? row27135Orientation.signs box27135_5_gram28_run96 0 0 4 6 (-57880218239893) true = box27135_5_gram28_right := by decide +kernel

private def box27135_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram28_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694))).map Grid.toRows)
private def box27135_5_gram29_run0 : Option (Grid 12) := box27135_5_gram29_run0Rows.map Grid.ofRows
private theorem box27135_5_gram29_run0_eq : (box27135_5_gram28_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694)) = box27135_5_gram29_run0 := by decide +kernel

private theorem box27135_5_gram29_run : box27135_5_gram28_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694) = box27135_5_gram29_run0 :=
  box27135_5_gram29_run0_eq

def box27135_5_gram29 : Tree 12 := .close 9 0xa072a2313250a140521052b665a470a4a694
private theorem box27135_5_gram29_checked : box27135_5_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27135_5_gram29_run (by decide +kernel)

private def box27135_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram28_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_5_gram30_run0 : Option (Grid 12) := box27135_5_gram30_run0Rows.map Grid.ofRows
private theorem box27135_5_gram30_run0_eq : (box27135_5_gram28_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_5_gram30_run0 := by decide +kernel

private def box27135_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram30_run0.bind (run row27135Orientation.signs 32 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094))).map Grid.toRows)
private def box27135_5_gram30_run32 : Option (Grid 12) := box27135_5_gram30_run32Rows.map Grid.ofRows
private theorem box27135_5_gram30_run32_eq : (box27135_5_gram30_run0.bind (run row27135Orientation.signs 32 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094)) = box27135_5_gram30_run32 := by decide +kernel

private def box27135_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_5_gram30_run32.bind (run row27135Orientation.signs 11 0xa072a231325052a7a231325052b65041549095407540))).map Grid.toRows)
private def box27135_5_gram30_run64 : Option (Grid 12) := box27135_5_gram30_run64Rows.map Grid.ofRows
private theorem box27135_5_gram30_run64_eq : (box27135_5_gram30_run32.bind (run row27135Orientation.signs 11 0xa072a231325052a7a231325052b65041549095407540)) = box27135_5_gram30_run64 := by decide +kernel

private theorem box27135_5_gram30_run : box27135_5_gram28_right.bind (run row27135Orientation.signs 75 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_5_gram30_run64 :=
  run_from_eq row27135Orientation.signs 32 43 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_5_gram30_run0_eq (run_from_eq row27135Orientation.signs 32 11 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094 box27135_5_gram30_run32_eq (box27135_5_gram30_run64_eq))

def box27135_5_gram30 : Tree 12 := .close 75 0xa072a231325052a7a231325052b65041549095407540654090a5a0946072504195a05490954090a570a4a094a0535341504195a05490954090a5a394a094a0535341504195a0549095409340a140521090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340
private theorem box27135_5_gram30_checked : box27135_5_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27135_5_gram30_run (by decide +kernel)

def box27135_5_gram28 : Tree 12 := .split 106 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a05490 4 6 (-57880218239893) box27135_5_gram29 box27135_5_gram30
private theorem box27135_5_gram28_checked : box27135_5_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram28_run box27135_5_gram28_left_eq box27135_5_gram28_right_eq box27135_5_gram29_checked box27135_5_gram30_checked

def box27135_5_gram26 : Tree 12 := .split 63 0x90a5a394a094a0535341504195a05490934090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a09490a5a094a05353415041549090a5a09490a5a09450919310 4 6 (-96776882242099) box27135_5_gram27 box27135_5_gram28
private theorem box27135_5_gram26_checked : box27135_5_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_5_gram26_run box27135_5_gram26_left_eq box27135_5_gram26_right_eq box27135_5_gram27_checked box27135_5_gram28_checked

def box27135_5_gram0 : Tree 12 := .split 9 0x21303210213032102130321064a9a0439041 0 9 (-72194065966156) box27135_5_gram1 box27135_5_gram26
private theorem box27135_5_gram0_checked : box27135_5_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_5_start = true :=
  Tree.checkToFrom_split_eq box27135_5_gram0_run box27135_5_gram0_left_eq box27135_5_gram0_right_eq box27135_5_gram1_checked box27135_5_gram26_checked

def box27135_5 : CoherenceTree 12 := .box box27135_5_gram0

theorem box27135_5_checked : box27135_5.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27135_5_gram0)
    box27135_5_start_eq box27135_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
