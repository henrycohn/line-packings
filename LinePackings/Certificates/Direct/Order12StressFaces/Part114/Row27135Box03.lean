module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27135_3_start : Option (Grid 12) := box27135_3_startRows.map Grid.ofRows
private theorem box27135_3_start_eq : (some (angleStart row27135Pattern row27135Cuts (204896190859312, 205265626766245))) = box27135_3_start := by decide +kernel

private def box27135_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_start.bind (run row27135Orientation.signs 13 0x2130321021303210213032102130321064a9a043904121303210))).map Grid.toRows)
private def box27135_3_gram0_run0 : Option (Grid 12) := box27135_3_gram0_run0Rows.map Grid.ofRows
private theorem box27135_3_gram0_run0_eq : (box27135_3_start.bind (run row27135Orientation.signs 13 0x2130321021303210213032102130321064a9a043904121303210)) = box27135_3_gram0_run0 := by decide +kernel

private theorem box27135_3_gram0_run : box27135_3_start.bind (run row27135Orientation.signs 13 0x2130321021303210213032102130321064a9a043904121303210) = box27135_3_gram0_run0 :=
  box27135_3_gram0_run0_eq

private def box27135_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram0_run0 0 0 0 9 (-74534636932873) false).map Grid.toRows)
private def box27135_3_gram0_left : Option (Grid 12) := box27135_3_gram0_leftRows.map Grid.ofRows
private theorem box27135_3_gram0_left_eq : splitChild? row27135Orientation.signs box27135_3_gram0_run0 0 0 0 9 (-74534636932873) false = box27135_3_gram0_left := by decide +kernel

private def box27135_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram0_run0 0 0 0 9 (-74534636932873) true).map Grid.toRows)
private def box27135_3_gram0_right : Option (Grid 12) := box27135_3_gram0_rightRows.map Grid.ofRows
private theorem box27135_3_gram0_right_eq : splitChild? row27135Orientation.signs box27135_3_gram0_run0 0 0 0 9 (-74534636932873) true = box27135_3_gram0_right := by decide +kernel

private theorem box27135_3_gram1_run : box27135_3_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_3_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_3_gram0_left

private def box27135_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram0_left 0 0 4 6 (-95205771870565) false).map Grid.toRows)
private def box27135_3_gram1_left : Option (Grid 12) := box27135_3_gram1_leftRows.map Grid.ofRows
private theorem box27135_3_gram1_left_eq : splitChild? row27135Orientation.signs box27135_3_gram0_left 0 0 4 6 (-95205771870565) false = box27135_3_gram1_left := by decide +kernel

private def box27135_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram0_left 0 0 4 6 (-95205771870565) true).map Grid.toRows)
private def box27135_3_gram1_right : Option (Grid 12) := box27135_3_gram1_rightRows.map Grid.ofRows
private theorem box27135_3_gram1_right_eq : splitChild? row27135Orientation.signs box27135_3_gram0_left 0 0 4 6 (-95205771870565) true = box27135_3_gram1_right := by decide +kernel

private def box27135_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_3_gram2_run0 : Option (Grid 12) := box27135_3_gram2_run0Rows.map Grid.ofRows
private theorem box27135_3_gram2_run0_eq : (box27135_3_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694)) = box27135_3_gram2_run0 := by decide +kernel

private theorem box27135_3_gram2_run : box27135_3_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694) = box27135_3_gram2_run0 :=
  box27135_3_gram2_run0_eq

def box27135_3_gram2 : Tree 12 := .close 12 0x642064a942a64296a694607464a992a676a4a69464a9a694
private theorem box27135_3_gram2_checked : box27135_3_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram2_run (by decide +kernel)

private theorem box27135_3_gram3_run : box27135_3_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_3_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_3_gram1_right

private def box27135_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram1_right 0 0 0 9 (-124422099191844) false).map Grid.toRows)
private def box27135_3_gram3_left : Option (Grid 12) := box27135_3_gram3_leftRows.map Grid.ofRows
private theorem box27135_3_gram3_left_eq : splitChild? row27135Orientation.signs box27135_3_gram1_right 0 0 0 9 (-124422099191844) false = box27135_3_gram3_left := by decide +kernel

private def box27135_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram1_right 0 0 0 9 (-124422099191844) true).map Grid.toRows)
private def box27135_3_gram3_right : Option (Grid 12) := box27135_3_gram3_rightRows.map Grid.ofRows
private theorem box27135_3_gram3_right_eq : splitChild? row27135Orientation.signs box27135_3_gram1_right 0 0 0 9 (-124422099191844) true = box27135_3_gram3_right := by decide +kernel

private def box27135_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340))).map Grid.toRows)
private def box27135_3_gram4_run0 : Option (Grid 12) := box27135_3_gram4_run0Rows.map Grid.ofRows
private theorem box27135_3_gram4_run0_eq : (box27135_3_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340)) = box27135_3_gram4_run0 := by decide +kernel

private theorem box27135_3_gram4_run : box27135_3_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340) = box27135_3_gram4_run0 :=
  box27135_3_gram4_run0_eq

private def box27135_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram4_run0 0 0 4 6 (-56017018513604) false).map Grid.toRows)
private def box27135_3_gram4_left : Option (Grid 12) := box27135_3_gram4_leftRows.map Grid.ofRows
private theorem box27135_3_gram4_left_eq : splitChild? row27135Orientation.signs box27135_3_gram4_run0 0 0 4 6 (-56017018513604) false = box27135_3_gram4_left := by decide +kernel

private def box27135_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram4_run0 0 0 4 6 (-56017018513604) true).map Grid.toRows)
private def box27135_3_gram4_right : Option (Grid 12) := box27135_3_gram4_rightRows.map Grid.ofRows
private theorem box27135_3_gram4_right_eq : splitChild? row27135Orientation.signs box27135_3_gram4_run0 0 0 4 6 (-56017018513604) true = box27135_3_gram4_right := by decide +kernel

private theorem box27135_3_gram5_run : box27135_3_gram4_left.bind (run row27135Orientation.signs 0 0x0) = box27135_3_gram4_left :=
  run_from_zero row27135Orientation.signs 0 box27135_3_gram4_left

private def box27135_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram4_left 0 0 4 6 (-75611395192085) false).map Grid.toRows)
private def box27135_3_gram5_left : Option (Grid 12) := box27135_3_gram5_leftRows.map Grid.ofRows
private theorem box27135_3_gram5_left_eq : splitChild? row27135Orientation.signs box27135_3_gram4_left 0 0 4 6 (-75611395192085) false = box27135_3_gram5_left := by decide +kernel

private def box27135_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram4_left 0 0 4 6 (-75611395192085) true).map Grid.toRows)
private def box27135_3_gram5_right : Option (Grid 12) := box27135_3_gram5_rightRows.map Grid.ofRows
private theorem box27135_3_gram5_right_eq : splitChild? row27135Orientation.signs box27135_3_gram4_left 0 0 4 6 (-75611395192085) true = box27135_3_gram5_right := by decide +kernel

private def box27135_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_3_gram6_run0 : Option (Grid 12) := box27135_3_gram6_run0Rows.map Grid.ofRows
private theorem box27135_3_gram6_run0_eq : (box27135_3_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_3_gram6_run0 := by decide +kernel

private theorem box27135_3_gram6_run : box27135_3_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_3_gram6_run0 :=
  box27135_3_gram6_run0_eq

def box27135_3_gram6 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_3_gram6_checked : box27135_3_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram6_run (by decide +kernel)

private def box27135_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_3_gram7_run0 : Option (Grid 12) := box27135_3_gram7_run0Rows.map Grid.ofRows
private theorem box27135_3_gram7_run0_eq : (box27135_3_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_3_gram7_run0 := by decide +kernel

private theorem box27135_3_gram7_run : box27135_3_gram5_right.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_3_gram7_run0 :=
  box27135_3_gram7_run0_eq

def box27135_3_gram7 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_3_gram7_checked : box27135_3_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram7_run (by decide +kernel)

def box27135_3_gram5 : Tree 12 := .split 0 0x0 4 6 (-75611395192085) box27135_3_gram6 box27135_3_gram7
private theorem box27135_3_gram5_checked : box27135_3_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_3_gram5_run box27135_3_gram5_left_eq box27135_3_gram5_right_eq box27135_3_gram6_checked box27135_3_gram7_checked

private def box27135_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094))).map Grid.toRows)
private def box27135_3_gram8_run0 : Option (Grid 12) := box27135_3_gram8_run0Rows.map Grid.ofRows
private theorem box27135_3_gram8_run0_eq : (box27135_3_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094)) = box27135_3_gram8_run0 := by decide +kernel

private theorem box27135_3_gram8_run : box27135_3_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094) = box27135_3_gram8_run0 :=
  box27135_3_gram8_run0_eq

private def box27135_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram8_run0 0 0 0 9 (-148855684347069) false).map Grid.toRows)
private def box27135_3_gram8_left : Option (Grid 12) := box27135_3_gram8_leftRows.map Grid.ofRows
private theorem box27135_3_gram8_left_eq : splitChild? row27135Orientation.signs box27135_3_gram8_run0 0 0 0 9 (-148855684347069) false = box27135_3_gram8_left := by decide +kernel

private def box27135_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram8_run0 0 0 0 9 (-148855684347069) true).map Grid.toRows)
private def box27135_3_gram8_right : Option (Grid 12) := box27135_3_gram8_rightRows.map Grid.ofRows
private theorem box27135_3_gram8_right_eq : splitChild? row27135Orientation.signs box27135_3_gram8_run0 0 0 0 9 (-148855684347069) true = box27135_3_gram8_right := by decide +kernel

private def box27135_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_3_gram9_run0 : Option (Grid 12) := box27135_3_gram9_run0Rows.map Grid.ofRows
private theorem box27135_3_gram9_run0_eq : (box27135_3_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_3_gram9_run0 := by decide +kernel

private theorem box27135_3_gram9_run : box27135_3_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_3_gram9_run0 :=
  box27135_3_gram9_run0_eq

def box27135_3_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_3_gram9_checked : box27135_3_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram9_run (by decide +kernel)

private def box27135_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram8_right.bind (run row27135Orientation.signs 5 0x91a4a193a140a0949340))).map Grid.toRows)
private def box27135_3_gram10_run0 : Option (Grid 12) := box27135_3_gram10_run0Rows.map Grid.ofRows
private theorem box27135_3_gram10_run0_eq : (box27135_3_gram8_right.bind (run row27135Orientation.signs 5 0x91a4a193a140a0949340)) = box27135_3_gram10_run0 := by decide +kernel

private theorem box27135_3_gram10_run : box27135_3_gram8_right.bind (run row27135Orientation.signs 5 0x91a4a193a140a0949340) = box27135_3_gram10_run0 :=
  box27135_3_gram10_run0_eq

private def box27135_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram10_run0 0 0 4 6 (-36422641835123) false).map Grid.toRows)
private def box27135_3_gram10_left : Option (Grid 12) := box27135_3_gram10_leftRows.map Grid.ofRows
private theorem box27135_3_gram10_left_eq : splitChild? row27135Orientation.signs box27135_3_gram10_run0 0 0 4 6 (-36422641835123) false = box27135_3_gram10_left := by decide +kernel

private def box27135_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram10_run0 0 0 4 6 (-36422641835123) true).map Grid.toRows)
private def box27135_3_gram10_right : Option (Grid 12) := box27135_3_gram10_rightRows.map Grid.ofRows
private theorem box27135_3_gram10_right_eq : splitChild? row27135Orientation.signs box27135_3_gram10_run0 0 0 4 6 (-36422641835123) true = box27135_3_gram10_right := by decide +kernel

private def box27135_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram10_left.bind (run row27135Orientation.signs 12 0x6042423142a0a2902190a26091404296a094906292a6a694))).map Grid.toRows)
private def box27135_3_gram11_run0 : Option (Grid 12) := box27135_3_gram11_run0Rows.map Grid.ofRows
private theorem box27135_3_gram11_run0_eq : (box27135_3_gram10_left.bind (run row27135Orientation.signs 12 0x6042423142a0a2902190a26091404296a094906292a6a694)) = box27135_3_gram11_run0 := by decide +kernel

private theorem box27135_3_gram11_run : box27135_3_gram10_left.bind (run row27135Orientation.signs 12 0x6042423142a0a2902190a26091404296a094906292a6a694) = box27135_3_gram11_run0 :=
  box27135_3_gram11_run0_eq

def box27135_3_gram11 : Tree 12 := .close 12 0x6042423142a0a2902190a26091404296a094906292a6a694
private theorem box27135_3_gram11_checked : box27135_3_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram11_run (by decide +kernel)

private def box27135_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram10_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094))).map Grid.toRows)
private def box27135_3_gram12_run0 : Option (Grid 12) := box27135_3_gram12_run0Rows.map Grid.ofRows
private theorem box27135_3_gram12_run0_eq : (box27135_3_gram10_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094)) = box27135_3_gram12_run0 := by decide +kernel

private theorem box27135_3_gram12_run : box27135_3_gram10_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094) = box27135_3_gram12_run0 :=
  box27135_3_gram12_run0_eq

def box27135_3_gram12 : Tree 12 := .close 6 0x932121909260216061406094
private theorem box27135_3_gram12_checked : box27135_3_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram12_run (by decide +kernel)

def box27135_3_gram10 : Tree 12 := .split 5 0x91a4a193a140a0949340 4 6 (-36422641835123) box27135_3_gram11 box27135_3_gram12
private theorem box27135_3_gram10_checked : box27135_3_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram10_run box27135_3_gram10_left_eq box27135_3_gram10_right_eq box27135_3_gram11_checked box27135_3_gram12_checked

def box27135_3_gram8 : Tree 12 := .split 6 0x61a4a140a064a69461946094 0 9 (-148855684347069) box27135_3_gram9 box27135_3_gram10
private theorem box27135_3_gram8_checked : box27135_3_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram8_run box27135_3_gram8_left_eq box27135_3_gram8_right_eq box27135_3_gram9_checked box27135_3_gram10_checked

def box27135_3_gram4 : Tree 12 := .split 3 0x6094a1939340 4 6 (-56017018513604) box27135_3_gram5 box27135_3_gram8
private theorem box27135_3_gram4_checked : box27135_3_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_3_gram4_run box27135_3_gram4_left_eq box27135_3_gram4_right_eq box27135_3_gram5_checked box27135_3_gram8_checked

private def box27135_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094))).map Grid.toRows)
private def box27135_3_gram13_run0 : Option (Grid 12) := box27135_3_gram13_run0Rows.map Grid.ofRows
private theorem box27135_3_gram13_run0_eq : (box27135_3_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094)) = box27135_3_gram13_run0 := by decide +kernel

private theorem box27135_3_gram13_run : box27135_3_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094) = box27135_3_gram13_run0 :=
  box27135_3_gram13_run0_eq

private def box27135_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram13_run0 0 0 4 6 (-56017018513604) false).map Grid.toRows)
private def box27135_3_gram13_left : Option (Grid 12) := box27135_3_gram13_leftRows.map Grid.ofRows
private theorem box27135_3_gram13_left_eq : splitChild? row27135Orientation.signs box27135_3_gram13_run0 0 0 4 6 (-56017018513604) false = box27135_3_gram13_left := by decide +kernel

private def box27135_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram13_run0 0 0 4 6 (-56017018513604) true).map Grid.toRows)
private def box27135_3_gram13_right : Option (Grid 12) := box27135_3_gram13_rightRows.map Grid.ofRows
private theorem box27135_3_gram13_right_eq : splitChild? row27135Orientation.signs box27135_3_gram13_run0 0 0 4 6 (-56017018513604) true = box27135_3_gram13_right := by decide +kernel

private def box27135_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram13_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_3_gram14_run0 : Option (Grid 12) := box27135_3_gram14_run0Rows.map Grid.ofRows
private theorem box27135_3_gram14_run0_eq : (box27135_3_gram13_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_3_gram14_run0 := by decide +kernel

private theorem box27135_3_gram14_run : box27135_3_gram13_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_3_gram14_run0 :=
  box27135_3_gram14_run0_eq

private def box27135_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram14_run0 0 0 0 9 (-99478368062359) false).map Grid.toRows)
private def box27135_3_gram14_left : Option (Grid 12) := box27135_3_gram14_leftRows.map Grid.ofRows
private theorem box27135_3_gram14_left_eq : splitChild? row27135Orientation.signs box27135_3_gram14_run0 0 0 0 9 (-99478368062359) false = box27135_3_gram14_left := by decide +kernel

private def box27135_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram14_run0 0 0 0 9 (-99478368062359) true).map Grid.toRows)
private def box27135_3_gram14_right : Option (Grid 12) := box27135_3_gram14_rightRows.map Grid.ofRows
private theorem box27135_3_gram14_right_eq : splitChild? row27135Orientation.signs box27135_3_gram14_run0 0 0 0 9 (-99478368062359) true = box27135_3_gram14_right := by decide +kernel

private def box27135_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram14_left.bind (run row27135Orientation.signs 32 0x70627642704260424231325021402130521052b642a6429665a392536043a2313250213052b665a4a394639454a032509340a1409310521052b665a4a09453915091549093409140))).map Grid.toRows)
private def box27135_3_gram15_run0 : Option (Grid 12) := box27135_3_gram15_run0Rows.map Grid.ofRows
private theorem box27135_3_gram15_run0_eq : (box27135_3_gram14_left.bind (run row27135Orientation.signs 32 0x70627642704260424231325021402130521052b642a6429665a392536043a2313250213052b665a4a394639454a032509340a1409310521052b665a4a09453915091549093409140)) = box27135_3_gram15_run0 := by decide +kernel

private def box27135_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram15_run0.bind (run row27135Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box27135_3_gram15_run32 : Option (Grid 12) := box27135_3_gram15_run32Rows.map Grid.ofRows
private theorem box27135_3_gram15_run32_eq : (box27135_3_gram15_run0.bind (run row27135Orientation.signs 4 0x7062764270426042)) = box27135_3_gram15_run32 := by decide +kernel

private theorem box27135_3_gram15_run : box27135_3_gram14_left.bind (run row27135Orientation.signs 36 0x70627642704260424231325021402130521052b642a6429665a392536043a2313250213052b665a4a394639454a032509340a1409310521052b665a4a09453915091549093409140) = box27135_3_gram15_run32 :=
  run_from_eq row27135Orientation.signs 32 4 0x70627642704260424231325021402130521052b642a6429665a392536043a2313250213052b665a4a394639454a032509340a1409310521052b665a4a09453915091549093409140 box27135_3_gram15_run0_eq (box27135_3_gram15_run32_eq)

def box27135_3_gram15 : Tree 12 := .close 36 0x70627642704260424231325021402130521052b642a6429665a392536043a2313250213052b665a4a394639454a032509340a1409310521052b665a4a09453915091549093409140
private theorem box27135_3_gram15_checked : box27135_3_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram15_run (by decide +kernel)

private def box27135_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140))).map Grid.toRows)
private def box27135_3_gram16_run0 : Option (Grid 12) := box27135_3_gram16_run0Rows.map Grid.ofRows
private theorem box27135_3_gram16_run0_eq : (box27135_3_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140)) = box27135_3_gram16_run0 := by decide +kernel

private theorem box27135_3_gram16_run : box27135_3_gram14_right.bind (run row27135Orientation.signs 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140) = box27135_3_gram16_run0 :=
  box27135_3_gram16_run0_eq

def box27135_3_gram16 : Tree 12 := .close 16 0x20966094607476a2a23192503250a140521052b665a460a4a094509154909140
private theorem box27135_3_gram16_checked : box27135_3_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram16_run (by decide +kernel)

def box27135_3_gram14 : Tree 12 := .split 1 0xa694 0 9 (-99478368062359) box27135_3_gram15 box27135_3_gram16
private theorem box27135_3_gram14_checked : box27135_3_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_3_gram14_run box27135_3_gram14_left_eq box27135_3_gram14_right_eq box27135_3_gram15_checked box27135_3_gram16_checked

private theorem box27135_3_gram17_run : box27135_3_gram13_right.bind (run row27135Orientation.signs 0 0x0) = box27135_3_gram13_right :=
  run_from_zero row27135Orientation.signs 0 box27135_3_gram13_right

private def box27135_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram13_right 0 0 0 9 (-99478368062359) false).map Grid.toRows)
private def box27135_3_gram17_left : Option (Grid 12) := box27135_3_gram17_leftRows.map Grid.ofRows
private theorem box27135_3_gram17_left_eq : splitChild? row27135Orientation.signs box27135_3_gram13_right 0 0 0 9 (-99478368062359) false = box27135_3_gram17_left := by decide +kernel

private def box27135_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram13_right 0 0 0 9 (-99478368062359) true).map Grid.toRows)
private def box27135_3_gram17_right : Option (Grid 12) := box27135_3_gram17_rightRows.map Grid.ofRows
private theorem box27135_3_gram17_right_eq : splitChild? row27135Orientation.signs box27135_3_gram13_right 0 0 0 9 (-99478368062359) true = box27135_3_gram17_right := by decide +kernel

private def box27135_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram17_left.bind (run row27135Orientation.signs 9 0xa39454909340931052105391509193409140))).map Grid.toRows)
private def box27135_3_gram18_run0 : Option (Grid 12) := box27135_3_gram18_run0Rows.map Grid.ofRows
private theorem box27135_3_gram18_run0_eq : (box27135_3_gram17_left.bind (run row27135Orientation.signs 9 0xa39454909340931052105391509193409140)) = box27135_3_gram18_run0 := by decide +kernel

private theorem box27135_3_gram18_run : box27135_3_gram17_left.bind (run row27135Orientation.signs 9 0xa39454909340931052105391509193409140) = box27135_3_gram18_run0 :=
  box27135_3_gram18_run0_eq

private def box27135_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram18_run0 0 0 4 6 (-36422641835123) false).map Grid.toRows)
private def box27135_3_gram18_left : Option (Grid 12) := box27135_3_gram18_leftRows.map Grid.ofRows
private theorem box27135_3_gram18_left_eq : splitChild? row27135Orientation.signs box27135_3_gram18_run0 0 0 4 6 (-36422641835123) false = box27135_3_gram18_left := by decide +kernel

private def box27135_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram18_run0 0 0 4 6 (-36422641835123) true).map Grid.toRows)
private def box27135_3_gram18_right : Option (Grid 12) := box27135_3_gram18_rightRows.map Grid.ofRows
private theorem box27135_3_gram18_right_eq : splitChild? row27135Orientation.signs box27135_3_gram18_run0 0 0 4 6 (-36422641835123) true = box27135_3_gram18_right := by decide +kernel

private def box27135_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram18_left.bind (run row27135Orientation.signs 17 0x2051524150415490529021909250914052b642a6429665a3906292a6a69463946094))).map Grid.toRows)
private def box27135_3_gram19_run0 : Option (Grid 12) := box27135_3_gram19_run0Rows.map Grid.ofRows
private theorem box27135_3_gram19_run0_eq : (box27135_3_gram18_left.bind (run row27135Orientation.signs 17 0x2051524150415490529021909250914052b642a6429665a3906292a6a69463946094)) = box27135_3_gram19_run0 := by decide +kernel

private theorem box27135_3_gram19_run : box27135_3_gram18_left.bind (run row27135Orientation.signs 17 0x2051524150415490529021909250914052b642a6429665a3906292a6a69463946094) = box27135_3_gram19_run0 :=
  box27135_3_gram19_run0_eq

def box27135_3_gram19 : Tree 12 := .close 17 0x2051524150415490529021909250914052b642a6429665a3906292a6a69463946094
private theorem box27135_3_gram19_checked : box27135_3_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram19_run (by decide +kernel)

private def box27135_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram18_right.bind (run row27135Orientation.signs 22 0x6042423132a02190a094906242a392533250213052a7a2633250754052b665a3706263404296a69463946094))).map Grid.toRows)
private def box27135_3_gram20_run0 : Option (Grid 12) := box27135_3_gram20_run0Rows.map Grid.ofRows
private theorem box27135_3_gram20_run0_eq : (box27135_3_gram18_right.bind (run row27135Orientation.signs 22 0x6042423132a02190a094906242a392533250213052a7a2633250754052b665a3706263404296a69463946094)) = box27135_3_gram20_run0 := by decide +kernel

private theorem box27135_3_gram20_run : box27135_3_gram18_right.bind (run row27135Orientation.signs 22 0x6042423132a02190a094906242a392533250213052a7a2633250754052b665a3706263404296a69463946094) = box27135_3_gram20_run0 :=
  box27135_3_gram20_run0_eq

def box27135_3_gram20 : Tree 12 := .close 22 0x6042423132a02190a094906242a392533250213052a7a2633250754052b665a3706263404296a69463946094
private theorem box27135_3_gram20_checked : box27135_3_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram20_run (by decide +kernel)

def box27135_3_gram18 : Tree 12 := .split 9 0xa39454909340931052105391509193409140 4 6 (-36422641835123) box27135_3_gram19 box27135_3_gram20
private theorem box27135_3_gram18_checked : box27135_3_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box27135_3_gram18_run box27135_3_gram18_left_eq box27135_3_gram18_right_eq box27135_3_gram19_checked box27135_3_gram20_checked

private def box27135_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram17_right.bind (run row27135Orientation.signs 10 0x5210509195a3534154a0a394a094934091409310))).map Grid.toRows)
private def box27135_3_gram21_run0 : Option (Grid 12) := box27135_3_gram21_run0Rows.map Grid.ofRows
private theorem box27135_3_gram21_run0_eq : (box27135_3_gram17_right.bind (run row27135Orientation.signs 10 0x5210509195a3534154a0a394a094934091409310)) = box27135_3_gram21_run0 := by decide +kernel

private theorem box27135_3_gram21_run : box27135_3_gram17_right.bind (run row27135Orientation.signs 10 0x5210509195a3534154a0a394a094934091409310) = box27135_3_gram21_run0 :=
  box27135_3_gram21_run0_eq

private def box27135_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram21_run0 0 0 4 6 (-36422641835123) false).map Grid.toRows)
private def box27135_3_gram21_left : Option (Grid 12) := box27135_3_gram21_leftRows.map Grid.ofRows
private theorem box27135_3_gram21_left_eq : splitChild? row27135Orientation.signs box27135_3_gram21_run0 0 0 4 6 (-36422641835123) false = box27135_3_gram21_left := by decide +kernel

private def box27135_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram21_run0 0 0 4 6 (-36422641835123) true).map Grid.toRows)
private def box27135_3_gram21_right : Option (Grid 12) := box27135_3_gram21_rightRows.map Grid.ofRows
private theorem box27135_3_gram21_right_eq : splitChild? row27135Orientation.signs box27135_3_gram21_run0 0 0 4 6 (-36422641835123) true = box27135_3_gram21_right := by decide +kernel

private def box27135_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram21_left.bind (run row27135Orientation.signs 13 0xa076609470647642423142909250325060a952b6429665a4a694))).map Grid.toRows)
private def box27135_3_gram22_run0 : Option (Grid 12) := box27135_3_gram22_run0Rows.map Grid.ofRows
private theorem box27135_3_gram22_run0_eq : (box27135_3_gram21_left.bind (run row27135Orientation.signs 13 0xa076609470647642423142909250325060a952b6429665a4a694)) = box27135_3_gram22_run0 := by decide +kernel

private theorem box27135_3_gram22_run : box27135_3_gram21_left.bind (run row27135Orientation.signs 13 0xa076609470647642423142909250325060a952b6429665a4a694) = box27135_3_gram22_run0 :=
  box27135_3_gram22_run0_eq

def box27135_3_gram22 : Tree 12 := .close 13 0xa076609470647642423142909250325060a952b6429665a4a694
private theorem box27135_3_gram22_checked : box27135_3_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram22_run (by decide +kernel)

private def box27135_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram21_right.bind (run row27135Orientation.signs 16 0x9062604242312190925032504230213052b692533250654052b6429660946540))).map Grid.toRows)
private def box27135_3_gram23_run0 : Option (Grid 12) := box27135_3_gram23_run0Rows.map Grid.ofRows
private theorem box27135_3_gram23_run0_eq : (box27135_3_gram21_right.bind (run row27135Orientation.signs 16 0x9062604242312190925032504230213052b692533250654052b6429660946540)) = box27135_3_gram23_run0 := by decide +kernel

private theorem box27135_3_gram23_run : box27135_3_gram21_right.bind (run row27135Orientation.signs 16 0x9062604242312190925032504230213052b692533250654052b6429660946540) = box27135_3_gram23_run0 :=
  box27135_3_gram23_run0_eq

def box27135_3_gram23 : Tree 12 := .close 16 0x9062604242312190925032504230213052b692533250654052b6429660946540
private theorem box27135_3_gram23_checked : box27135_3_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram23_run (by decide +kernel)

def box27135_3_gram21 : Tree 12 := .split 10 0x5210509195a3534154a0a394a094934091409310 4 6 (-36422641835123) box27135_3_gram22 box27135_3_gram23
private theorem box27135_3_gram21_checked : box27135_3_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram21_run box27135_3_gram21_left_eq box27135_3_gram21_right_eq box27135_3_gram22_checked box27135_3_gram23_checked

def box27135_3_gram17 : Tree 12 := .split 0 0x0 0 9 (-99478368062359) box27135_3_gram18 box27135_3_gram21
private theorem box27135_3_gram17_checked : box27135_3_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram17_run box27135_3_gram17_left_eq box27135_3_gram17_right_eq box27135_3_gram18_checked box27135_3_gram21_checked

def box27135_3_gram13 : Tree 12 := .split 4 0x504154a050a4a094 4 6 (-56017018513604) box27135_3_gram14 box27135_3_gram17
private theorem box27135_3_gram13_checked : box27135_3_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram13_run box27135_3_gram13_left_eq box27135_3_gram13_right_eq box27135_3_gram14_checked box27135_3_gram17_checked

def box27135_3_gram3 : Tree 12 := .split 0 0x0 0 9 (-124422099191844) box27135_3_gram4 box27135_3_gram13
private theorem box27135_3_gram3_checked : box27135_3_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram3_run box27135_3_gram3_left_eq box27135_3_gram3_right_eq box27135_3_gram4_checked box27135_3_gram13_checked

def box27135_3_gram1 : Tree 12 := .split 0 0x0 4 6 (-95205771870565) box27135_3_gram2 box27135_3_gram3
private theorem box27135_3_gram1_checked : box27135_3_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_3_gram1_run box27135_3_gram1_left_eq box27135_3_gram1_right_eq box27135_3_gram2_checked box27135_3_gram3_checked

private def box27135_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a09495a090a5a0945041549090a5a09490a5a094a05390a5a0945041549090a5a09490a5a09490a5a09450919310))).map Grid.toRows)
private def box27135_3_gram24_run0 : Option (Grid 12) := box27135_3_gram24_run0Rows.map Grid.ofRows
private theorem box27135_3_gram24_run0_eq : (box27135_3_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a09495a090a5a0945041549090a5a09490a5a094a05390a5a0945041549090a5a09490a5a09490a5a09450919310)) = box27135_3_gram24_run0 := by decide +kernel

private def box27135_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram24_run0.bind (run row27135Orientation.signs 14 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0))).map Grid.toRows)
private def box27135_3_gram24_run32 : Option (Grid 12) := box27135_3_gram24_run32Rows.map Grid.ofRows
private theorem box27135_3_gram24_run32_eq : (box27135_3_gram24_run0.bind (run row27135Orientation.signs 14 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0)) = box27135_3_gram24_run32 := by decide +kernel

private theorem box27135_3_gram24_run : box27135_3_gram0_right.bind (run row27135Orientation.signs 46 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a09495a090a5a0945041549090a5a09490a5a094a05390a5a0945041549090a5a09490a5a09490a5a09450919310) = box27135_3_gram24_run32 :=
  run_from_eq row27135Orientation.signs 32 14 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a09495a090a5a0945041549090a5a09490a5a094a05390a5a0945041549090a5a09490a5a09490a5a09450919310 box27135_3_gram24_run0_eq (box27135_3_gram24_run32_eq)

private def box27135_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram24_run32 0 0 4 6 (-95205771870565) false).map Grid.toRows)
private def box27135_3_gram24_left : Option (Grid 12) := box27135_3_gram24_leftRows.map Grid.ofRows
private theorem box27135_3_gram24_left_eq : splitChild? row27135Orientation.signs box27135_3_gram24_run32 0 0 4 6 (-95205771870565) false = box27135_3_gram24_left := by decide +kernel

private def box27135_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram24_run32 0 0 4 6 (-95205771870565) true).map Grid.toRows)
private def box27135_3_gram24_right : Option (Grid 12) := box27135_3_gram24_rightRows.map Grid.ofRows
private theorem box27135_3_gram24_right_eq : splitChild? row27135Orientation.signs box27135_3_gram24_run32 0 0 4 6 (-95205771870565) true = box27135_3_gram24_right := by decide +kernel

private def box27135_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram24_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341))).map Grid.toRows)
private def box27135_3_gram25_run0 : Option (Grid 12) := box27135_3_gram25_run0Rows.map Grid.ofRows
private theorem box27135_3_gram25_run0_eq : (box27135_3_gram24_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341)) = box27135_3_gram25_run0 := by decide +kernel

private theorem box27135_3_gram25_run : box27135_3_gram24_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341) = box27135_3_gram25_run0 :=
  box27135_3_gram25_run0_eq

def box27135_3_gram25 : Tree 12 := .close 6 0x60a4a694a0946094a0535341
private theorem box27135_3_gram25_checked : box27135_3_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram25_run (by decide +kernel)

private def box27135_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram24_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a05490))).map Grid.toRows)
private def box27135_3_gram26_run0 : Option (Grid 12) := box27135_3_gram26_run0Rows.map Grid.ofRows
private theorem box27135_3_gram26_run0_eq : (box27135_3_gram24_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a05490)) = box27135_3_gram26_run0 := by decide +kernel

private def box27135_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram26_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a053))).map Grid.toRows)
private def box27135_3_gram26_run32 : Option (Grid 12) := box27135_3_gram26_run32Rows.map Grid.ofRows
private theorem box27135_3_gram26_run32_eq : (box27135_3_gram26_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a053)) = box27135_3_gram26_run32 := by decide +kernel

private def box27135_3_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram26_run32.bind (run row27135Orientation.signs 24 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490))).map Grid.toRows)
private def box27135_3_gram26_run64 : Option (Grid 12) := box27135_3_gram26_run64Rows.map Grid.ofRows
private theorem box27135_3_gram26_run64_eq : (box27135_3_gram26_run32.bind (run row27135Orientation.signs 24 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490)) = box27135_3_gram26_run64 := by decide +kernel

private theorem box27135_3_gram26_run : box27135_3_gram24_right.bind (run row27135Orientation.signs 88 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a05490) = box27135_3_gram26_run64 :=
  run_from_eq row27135Orientation.signs 32 56 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a05490 box27135_3_gram26_run0_eq (run_from_eq row27135Orientation.signs 32 24 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a053 box27135_3_gram26_run32_eq (box27135_3_gram26_run64_eq))

private def box27135_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram26_run64 0 0 4 6 (-56017018513604) false).map Grid.toRows)
private def box27135_3_gram26_left : Option (Grid 12) := box27135_3_gram26_leftRows.map Grid.ofRows
private theorem box27135_3_gram26_left_eq : splitChild? row27135Orientation.signs box27135_3_gram26_run64 0 0 4 6 (-56017018513604) false = box27135_3_gram26_left := by decide +kernel

private def box27135_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_3_gram26_run64 0 0 4 6 (-56017018513604) true).map Grid.toRows)
private def box27135_3_gram26_right : Option (Grid 12) := box27135_3_gram26_rightRows.map Grid.ofRows
private theorem box27135_3_gram26_right_eq : splitChild? row27135Orientation.signs box27135_3_gram26_run64 0 0 4 6 (-56017018513604) true = box27135_3_gram26_right := by decide +kernel

private def box27135_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram26_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694))).map Grid.toRows)
private def box27135_3_gram27_run0 : Option (Grid 12) := box27135_3_gram27_run0Rows.map Grid.ofRows
private theorem box27135_3_gram27_run0_eq : (box27135_3_gram26_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694)) = box27135_3_gram27_run0 := by decide +kernel

private theorem box27135_3_gram27_run : box27135_3_gram26_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694) = box27135_3_gram27_run0 :=
  box27135_3_gram27_run0_eq

def box27135_3_gram27 : Tree 12 := .close 9 0xa072a2313250a140521052b665a470a4a694
private theorem box27135_3_gram27_checked : box27135_3_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27135_3_gram27_run (by decide +kernel)

private def box27135_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram26_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a14090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_3_gram28_run0 : Option (Grid 12) := box27135_3_gram28_run0Rows.map Grid.ofRows
private theorem box27135_3_gram28_run0_eq : (box27135_3_gram26_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a14090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_3_gram28_run0 := by decide +kernel

private def box27135_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram28_run0.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a140))).map Grid.toRows)
private def box27135_3_gram28_run32 : Option (Grid 12) := box27135_3_gram28_run32Rows.map Grid.ofRows
private theorem box27135_3_gram28_run32_eq : (box27135_3_gram28_run0.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a140)) = box27135_3_gram28_run32 := by decide +kernel

private def box27135_3_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_3_gram28_run32.bind (run row27135Orientation.signs 2 0xa072a231))).map Grid.toRows)
private def box27135_3_gram28_run64 : Option (Grid 12) := box27135_3_gram28_run64Rows.map Grid.ofRows
private theorem box27135_3_gram28_run64_eq : (box27135_3_gram28_run32.bind (run row27135Orientation.signs 2 0xa072a231)) = box27135_3_gram28_run64 := by decide +kernel

private theorem box27135_3_gram28_run : box27135_3_gram26_right.bind (run row27135Orientation.signs 66 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a14090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_3_gram28_run64 :=
  run_from_eq row27135Orientation.signs 32 34 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a14090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_3_gram28_run0_eq (run_from_eq row27135Orientation.signs 32 2 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a140 box27135_3_gram28_run32_eq (box27135_3_gram28_run64_eq))

def box27135_3_gram28 : Tree 12 := .close 66 0xa072a231325052a7a2313250521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094504195a054909340a14090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340
private theorem box27135_3_gram28_checked : box27135_3_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27135_3_gram28_run (by decide +kernel)

def box27135_3_gram26 : Tree 12 := .split 88 0x90a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a394a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a05490 4 6 (-56017018513604) box27135_3_gram27 box27135_3_gram28
private theorem box27135_3_gram26_checked : box27135_3_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram26_run box27135_3_gram26_left_eq box27135_3_gram26_right_eq box27135_3_gram27_checked box27135_3_gram28_checked

def box27135_3_gram24 : Tree 12 := .split 46 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a09495a090a5a0945041549090a5a09490a5a094a05390a5a0945041549090a5a09490a5a09490a5a09450919310 4 6 (-95205771870565) box27135_3_gram25 box27135_3_gram26
private theorem box27135_3_gram24_checked : box27135_3_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_3_gram24_run box27135_3_gram24_left_eq box27135_3_gram24_right_eq box27135_3_gram25_checked box27135_3_gram26_checked

def box27135_3_gram0 : Tree 12 := .split 13 0x2130321021303210213032102130321064a9a043904121303210 0 9 (-74534636932873) box27135_3_gram1 box27135_3_gram24
private theorem box27135_3_gram0_checked : box27135_3_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_3_start = true :=
  Tree.checkToFrom_split_eq box27135_3_gram0_run box27135_3_gram0_left_eq box27135_3_gram0_right_eq box27135_3_gram1_checked box27135_3_gram24_checked

def box27135_3 : CoherenceTree 12 := .box box27135_3_gram0

theorem box27135_3_checked : box27135_3.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27135_3_gram0)
    box27135_3_start_eq box27135_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
