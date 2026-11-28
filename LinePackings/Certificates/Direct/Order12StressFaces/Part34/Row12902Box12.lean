module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12902_12_start : Option (Grid 12) := box12902_12_startRows.map Grid.ofRows
private theorem box12902_12_start_eq : (some (angleStart row12902Pattern row12902Cuts (209329421742506, 209698857649439))) = box12902_12_start := by decide +kernel

private def box12902_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_start.bind (run row12902Orientation.signs 17 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3a263))).map Grid.toRows)
private def box12902_12_gram0_run0 : Option (Grid 12) := box12902_12_gram0_run0Rows.map Grid.ofRows
private theorem box12902_12_gram0_run0_eq : (box12902_12_start.bind (run row12902Orientation.signs 17 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3a263)) = box12902_12_gram0_run0 := by decide +kernel

private theorem box12902_12_gram0_run : box12902_12_start.bind (run row12902Orientation.signs 17 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3a263) = box12902_12_gram0_run0 :=
  box12902_12_gram0_run0_eq

private def box12902_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram0_run0 0 0 3 9 (122648634434678) false).map Grid.toRows)
private def box12902_12_gram0_left : Option (Grid 12) := box12902_12_gram0_leftRows.map Grid.ofRows
private theorem box12902_12_gram0_left_eq : splitChild? row12902Orientation.signs box12902_12_gram0_run0 0 0 3 9 (122648634434678) false = box12902_12_gram0_left := by decide +kernel

private def box12902_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram0_run0 0 0 3 9 (122648634434678) true).map Grid.toRows)
private def box12902_12_gram0_right : Option (Grid 12) := box12902_12_gram0_rightRows.map Grid.ofRows
private theorem box12902_12_gram0_right_eq : splitChild? row12902Orientation.signs box12902_12_gram0_run0 0 0 3 9 (122648634434678) true = box12902_12_gram0_right := by decide +kernel

private def box12902_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram0_left.bind (run row12902Orientation.signs 7 0x84a9a894a86484a9a894a86484a9))).map Grid.toRows)
private def box12902_12_gram1_run0 : Option (Grid 12) := box12902_12_gram1_run0Rows.map Grid.ofRows
private theorem box12902_12_gram1_run0_eq : (box12902_12_gram0_left.bind (run row12902Orientation.signs 7 0x84a9a894a86484a9a894a86484a9)) = box12902_12_gram1_run0 := by decide +kernel

private theorem box12902_12_gram1_run : box12902_12_gram0_left.bind (run row12902Orientation.signs 7 0x84a9a894a86484a9a894a86484a9) = box12902_12_gram1_run0 :=
  box12902_12_gram1_run0_eq

private def box12902_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram1_run0 0 0 3 9 (79174532591624) false).map Grid.toRows)
private def box12902_12_gram1_left : Option (Grid 12) := box12902_12_gram1_leftRows.map Grid.ofRows
private theorem box12902_12_gram1_left_eq : splitChild? row12902Orientation.signs box12902_12_gram1_run0 0 0 3 9 (79174532591624) false = box12902_12_gram1_left := by decide +kernel

private def box12902_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram1_run0 0 0 3 9 (79174532591624) true).map Grid.toRows)
private def box12902_12_gram1_right : Option (Grid 12) := box12902_12_gram1_rightRows.map Grid.ofRows
private theorem box12902_12_gram1_right_eq : splitChild? row12902Orientation.signs box12902_12_gram1_run0 0 0 3 9 (79174532591624) true = box12902_12_gram1_right := by decide +kernel

private def box12902_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram1_left.bind (run row12902Orientation.signs 7 0x43a6438663a4a394639493848493))).map Grid.toRows)
private def box12902_12_gram2_run0 : Option (Grid 12) := box12902_12_gram2_run0Rows.map Grid.ofRows
private theorem box12902_12_gram2_run0_eq : (box12902_12_gram1_left.bind (run row12902Orientation.signs 7 0x43a6438663a4a394639493848493)) = box12902_12_gram2_run0 := by decide +kernel

private theorem box12902_12_gram2_run : box12902_12_gram1_left.bind (run row12902Orientation.signs 7 0x43a6438663a4a394639493848493) = box12902_12_gram2_run0 :=
  box12902_12_gram2_run0_eq

def box12902_12_gram2 : Tree 12 := .close 7 0x43a6438663a4a394639493848493
private theorem box12902_12_gram2_checked : box12902_12_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_12_gram2_run (by decide +kernel)

private def box12902_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603161a3603243a6a364639890313260))).map Grid.toRows)
private def box12902_12_gram3_run0 : Option (Grid 12) := box12902_12_gram3_run0Rows.map Grid.ofRows
private theorem box12902_12_gram3_run0_eq : (box12902_12_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603161a3603243a6a364639890313260)) = box12902_12_gram3_run0 := by decide +kernel

private theorem box12902_12_gram3_run : box12902_12_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603161a3603243a6a364639890313260) = box12902_12_gram3_run0 :=
  box12902_12_gram3_run0_eq

private def box12902_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram3_run0 0 0 3 4 (62559316506257) false).map Grid.toRows)
private def box12902_12_gram3_left : Option (Grid 12) := box12902_12_gram3_leftRows.map Grid.ofRows
private theorem box12902_12_gram3_left_eq : splitChild? row12902Orientation.signs box12902_12_gram3_run0 0 0 3 4 (62559316506257) false = box12902_12_gram3_left := by decide +kernel

private def box12902_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram3_run0 0 0 3 4 (62559316506257) true).map Grid.toRows)
private def box12902_12_gram3_right : Option (Grid 12) := box12902_12_gram3_rightRows.map Grid.ofRows
private theorem box12902_12_gram3_right_eq : splitChild? row12902Orientation.signs box12902_12_gram3_run0 0 0 3 4 (62559316506257) true = box12902_12_gram3_right := by decide +kernel

private def box12902_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram3_left.bind (run row12902Orientation.signs 13 0x31606130639464a3604360324061326043a663a4a39460434031))).map Grid.toRows)
private def box12902_12_gram4_run0 : Option (Grid 12) := box12902_12_gram4_run0Rows.map Grid.ofRows
private theorem box12902_12_gram4_run0_eq : (box12902_12_gram3_left.bind (run row12902Orientation.signs 13 0x31606130639464a3604360324061326043a663a4a39460434031)) = box12902_12_gram4_run0 := by decide +kernel

private theorem box12902_12_gram4_run : box12902_12_gram3_left.bind (run row12902Orientation.signs 13 0x31606130639464a3604360324061326043a663a4a39460434031) = box12902_12_gram4_run0 :=
  box12902_12_gram4_run0_eq

def box12902_12_gram4 : Tree 12 := .close 13 0x31606130639464a3604360324061326043a663a4a39460434031
private theorem box12902_12_gram4_checked : box12902_12_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12902_12_gram4_run (by decide +kernel)

private def box12902_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram3_right.bind (run row12902Orientation.signs 9 0x30949364906464a390436043603232414031))).map Grid.toRows)
private def box12902_12_gram5_run0 : Option (Grid 12) := box12902_12_gram5_run0Rows.map Grid.ofRows
private theorem box12902_12_gram5_run0_eq : (box12902_12_gram3_right.bind (run row12902Orientation.signs 9 0x30949364906464a390436043603232414031)) = box12902_12_gram5_run0 := by decide +kernel

private theorem box12902_12_gram5_run : box12902_12_gram3_right.bind (run row12902Orientation.signs 9 0x30949364906464a390436043603232414031) = box12902_12_gram5_run0 :=
  box12902_12_gram5_run0_eq

def box12902_12_gram5 : Tree 12 := .close 9 0x30949364906464a390436043603232414031
private theorem box12902_12_gram5_checked : box12902_12_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12902_12_gram5_run (by decide +kernel)

def box12902_12_gram3 : Tree 12 := .split 11 0x42a121303260603161a3603243a6a364639890313260 3 4 (62559316506257) box12902_12_gram4 box12902_12_gram5
private theorem box12902_12_gram3_checked : box12902_12_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12902_12_gram3_run box12902_12_gram3_left_eq box12902_12_gram3_right_eq box12902_12_gram4_checked box12902_12_gram5_checked

def box12902_12_gram1 : Tree 12 := .split 7 0x84a9a894a86484a9a894a86484a9 3 9 (79174532591624) box12902_12_gram2 box12902_12_gram3
private theorem box12902_12_gram1_checked : box12902_12_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_12_gram1_run box12902_12_gram1_left_eq box12902_12_gram1_right_eq box12902_12_gram2_checked box12902_12_gram3_checked

private def box12902_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram0_right.bind (run row12902Orientation.signs 3 0x603232606032))).map Grid.toRows)
private def box12902_12_gram6_run0 : Option (Grid 12) := box12902_12_gram6_run0Rows.map Grid.ofRows
private theorem box12902_12_gram6_run0_eq : (box12902_12_gram0_right.bind (run row12902Orientation.signs 3 0x603232606032)) = box12902_12_gram6_run0 := by decide +kernel

private theorem box12902_12_gram6_run : box12902_12_gram0_right.bind (run row12902Orientation.signs 3 0x603232606032) = box12902_12_gram6_run0 :=
  box12902_12_gram6_run0_eq

private def box12902_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram6_run0 0 0 3 9 (166173746042058) false).map Grid.toRows)
private def box12902_12_gram6_left : Option (Grid 12) := box12902_12_gram6_leftRows.map Grid.ofRows
private theorem box12902_12_gram6_left_eq : splitChild? row12902Orientation.signs box12902_12_gram6_run0 0 0 3 9 (166173746042058) false = box12902_12_gram6_left := by decide +kernel

private def box12902_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_12_gram6_run0 0 0 3 9 (166173746042058) true).map Grid.toRows)
private def box12902_12_gram6_right : Option (Grid 12) := box12902_12_gram6_rightRows.map Grid.ofRows
private theorem box12902_12_gram6_right_eq : splitChild? row12902Orientation.signs box12902_12_gram6_run0 0 0 3 9 (166173746042058) true = box12902_12_gram6_right := by decide +kernel

private def box12902_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram6_left.bind (run row12902Orientation.signs 12 0x216021303210216360326031326061306031613063982130))).map Grid.toRows)
private def box12902_12_gram7_run0 : Option (Grid 12) := box12902_12_gram7_run0Rows.map Grid.ofRows
private theorem box12902_12_gram7_run0_eq : (box12902_12_gram6_left.bind (run row12902Orientation.signs 12 0x216021303210216360326031326061306031613063982130)) = box12902_12_gram7_run0 := by decide +kernel

private theorem box12902_12_gram7_run : box12902_12_gram6_left.bind (run row12902Orientation.signs 12 0x216021303210216360326031326061306031613063982130) = box12902_12_gram7_run0 :=
  box12902_12_gram7_run0_eq

def box12902_12_gram7 : Tree 12 := .close 12 0x216021303210216360326031326061306031613063982130
private theorem box12902_12_gram7_checked : box12902_12_gram7.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12902_12_gram7_run (by decide +kernel)

private def box12902_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_12_gram6_right.bind (run row12902Orientation.signs 1 0x9073))).map Grid.toRows)
private def box12902_12_gram8_run0 : Option (Grid 12) := box12902_12_gram8_run0Rows.map Grid.ofRows
private theorem box12902_12_gram8_run0_eq : (box12902_12_gram6_right.bind (run row12902Orientation.signs 1 0x9073)) = box12902_12_gram8_run0 := by decide +kernel

private theorem box12902_12_gram8_run : box12902_12_gram6_right.bind (run row12902Orientation.signs 1 0x9073) = box12902_12_gram8_run0 :=
  box12902_12_gram8_run0_eq

def box12902_12_gram8 : Tree 12 := .close 1 0x9073
private theorem box12902_12_gram8_checked : box12902_12_gram8.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box12902_12_gram8_run (by decide +kernel)

def box12902_12_gram6 : Tree 12 := .split 3 0x603232606032 3 9 (166173746042058) box12902_12_gram7 box12902_12_gram8
private theorem box12902_12_gram6_checked : box12902_12_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_12_gram6_run box12902_12_gram6_left_eq box12902_12_gram6_right_eq box12902_12_gram7_checked box12902_12_gram8_checked

def box12902_12_gram0 : Tree 12 := .split 17 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3a263 3 9 (122648634434678) box12902_12_gram1 box12902_12_gram6
private theorem box12902_12_gram0_checked : box12902_12_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_12_start = true :=
  Tree.checkToFrom_split_eq box12902_12_gram0_run box12902_12_gram0_left_eq box12902_12_gram0_right_eq box12902_12_gram1_checked box12902_12_gram6_checked

def box12902_12 : CoherenceTree 12 := .box box12902_12_gram0

theorem box12902_12_checked : box12902_12.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12902_12_gram0)
    box12902_12_start_eq box12902_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
