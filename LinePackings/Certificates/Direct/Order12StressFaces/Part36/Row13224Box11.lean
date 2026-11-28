module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13224_11_start : Option (Grid 12) := box13224_11_startRows.map Grid.ofRows
private theorem box13224_11_start_eq : (some (angleStart row13224Pattern row13224Cuts (209329421742506, 209698857649439))) = box13224_11_start := by decide +kernel

private def box13224_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_start.bind (run row13224Orientation.signs 16 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3))).map Grid.toRows)
private def box13224_11_gram0_run0 : Option (Grid 12) := box13224_11_gram0_run0Rows.map Grid.ofRows
private theorem box13224_11_gram0_run0_eq : (box13224_11_start.bind (run row13224Orientation.signs 16 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3)) = box13224_11_gram0_run0 := by decide +kernel

private theorem box13224_11_gram0_run : box13224_11_start.bind (run row13224Orientation.signs 16 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3) = box13224_11_gram0_run0 :=
  box13224_11_gram0_run0_eq

private def box13224_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram0_run0 0 0 3 9 (122648634434678) false).map Grid.toRows)
private def box13224_11_gram0_left : Option (Grid 12) := box13224_11_gram0_leftRows.map Grid.ofRows
private theorem box13224_11_gram0_left_eq : splitChild? row13224Orientation.signs box13224_11_gram0_run0 0 0 3 9 (122648634434678) false = box13224_11_gram0_left := by decide +kernel

private def box13224_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram0_run0 0 0 3 9 (122648634434678) true).map Grid.toRows)
private def box13224_11_gram0_right : Option (Grid 12) := box13224_11_gram0_rightRows.map Grid.ofRows
private theorem box13224_11_gram0_right_eq : splitChild? row13224Orientation.signs box13224_11_gram0_run0 0 0 3 9 (122648634434678) true = box13224_11_gram0_right := by decide +kernel

private def box13224_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram0_left.bind (run row13224Orientation.signs 7 0x84a9a894a86484a9a894a86484a9))).map Grid.toRows)
private def box13224_11_gram1_run0 : Option (Grid 12) := box13224_11_gram1_run0Rows.map Grid.ofRows
private theorem box13224_11_gram1_run0_eq : (box13224_11_gram0_left.bind (run row13224Orientation.signs 7 0x84a9a894a86484a9a894a86484a9)) = box13224_11_gram1_run0 := by decide +kernel

private theorem box13224_11_gram1_run : box13224_11_gram0_left.bind (run row13224Orientation.signs 7 0x84a9a894a86484a9a894a86484a9) = box13224_11_gram1_run0 :=
  box13224_11_gram1_run0_eq

private def box13224_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram1_run0 0 0 3 9 (79174532591624) false).map Grid.toRows)
private def box13224_11_gram1_left : Option (Grid 12) := box13224_11_gram1_leftRows.map Grid.ofRows
private theorem box13224_11_gram1_left_eq : splitChild? row13224Orientation.signs box13224_11_gram1_run0 0 0 3 9 (79174532591624) false = box13224_11_gram1_left := by decide +kernel

private def box13224_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram1_run0 0 0 3 9 (79174532591624) true).map Grid.toRows)
private def box13224_11_gram1_right : Option (Grid 12) := box13224_11_gram1_rightRows.map Grid.ofRows
private theorem box13224_11_gram1_right_eq : splitChild? row13224Orientation.signs box13224_11_gram1_run0 0 0 3 9 (79174532591624) true = box13224_11_gram1_right := by decide +kernel

private def box13224_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram1_left.bind (run row13224Orientation.signs 7 0x43a6438663a4a394639493848493))).map Grid.toRows)
private def box13224_11_gram2_run0 : Option (Grid 12) := box13224_11_gram2_run0Rows.map Grid.ofRows
private theorem box13224_11_gram2_run0_eq : (box13224_11_gram1_left.bind (run row13224Orientation.signs 7 0x43a6438663a4a394639493848493)) = box13224_11_gram2_run0 := by decide +kernel

private theorem box13224_11_gram2_run : box13224_11_gram1_left.bind (run row13224Orientation.signs 7 0x43a6438663a4a394639493848493) = box13224_11_gram2_run0 :=
  box13224_11_gram2_run0_eq

def box13224_11_gram2 : Tree 12 := .close 7 0x43a6438663a4a394639493848493
private theorem box13224_11_gram2_checked : box13224_11_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box13224_11_gram2_run (by decide +kernel)

private def box13224_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram1_right.bind (run row13224Orientation.signs 2 0x60323260))).map Grid.toRows)
private def box13224_11_gram3_run0 : Option (Grid 12) := box13224_11_gram3_run0Rows.map Grid.ofRows
private theorem box13224_11_gram3_run0_eq : (box13224_11_gram1_right.bind (run row13224Orientation.signs 2 0x60323260)) = box13224_11_gram3_run0 := by decide +kernel

private theorem box13224_11_gram3_run : box13224_11_gram1_right.bind (run row13224Orientation.signs 2 0x60323260) = box13224_11_gram3_run0 :=
  box13224_11_gram3_run0_eq

private def box13224_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram3_run0 0 0 3 4 (62559316506257) false).map Grid.toRows)
private def box13224_11_gram3_left : Option (Grid 12) := box13224_11_gram3_leftRows.map Grid.ofRows
private theorem box13224_11_gram3_left_eq : splitChild? row13224Orientation.signs box13224_11_gram3_run0 0 0 3 4 (62559316506257) false = box13224_11_gram3_left := by decide +kernel

private def box13224_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram3_run0 0 0 3 4 (62559316506257) true).map Grid.toRows)
private def box13224_11_gram3_right : Option (Grid 12) := box13224_11_gram3_rightRows.map Grid.ofRows
private theorem box13224_11_gram3_right_eq : splitChild? row13224Orientation.signs box13224_11_gram3_run0 0 0 3 4 (62559316506257) true = box13224_11_gram3_right := by decide +kernel

private def box13224_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram3_left.bind (run row13224Orientation.signs 18 0x31606130639464a360436032406132606130639843a693a463a4a394a364964360434031))).map Grid.toRows)
private def box13224_11_gram4_run0 : Option (Grid 12) := box13224_11_gram4_run0Rows.map Grid.ofRows
private theorem box13224_11_gram4_run0_eq : (box13224_11_gram3_left.bind (run row13224Orientation.signs 18 0x31606130639464a360436032406132606130639843a693a463a4a394a364964360434031)) = box13224_11_gram4_run0 := by decide +kernel

private theorem box13224_11_gram4_run : box13224_11_gram3_left.bind (run row13224Orientation.signs 18 0x31606130639464a360436032406132606130639843a693a463a4a394a364964360434031) = box13224_11_gram4_run0 :=
  box13224_11_gram4_run0_eq

def box13224_11_gram4 : Tree 12 := .close 18 0x31606130639464a360436032406132606130639843a693a463a4a394a364964360434031
private theorem box13224_11_gram4_checked : box13224_11_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box13224_11_gram4_run (by decide +kernel)

private def box13224_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3))).map Grid.toRows)
private def box13224_11_gram5_run0 : Option (Grid 12) := box13224_11_gram5_run0Rows.map Grid.ofRows
private theorem box13224_11_gram5_run0_eq : (box13224_11_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3)) = box13224_11_gram5_run0 := by decide +kernel

private theorem box13224_11_gram5_run : box13224_11_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3) = box13224_11_gram5_run0 :=
  box13224_11_gram5_run0_eq

def box13224_11_gram5 : Tree 12 := .close 2 0x639464a3
private theorem box13224_11_gram5_checked : box13224_11_gram5.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box13224_11_gram5_run (by decide +kernel)

def box13224_11_gram3 : Tree 12 := .split 2 0x60323260 3 4 (62559316506257) box13224_11_gram4 box13224_11_gram5
private theorem box13224_11_gram3_checked : box13224_11_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13224_11_gram3_run box13224_11_gram3_left_eq box13224_11_gram3_right_eq box13224_11_gram4_checked box13224_11_gram5_checked

def box13224_11_gram1 : Tree 12 := .split 7 0x84a9a894a86484a9a894a86484a9 3 9 (79174532591624) box13224_11_gram2 box13224_11_gram3
private theorem box13224_11_gram1_checked : box13224_11_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13224_11_gram1_run box13224_11_gram1_left_eq box13224_11_gram1_right_eq box13224_11_gram2_checked box13224_11_gram3_checked

private def box13224_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032))).map Grid.toRows)
private def box13224_11_gram6_run0 : Option (Grid 12) := box13224_11_gram6_run0Rows.map Grid.ofRows
private theorem box13224_11_gram6_run0_eq : (box13224_11_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032)) = box13224_11_gram6_run0 := by decide +kernel

private theorem box13224_11_gram6_run : box13224_11_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032) = box13224_11_gram6_run0 :=
  box13224_11_gram6_run0_eq

private def box13224_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram6_run0 0 0 3 9 (166173746042058) false).map Grid.toRows)
private def box13224_11_gram6_left : Option (Grid 12) := box13224_11_gram6_leftRows.map Grid.ofRows
private theorem box13224_11_gram6_left_eq : splitChild? row13224Orientation.signs box13224_11_gram6_run0 0 0 3 9 (166173746042058) false = box13224_11_gram6_left := by decide +kernel

private def box13224_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_11_gram6_run0 0 0 3 9 (166173746042058) true).map Grid.toRows)
private def box13224_11_gram6_right : Option (Grid 12) := box13224_11_gram6_rightRows.map Grid.ofRows
private theorem box13224_11_gram6_right_eq : splitChild? row13224Orientation.signs box13224_11_gram6_run0 0 0 3 9 (166173746042058) true = box13224_11_gram6_right := by decide +kernel

private def box13224_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram6_left.bind (run row13224Orientation.signs 12 0x216021303210216360326031326061306031613063982130))).map Grid.toRows)
private def box13224_11_gram7_run0 : Option (Grid 12) := box13224_11_gram7_run0Rows.map Grid.ofRows
private theorem box13224_11_gram7_run0_eq : (box13224_11_gram6_left.bind (run row13224Orientation.signs 12 0x216021303210216360326031326061306031613063982130)) = box13224_11_gram7_run0 := by decide +kernel

private theorem box13224_11_gram7_run : box13224_11_gram6_left.bind (run row13224Orientation.signs 12 0x216021303210216360326031326061306031613063982130) = box13224_11_gram7_run0 :=
  box13224_11_gram7_run0_eq

def box13224_11_gram7 : Tree 12 := .close 12 0x216021303210216360326031326061306031613063982130
private theorem box13224_11_gram7_checked : box13224_11_gram7.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box13224_11_gram7_run (by decide +kernel)

private def box13224_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_11_gram6_right.bind (run row13224Orientation.signs 1 0x9073))).map Grid.toRows)
private def box13224_11_gram8_run0 : Option (Grid 12) := box13224_11_gram8_run0Rows.map Grid.ofRows
private theorem box13224_11_gram8_run0_eq : (box13224_11_gram6_right.bind (run row13224Orientation.signs 1 0x9073)) = box13224_11_gram8_run0 := by decide +kernel

private theorem box13224_11_gram8_run : box13224_11_gram6_right.bind (run row13224Orientation.signs 1 0x9073) = box13224_11_gram8_run0 :=
  box13224_11_gram8_run0_eq

def box13224_11_gram8 : Tree 12 := .close 1 0x9073
private theorem box13224_11_gram8_checked : box13224_11_gram8.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box13224_11_gram8_run (by decide +kernel)

def box13224_11_gram6 : Tree 12 := .split 3 0x603232606032 3 9 (166173746042058) box13224_11_gram7 box13224_11_gram8
private theorem box13224_11_gram6_checked : box13224_11_gram6.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_11_gram6_run box13224_11_gram6_left_eq box13224_11_gram6_right_eq box13224_11_gram7_checked box13224_11_gram8_checked

def box13224_11_gram0 : Tree 12 := .split 16 0x96a496a8a89484a9a894a86484a9a894a86484a9a86484a943a661a4a86464a3 3 9 (122648634434678) box13224_11_gram1 box13224_11_gram6
private theorem box13224_11_gram0_checked : box13224_11_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_11_start = true :=
  Tree.checkToFrom_split_eq box13224_11_gram0_run box13224_11_gram0_left_eq box13224_11_gram0_right_eq box13224_11_gram1_checked box13224_11_gram6_checked

def box13224_11 : CoherenceTree 12 := .box box13224_11_gram0

theorem box13224_11_checked : box13224_11.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13224_11_gram0)
    box13224_11_start_eq box13224_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
