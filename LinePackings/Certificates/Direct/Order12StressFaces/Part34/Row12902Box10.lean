module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12902_10_start : Option (Grid 12) := box12902_10_startRows.map Grid.ofRows
private theorem box12902_10_start_eq : (some (angleStart row12902Pattern row12902Cuts (208590549928640, 208959985835573))) = box12902_10_start := by decide +kernel

private def box12902_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063))).map Grid.toRows)
private def box12902_10_gram0_run0 : Option (Grid 12) := box12902_10_gram0_run0Rows.map Grid.ofRows
private theorem box12902_10_gram0_run0_eq : (box12902_10_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063)) = box12902_10_gram0_run0 := by decide +kernel

private theorem box12902_10_gram0_run : box12902_10_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063) = box12902_10_gram0_run0 :=
  box12902_10_gram0_run0_eq

private def box12902_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram0_run0 0 0 3 9 (120321873988820) false).map Grid.toRows)
private def box12902_10_gram0_left : Option (Grid 12) := box12902_10_gram0_leftRows.map Grid.ofRows
private theorem box12902_10_gram0_left_eq : splitChild? row12902Orientation.signs box12902_10_gram0_run0 0 0 3 9 (120321873988820) false = box12902_10_gram0_left := by decide +kernel

private def box12902_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram0_run0 0 0 3 9 (120321873988820) true).map Grid.toRows)
private def box12902_10_gram0_right : Option (Grid 12) := box12902_10_gram0_rightRows.map Grid.ofRows
private theorem box12902_10_gram0_right_eq : splitChild? row12902Orientation.signs box12902_10_gram0_run0 0 0 3 9 (120321873988820) true = box12902_10_gram0_right := by decide +kernel

private def box12902_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram0_left.bind (run row12902Orientation.signs 2 0x84a9a864))).map Grid.toRows)
private def box12902_10_gram1_run0 : Option (Grid 12) := box12902_10_gram1_run0Rows.map Grid.ofRows
private theorem box12902_10_gram1_run0_eq : (box12902_10_gram0_left.bind (run row12902Orientation.signs 2 0x84a9a864)) = box12902_10_gram1_run0 := by decide +kernel

private theorem box12902_10_gram1_run : box12902_10_gram0_left.bind (run row12902Orientation.signs 2 0x84a9a864) = box12902_10_gram1_run0 :=
  box12902_10_gram1_run0_eq

private def box12902_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram1_run0 0 0 3 9 (76045289059081) false).map Grid.toRows)
private def box12902_10_gram1_left : Option (Grid 12) := box12902_10_gram1_leftRows.map Grid.ofRows
private theorem box12902_10_gram1_left_eq : splitChild? row12902Orientation.signs box12902_10_gram1_run0 0 0 3 9 (76045289059081) false = box12902_10_gram1_left := by decide +kernel

private def box12902_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram1_run0 0 0 3 9 (76045289059081) true).map Grid.toRows)
private def box12902_10_gram1_right : Option (Grid 12) := box12902_10_gram1_rightRows.map Grid.ofRows
private theorem box12902_10_gram1_right_eq : splitChild? row12902Orientation.signs box12902_10_gram1_run0 0 0 3 9 (76045289059081) true = box12902_10_gram1_right := by decide +kernel

private def box12902_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box12902_10_gram2_run0 : Option (Grid 12) := box12902_10_gram2_run0Rows.map Grid.ofRows
private theorem box12902_10_gram2_run0_eq : (box12902_10_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493)) = box12902_10_gram2_run0 := by decide +kernel

private theorem box12902_10_gram2_run : box12902_10_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493) = box12902_10_gram2_run0 :=
  box12902_10_gram2_run0_eq

def box12902_10_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box12902_10_gram2_checked : box12902_10_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_10_gram2_run (by decide +kernel)

private def box12902_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram1_right.bind (run row12902Orientation.signs 12 0x42a121306032326043a684a96398a8946084603290313260))).map Grid.toRows)
private def box12902_10_gram3_run0 : Option (Grid 12) := box12902_10_gram3_run0Rows.map Grid.ofRows
private theorem box12902_10_gram3_run0_eq : (box12902_10_gram1_right.bind (run row12902Orientation.signs 12 0x42a121306032326043a684a96398a8946084603290313260)) = box12902_10_gram3_run0 := by decide +kernel

private theorem box12902_10_gram3_run : box12902_10_gram1_right.bind (run row12902Orientation.signs 12 0x42a121306032326043a684a96398a8946084603290313260) = box12902_10_gram3_run0 :=
  box12902_10_gram3_run0_eq

private def box12902_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram3_run0 0 0 3 4 (64619461793254) false).map Grid.toRows)
private def box12902_10_gram3_left : Option (Grid 12) := box12902_10_gram3_leftRows.map Grid.ofRows
private theorem box12902_10_gram3_left_eq : splitChild? row12902Orientation.signs box12902_10_gram3_run0 0 0 3 4 (64619461793254) false = box12902_10_gram3_left := by decide +kernel

private def box12902_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram3_run0 0 0 3 4 (64619461793254) true).map Grid.toRows)
private def box12902_10_gram3_right : Option (Grid 12) := box12902_10_gram3_rightRows.map Grid.ofRows
private theorem box12902_10_gram3_right_eq : splitChild? row12902Orientation.signs box12902_10_gram3_run0 0 0 3 4 (64619461793254) true = box12902_10_gram3_right := by decide +kernel

private def box12902_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031))).map Grid.toRows)
private def box12902_10_gram4_run0 : Option (Grid 12) := box12902_10_gram4_run0Rows.map Grid.ofRows
private theorem box12902_10_gram4_run0_eq : (box12902_10_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031)) = box12902_10_gram4_run0 := by decide +kernel

private theorem box12902_10_gram4_run : box12902_10_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031) = box12902_10_gram4_run0 :=
  box12902_10_gram4_run0_eq

def box12902_10_gram4 : Tree 12 := .close 14 0x31606130639464a3604360324061326061306398a394964360434031
private theorem box12902_10_gram4_checked : box12902_10_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12902_10_gram4_run (by decide +kernel)

private def box12902_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram3_right.bind (run row12902Orientation.signs 11 0x609490849064806464a3964390436043603232414031))).map Grid.toRows)
private def box12902_10_gram5_run0 : Option (Grid 12) := box12902_10_gram5_run0Rows.map Grid.ofRows
private theorem box12902_10_gram5_run0_eq : (box12902_10_gram3_right.bind (run row12902Orientation.signs 11 0x609490849064806464a3964390436043603232414031)) = box12902_10_gram5_run0 := by decide +kernel

private theorem box12902_10_gram5_run : box12902_10_gram3_right.bind (run row12902Orientation.signs 11 0x609490849064806464a3964390436043603232414031) = box12902_10_gram5_run0 :=
  box12902_10_gram5_run0_eq

def box12902_10_gram5 : Tree 12 := .close 11 0x609490849064806464a3964390436043603232414031
private theorem box12902_10_gram5_checked : box12902_10_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12902_10_gram5_run (by decide +kernel)

def box12902_10_gram3 : Tree 12 := .split 12 0x42a121306032326043a684a96398a8946084603290313260 3 4 (64619461793254) box12902_10_gram4 box12902_10_gram5
private theorem box12902_10_gram3_checked : box12902_10_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12902_10_gram3_run box12902_10_gram3_left_eq box12902_10_gram3_right_eq box12902_10_gram4_checked box12902_10_gram5_checked

def box12902_10_gram1 : Tree 12 := .split 2 0x84a9a864 3 9 (76045289059081) box12902_10_gram2 box12902_10_gram3
private theorem box12902_10_gram1_checked : box12902_10_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_10_gram1_run box12902_10_gram1_left_eq box12902_10_gram1_right_eq box12902_10_gram2_checked box12902_10_gram3_checked

private def box12902_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram0_right.bind (run row12902Orientation.signs 2 0x60846032))).map Grid.toRows)
private def box12902_10_gram6_run0 : Option (Grid 12) := box12902_10_gram6_run0Rows.map Grid.ofRows
private theorem box12902_10_gram6_run0_eq : (box12902_10_gram0_right.bind (run row12902Orientation.signs 2 0x60846032)) = box12902_10_gram6_run0 := by decide +kernel

private theorem box12902_10_gram6_run : box12902_10_gram0_right.bind (run row12902Orientation.signs 2 0x60846032) = box12902_10_gram6_run0 :=
  box12902_10_gram6_run0_eq

private def box12902_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram6_run0 0 0 3 9 (164640929912196) false).map Grid.toRows)
private def box12902_10_gram6_left : Option (Grid 12) := box12902_10_gram6_leftRows.map Grid.ofRows
private theorem box12902_10_gram6_left_eq : splitChild? row12902Orientation.signs box12902_10_gram6_run0 0 0 3 9 (164640929912196) false = box12902_10_gram6_left := by decide +kernel

private def box12902_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_10_gram6_run0 0 0 3 9 (164640929912196) true).map Grid.toRows)
private def box12902_10_gram6_right : Option (Grid 12) := box12902_10_gram6_rightRows.map Grid.ofRows
private theorem box12902_10_gram6_right_eq : splitChild? row12902Orientation.signs box12902_10_gram6_run0 0 0 3 9 (164640929912196) true = box12902_10_gram6_right := by decide +kernel

private def box12902_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram6_left.bind (run row12902Orientation.signs 9 0x312021633260613060316130639860323260))).map Grid.toRows)
private def box12902_10_gram7_run0 : Option (Grid 12) := box12902_10_gram7_run0Rows.map Grid.ofRows
private theorem box12902_10_gram7_run0_eq : (box12902_10_gram6_left.bind (run row12902Orientation.signs 9 0x312021633260613060316130639860323260)) = box12902_10_gram7_run0 := by decide +kernel

private theorem box12902_10_gram7_run : box12902_10_gram6_left.bind (run row12902Orientation.signs 9 0x312021633260613060316130639860323260) = box12902_10_gram7_run0 :=
  box12902_10_gram7_run0_eq

def box12902_10_gram7 : Tree 12 := .close 9 0x312021633260613060316130639860323260
private theorem box12902_10_gram7_checked : box12902_10_gram7.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12902_10_gram7_run (by decide +kernel)

private def box12902_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_10_gram6_right.bind (run row12902Orientation.signs 30 0x60323261603121306120321021a661a3a2636043603240313260a23021306398609893a143a1a0319031326063984398a397a19496a3917360323260))).map Grid.toRows)
private def box12902_10_gram8_run0 : Option (Grid 12) := box12902_10_gram8_run0Rows.map Grid.ofRows
private theorem box12902_10_gram8_run0_eq : (box12902_10_gram6_right.bind (run row12902Orientation.signs 30 0x60323261603121306120321021a661a3a2636043603240313260a23021306398609893a143a1a0319031326063984398a397a19496a3917360323260)) = box12902_10_gram8_run0 := by decide +kernel

private theorem box12902_10_gram8_run : box12902_10_gram6_right.bind (run row12902Orientation.signs 30 0x60323261603121306120321021a661a3a2636043603240313260a23021306398609893a143a1a0319031326063984398a397a19496a3917360323260) = box12902_10_gram8_run0 :=
  box12902_10_gram8_run0_eq

def box12902_10_gram8 : Tree 12 := .close 30 0x60323261603121306120321021a661a3a2636043603240313260a23021306398609893a143a1a0319031326063984398a397a19496a3917360323260
private theorem box12902_10_gram8_checked : box12902_10_gram8.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12902_10_gram8_run (by decide +kernel)

def box12902_10_gram6 : Tree 12 := .split 2 0x60846032 3 9 (164640929912196) box12902_10_gram7 box12902_10_gram8
private theorem box12902_10_gram6_checked : box12902_10_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_10_gram6_run box12902_10_gram6_left_eq box12902_10_gram6_right_eq box12902_10_gram7_checked box12902_10_gram8_checked

def box12902_10_gram0 : Tree 12 := .split 22 0x96a496a8a89484a9a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063 3 9 (120321873988820) box12902_10_gram1 box12902_10_gram6
private theorem box12902_10_gram0_checked : box12902_10_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_10_start = true :=
  Tree.checkToFrom_split_eq box12902_10_gram0_run box12902_10_gram0_left_eq box12902_10_gram0_right_eq box12902_10_gram1_checked box12902_10_gram6_checked

def box12902_10 : CoherenceTree 12 := .box box12902_10_gram0

theorem box12902_10_checked : box12902_10.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12902_10_gram0)
    box12902_10_start_eq box12902_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
