module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13224_9_start : Option (Grid 12) := box13224_9_startRows.map Grid.ofRows
private theorem box13224_9_start_eq : (some (angleStart row13224Pattern row13224Cuts (208590549928640, 208959985835573))) = box13224_9_start := by decide +kernel

private def box13224_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_start.bind (run row13224Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a89484a9a864403184a943a661a4a86464a3))).map Grid.toRows)
private def box13224_9_gram0_run0 : Option (Grid 12) := box13224_9_gram0_run0Rows.map Grid.ofRows
private theorem box13224_9_gram0_run0_eq : (box13224_9_start.bind (run row13224Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a89484a9a864403184a943a661a4a86464a3)) = box13224_9_gram0_run0 := by decide +kernel

private theorem box13224_9_gram0_run : box13224_9_start.bind (run row13224Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a89484a9a864403184a943a661a4a86464a3) = box13224_9_gram0_run0 :=
  box13224_9_gram0_run0_eq

private def box13224_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram0_run0 0 0 3 9 (120321873988820) false).map Grid.toRows)
private def box13224_9_gram0_left : Option (Grid 12) := box13224_9_gram0_leftRows.map Grid.ofRows
private theorem box13224_9_gram0_left_eq : splitChild? row13224Orientation.signs box13224_9_gram0_run0 0 0 3 9 (120321873988820) false = box13224_9_gram0_left := by decide +kernel

private def box13224_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram0_run0 0 0 3 9 (120321873988820) true).map Grid.toRows)
private def box13224_9_gram0_right : Option (Grid 12) := box13224_9_gram0_rightRows.map Grid.ofRows
private theorem box13224_9_gram0_right_eq : splitChild? row13224Orientation.signs box13224_9_gram0_run0 0 0 3 9 (120321873988820) true = box13224_9_gram0_right := by decide +kernel

private theorem box13224_9_gram1_run : box13224_9_gram0_left.bind (run row13224Orientation.signs 0 0x0) = box13224_9_gram0_left :=
  run_from_zero row13224Orientation.signs 0 box13224_9_gram0_left

private def box13224_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram0_left 0 0 3 9 (76045289059081) false).map Grid.toRows)
private def box13224_9_gram1_left : Option (Grid 12) := box13224_9_gram1_leftRows.map Grid.ofRows
private theorem box13224_9_gram1_left_eq : splitChild? row13224Orientation.signs box13224_9_gram0_left 0 0 3 9 (76045289059081) false = box13224_9_gram1_left := by decide +kernel

private def box13224_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram0_left 0 0 3 9 (76045289059081) true).map Grid.toRows)
private def box13224_9_gram1_right : Option (Grid 12) := box13224_9_gram1_rightRows.map Grid.ofRows
private theorem box13224_9_gram1_right_eq : splitChild? row13224Orientation.signs box13224_9_gram0_left 0 0 3 9 (76045289059081) true = box13224_9_gram1_right := by decide +kernel

private def box13224_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box13224_9_gram2_run0 : Option (Grid 12) := box13224_9_gram2_run0Rows.map Grid.ofRows
private theorem box13224_9_gram2_run0_eq : (box13224_9_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493)) = box13224_9_gram2_run0 := by decide +kernel

private theorem box13224_9_gram2_run : box13224_9_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493) = box13224_9_gram2_run0 :=
  box13224_9_gram2_run0_eq

def box13224_9_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box13224_9_gram2_checked : box13224_9_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box13224_9_gram2_run (by decide +kernel)

private def box13224_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram1_right.bind (run row13224Orientation.signs 5 0x60323260603260846398))).map Grid.toRows)
private def box13224_9_gram3_run0 : Option (Grid 12) := box13224_9_gram3_run0Rows.map Grid.ofRows
private theorem box13224_9_gram3_run0_eq : (box13224_9_gram1_right.bind (run row13224Orientation.signs 5 0x60323260603260846398)) = box13224_9_gram3_run0 := by decide +kernel

private theorem box13224_9_gram3_run : box13224_9_gram1_right.bind (run row13224Orientation.signs 5 0x60323260603260846398) = box13224_9_gram3_run0 :=
  box13224_9_gram3_run0_eq

private def box13224_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram3_run0 0 0 3 4 (64619461793254) false).map Grid.toRows)
private def box13224_9_gram3_left : Option (Grid 12) := box13224_9_gram3_leftRows.map Grid.ofRows
private theorem box13224_9_gram3_left_eq : splitChild? row13224Orientation.signs box13224_9_gram3_run0 0 0 3 4 (64619461793254) false = box13224_9_gram3_left := by decide +kernel

private def box13224_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram3_run0 0 0 3 4 (64619461793254) true).map Grid.toRows)
private def box13224_9_gram3_right : Option (Grid 12) := box13224_9_gram3_rightRows.map Grid.ofRows
private theorem box13224_9_gram3_right_eq : splitChild? row13224Orientation.signs box13224_9_gram3_run0 0 0 3 4 (64619461793254) true = box13224_9_gram3_right := by decide +kernel

private def box13224_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram3_left.bind (run row13224Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031))).map Grid.toRows)
private def box13224_9_gram4_run0 : Option (Grid 12) := box13224_9_gram4_run0Rows.map Grid.ofRows
private theorem box13224_9_gram4_run0_eq : (box13224_9_gram3_left.bind (run row13224Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031)) = box13224_9_gram4_run0 := by decide +kernel

private theorem box13224_9_gram4_run : box13224_9_gram3_left.bind (run row13224Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031) = box13224_9_gram4_run0 :=
  box13224_9_gram4_run0_eq

def box13224_9_gram4 : Tree 12 := .close 14 0x31606130639464a3604360324061326061306398a394964360434031
private theorem box13224_9_gram4_checked : box13224_9_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13224_9_gram4_run (by decide +kernel)

private def box13224_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3))).map Grid.toRows)
private def box13224_9_gram5_run0 : Option (Grid 12) := box13224_9_gram5_run0Rows.map Grid.ofRows
private theorem box13224_9_gram5_run0_eq : (box13224_9_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3)) = box13224_9_gram5_run0 := by decide +kernel

private theorem box13224_9_gram5_run : box13224_9_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3) = box13224_9_gram5_run0 :=
  box13224_9_gram5_run0_eq

def box13224_9_gram5 : Tree 12 := .close 2 0x639464a3
private theorem box13224_9_gram5_checked : box13224_9_gram5.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13224_9_gram5_run (by decide +kernel)

def box13224_9_gram3 : Tree 12 := .split 5 0x60323260603260846398 3 4 (64619461793254) box13224_9_gram4 box13224_9_gram5
private theorem box13224_9_gram3_checked : box13224_9_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13224_9_gram3_run box13224_9_gram3_left_eq box13224_9_gram3_right_eq box13224_9_gram4_checked box13224_9_gram5_checked

def box13224_9_gram1 : Tree 12 := .split 0 0x0 3 9 (76045289059081) box13224_9_gram2 box13224_9_gram3
private theorem box13224_9_gram1_checked : box13224_9_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13224_9_gram1_run box13224_9_gram1_left_eq box13224_9_gram1_right_eq box13224_9_gram2_checked box13224_9_gram3_checked

private def box13224_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram0_right.bind (run row13224Orientation.signs 2 0x60846032))).map Grid.toRows)
private def box13224_9_gram6_run0 : Option (Grid 12) := box13224_9_gram6_run0Rows.map Grid.ofRows
private theorem box13224_9_gram6_run0_eq : (box13224_9_gram0_right.bind (run row13224Orientation.signs 2 0x60846032)) = box13224_9_gram6_run0 := by decide +kernel

private theorem box13224_9_gram6_run : box13224_9_gram0_right.bind (run row13224Orientation.signs 2 0x60846032) = box13224_9_gram6_run0 :=
  box13224_9_gram6_run0_eq

private def box13224_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram6_run0 0 0 3 9 (164640929912196) false).map Grid.toRows)
private def box13224_9_gram6_left : Option (Grid 12) := box13224_9_gram6_leftRows.map Grid.ofRows
private theorem box13224_9_gram6_left_eq : splitChild? row13224Orientation.signs box13224_9_gram6_run0 0 0 3 9 (164640929912196) false = box13224_9_gram6_left := by decide +kernel

private def box13224_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_9_gram6_run0 0 0 3 9 (164640929912196) true).map Grid.toRows)
private def box13224_9_gram6_right : Option (Grid 12) := box13224_9_gram6_rightRows.map Grid.ofRows
private theorem box13224_9_gram6_right_eq : splitChild? row13224Orientation.signs box13224_9_gram6_run0 0 0 3 9 (164640929912196) true = box13224_9_gram6_right := by decide +kernel

private def box13224_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram6_left.bind (run row13224Orientation.signs 9 0x312021633260613060316130639860323260))).map Grid.toRows)
private def box13224_9_gram7_run0 : Option (Grid 12) := box13224_9_gram7_run0Rows.map Grid.ofRows
private theorem box13224_9_gram7_run0_eq : (box13224_9_gram6_left.bind (run row13224Orientation.signs 9 0x312021633260613060316130639860323260)) = box13224_9_gram7_run0 := by decide +kernel

private theorem box13224_9_gram7_run : box13224_9_gram6_left.bind (run row13224Orientation.signs 9 0x312021633260613060316130639860323260) = box13224_9_gram7_run0 :=
  box13224_9_gram7_run0_eq

def box13224_9_gram7 : Tree 12 := .close 9 0x312021633260613060316130639860323260
private theorem box13224_9_gram7_checked : box13224_9_gram7.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box13224_9_gram7_run (by decide +kernel)

private def box13224_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_9_gram6_right.bind (run row13224Orientation.signs 28 0x60323261603121306120321021a661a3a263604340313260a230213063986098603293a143a1a03190313260439893b7b397a397a1949173))).map Grid.toRows)
private def box13224_9_gram8_run0 : Option (Grid 12) := box13224_9_gram8_run0Rows.map Grid.ofRows
private theorem box13224_9_gram8_run0_eq : (box13224_9_gram6_right.bind (run row13224Orientation.signs 28 0x60323261603121306120321021a661a3a263604340313260a230213063986098603293a143a1a03190313260439893b7b397a397a1949173)) = box13224_9_gram8_run0 := by decide +kernel

private theorem box13224_9_gram8_run : box13224_9_gram6_right.bind (run row13224Orientation.signs 28 0x60323261603121306120321021a661a3a263604340313260a230213063986098603293a143a1a03190313260439893b7b397a397a1949173) = box13224_9_gram8_run0 :=
  box13224_9_gram8_run0_eq

def box13224_9_gram8 : Tree 12 := .close 28 0x60323261603121306120321021a661a3a263604340313260a230213063986098603293a143a1a03190313260439893b7b397a397a1949173
private theorem box13224_9_gram8_checked : box13224_9_gram8.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box13224_9_gram8_run (by decide +kernel)

def box13224_9_gram6 : Tree 12 := .split 2 0x60846032 3 9 (164640929912196) box13224_9_gram7 box13224_9_gram8
private theorem box13224_9_gram6_checked : box13224_9_gram6.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_9_gram6_run box13224_9_gram6_left_eq box13224_9_gram6_right_eq box13224_9_gram7_checked box13224_9_gram8_checked

def box13224_9_gram0 : Tree 12 := .split 20 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a89484a9a864403184a943a661a4a86464a3 3 9 (120321873988820) box13224_9_gram1 box13224_9_gram6
private theorem box13224_9_gram0_checked : box13224_9_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_9_start = true :=
  Tree.checkToFrom_split_eq box13224_9_gram0_run box13224_9_gram0_left_eq box13224_9_gram0_right_eq box13224_9_gram1_checked box13224_9_gram6_checked

def box13224_9 : CoherenceTree 12 := .box box13224_9_gram0

theorem box13224_9_checked : box13224_9.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13224_9_gram0)
    box13224_9_start_eq box13224_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
