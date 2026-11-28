module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12902_9_start : Option (Grid 12) := box12902_9_startRows.map Grid.ofRows
private theorem box12902_9_start_eq : (some (angleStart row12902Pattern row12902Cuts (208221114021707, 208590549928640))) = box12902_9_start := by decide +kernel

private def box12902_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a894a864a06384a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3))).map Grid.toRows)
private def box12902_9_gram0_run0 : Option (Grid 12) := box12902_9_gram0_run0Rows.map Grid.ofRows
private theorem box12902_9_gram0_run0_eq : (box12902_9_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a894a864a06384a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3)) = box12902_9_gram0_run0 := by decide +kernel

private theorem box12902_9_gram0_run : box12902_9_start.bind (run row12902Orientation.signs 22 0x96a496a8a89484a9a894a864a06384a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3) = box12902_9_gram0_run0 :=
  box12902_9_gram0_run0_eq

private def box12902_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram0_run0 0 0 3 9 (119621583717204) false).map Grid.toRows)
private def box12902_9_gram0_left : Option (Grid 12) := box12902_9_gram0_leftRows.map Grid.ofRows
private theorem box12902_9_gram0_left_eq : splitChild? row12902Orientation.signs box12902_9_gram0_run0 0 0 3 9 (119621583717204) false = box12902_9_gram0_left := by decide +kernel

private def box12902_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram0_run0 0 0 3 9 (119621583717204) true).map Grid.toRows)
private def box12902_9_gram0_right : Option (Grid 12) := box12902_9_gram0_rightRows.map Grid.ofRows
private theorem box12902_9_gram0_right_eq : splitChild? row12902Orientation.signs box12902_9_gram0_run0 0 0 3 9 (119621583717204) true = box12902_9_gram0_right := by decide +kernel

private theorem box12902_9_gram1_run : box12902_9_gram0_left.bind (run row12902Orientation.signs 0 0x0) = box12902_9_gram0_left :=
  run_from_zero row12902Orientation.signs 0 box12902_9_gram0_left

private def box12902_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram0_left 0 0 3 9 (75137100611486) false).map Grid.toRows)
private def box12902_9_gram1_left : Option (Grid 12) := box12902_9_gram1_leftRows.map Grid.ofRows
private theorem box12902_9_gram1_left_eq : splitChild? row12902Orientation.signs box12902_9_gram0_left 0 0 3 9 (75137100611486) false = box12902_9_gram1_left := by decide +kernel

private def box12902_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram0_left 0 0 3 9 (75137100611486) true).map Grid.toRows)
private def box12902_9_gram1_right : Option (Grid 12) := box12902_9_gram1_rightRows.map Grid.ofRows
private theorem box12902_9_gram1_right_eq : splitChild? row12902Orientation.signs box12902_9_gram0_left 0 0 3 9 (75137100611486) true = box12902_9_gram1_right := by decide +kernel

private def box12902_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box12902_9_gram2_run0 : Option (Grid 12) := box12902_9_gram2_run0Rows.map Grid.ofRows
private theorem box12902_9_gram2_run0_eq : (box12902_9_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493)) = box12902_9_gram2_run0 := by decide +kernel

private theorem box12902_9_gram2_run : box12902_9_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493) = box12902_9_gram2_run0 :=
  box12902_9_gram2_run0_eq

def box12902_9_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box12902_9_gram2_checked : box12902_9_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_9_gram2_run (by decide +kernel)

private def box12902_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram1_right.bind (run row12902Orientation.signs 5 0x60323260603263986084))).map Grid.toRows)
private def box12902_9_gram3_run0 : Option (Grid 12) := box12902_9_gram3_run0Rows.map Grid.ofRows
private theorem box12902_9_gram3_run0_eq : (box12902_9_gram1_right.bind (run row12902Orientation.signs 5 0x60323260603263986084)) = box12902_9_gram3_run0 := by decide +kernel

private theorem box12902_9_gram3_run : box12902_9_gram1_right.bind (run row12902Orientation.signs 5 0x60323260603263986084) = box12902_9_gram3_run0 :=
  box12902_9_gram3_run0_eq

private def box12902_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram3_run0 0 0 3 4 (65635274565793) false).map Grid.toRows)
private def box12902_9_gram3_left : Option (Grid 12) := box12902_9_gram3_leftRows.map Grid.ofRows
private theorem box12902_9_gram3_left_eq : splitChild? row12902Orientation.signs box12902_9_gram3_run0 0 0 3 4 (65635274565793) false = box12902_9_gram3_left := by decide +kernel

private def box12902_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram3_run0 0 0 3 4 (65635274565793) true).map Grid.toRows)
private def box12902_9_gram3_right : Option (Grid 12) := box12902_9_gram3_rightRows.map Grid.ofRows
private theorem box12902_9_gram3_right_eq : splitChild? row12902Orientation.signs box12902_9_gram3_run0 0 0 3 4 (65635274565793) true = box12902_9_gram3_right := by decide +kernel

private def box12902_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031))).map Grid.toRows)
private def box12902_9_gram4_run0 : Option (Grid 12) := box12902_9_gram4_run0Rows.map Grid.ofRows
private theorem box12902_9_gram4_run0_eq : (box12902_9_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031)) = box12902_9_gram4_run0 := by decide +kernel

private theorem box12902_9_gram4_run : box12902_9_gram3_left.bind (run row12902Orientation.signs 14 0x31606130639464a3604360324061326061306398a394964360434031) = box12902_9_gram4_run0 :=
  box12902_9_gram4_run0_eq

def box12902_9_gram4 : Tree 12 := .close 14 0x31606130639464a3604360324061326061306398a394964360434031
private theorem box12902_9_gram4_checked : box12902_9_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12902_9_gram4_run (by decide +kernel)

private def box12902_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3))).map Grid.toRows)
private def box12902_9_gram5_run0 : Option (Grid 12) := box12902_9_gram5_run0Rows.map Grid.ofRows
private theorem box12902_9_gram5_run0_eq : (box12902_9_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3)) = box12902_9_gram5_run0 := by decide +kernel

private theorem box12902_9_gram5_run : box12902_9_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3) = box12902_9_gram5_run0 :=
  box12902_9_gram5_run0_eq

def box12902_9_gram5 : Tree 12 := .close 2 0x639464a3
private theorem box12902_9_gram5_checked : box12902_9_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12902_9_gram5_run (by decide +kernel)

def box12902_9_gram3 : Tree 12 := .split 5 0x60323260603263986084 3 4 (65635274565793) box12902_9_gram4 box12902_9_gram5
private theorem box12902_9_gram3_checked : box12902_9_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12902_9_gram3_run box12902_9_gram3_left_eq box12902_9_gram3_right_eq box12902_9_gram4_checked box12902_9_gram5_checked

def box12902_9_gram1 : Tree 12 := .split 0 0x0 3 9 (75137100611486) box12902_9_gram2 box12902_9_gram3
private theorem box12902_9_gram1_checked : box12902_9_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_9_gram1_run box12902_9_gram1_left_eq box12902_9_gram1_right_eq box12902_9_gram2_checked box12902_9_gram3_checked

private def box12902_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram0_right.bind (run row12902Orientation.signs 4 0x6032326060846032))).map Grid.toRows)
private def box12902_9_gram6_run0 : Option (Grid 12) := box12902_9_gram6_run0Rows.map Grid.ofRows
private theorem box12902_9_gram6_run0_eq : (box12902_9_gram0_right.bind (run row12902Orientation.signs 4 0x6032326060846032)) = box12902_9_gram6_run0 := by decide +kernel

private theorem box12902_9_gram6_run : box12902_9_gram0_right.bind (run row12902Orientation.signs 4 0x6032326060846032) = box12902_9_gram6_run0 :=
  box12902_9_gram6_run0_eq

private def box12902_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram6_run0 0 0 3 9 (164106066822922) false).map Grid.toRows)
private def box12902_9_gram6_left : Option (Grid 12) := box12902_9_gram6_leftRows.map Grid.ofRows
private theorem box12902_9_gram6_left_eq : splitChild? row12902Orientation.signs box12902_9_gram6_run0 0 0 3 9 (164106066822922) false = box12902_9_gram6_left := by decide +kernel

private def box12902_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_9_gram6_run0 0 0 3 9 (164106066822922) true).map Grid.toRows)
private def box12902_9_gram6_right : Option (Grid 12) := box12902_9_gram6_rightRows.map Grid.ofRows
private theorem box12902_9_gram6_right_eq : splitChild? row12902Orientation.signs box12902_9_gram6_run0 0 0 3 9 (164106066822922) true = box12902_9_gram6_right := by decide +kernel

private def box12902_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram6_left.bind (run row12902Orientation.signs 9 0x631060326031326061306320603161306398))).map Grid.toRows)
private def box12902_9_gram7_run0 : Option (Grid 12) := box12902_9_gram7_run0Rows.map Grid.ofRows
private theorem box12902_9_gram7_run0_eq : (box12902_9_gram6_left.bind (run row12902Orientation.signs 9 0x631060326031326061306320603161306398)) = box12902_9_gram7_run0 := by decide +kernel

private theorem box12902_9_gram7_run : box12902_9_gram6_left.bind (run row12902Orientation.signs 9 0x631060326031326061306320603161306398) = box12902_9_gram7_run0 :=
  box12902_9_gram7_run0_eq

def box12902_9_gram7 : Tree 12 := .close 9 0x631060326031326061306320603161306398
private theorem box12902_9_gram7_checked : box12902_9_gram7.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12902_9_gram7_run (by decide +kernel)

private def box12902_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_9_gram6_right.bind (run row12902Orientation.signs 21 0x32a1a261326121306120321021a6a2636043603240612130321021a661a3a2302130a031a397a1949173))).map Grid.toRows)
private def box12902_9_gram8_run0 : Option (Grid 12) := box12902_9_gram8_run0Rows.map Grid.ofRows
private theorem box12902_9_gram8_run0_eq : (box12902_9_gram6_right.bind (run row12902Orientation.signs 21 0x32a1a261326121306120321021a6a2636043603240612130321021a661a3a2302130a031a397a1949173)) = box12902_9_gram8_run0 := by decide +kernel

private theorem box12902_9_gram8_run : box12902_9_gram6_right.bind (run row12902Orientation.signs 21 0x32a1a261326121306120321021a6a2636043603240612130321021a661a3a2302130a031a397a1949173) = box12902_9_gram8_run0 :=
  box12902_9_gram8_run0_eq

def box12902_9_gram8 : Tree 12 := .close 21 0x32a1a261326121306120321021a6a2636043603240612130321021a661a3a2302130a031a397a1949173
private theorem box12902_9_gram8_checked : box12902_9_gram8.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12902_9_gram8_run (by decide +kernel)

def box12902_9_gram6 : Tree 12 := .split 4 0x6032326060846032 3 9 (164106066822922) box12902_9_gram7 box12902_9_gram8
private theorem box12902_9_gram6_checked : box12902_9_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_9_gram6_run box12902_9_gram6_left_eq box12902_9_gram6_right_eq box12902_9_gram7_checked box12902_9_gram8_checked

def box12902_9_gram0 : Tree 12 := .split 22 0x96a496a8a89484a9a894a864a06384a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3 3 9 (119621583717204) box12902_9_gram1 box12902_9_gram6
private theorem box12902_9_gram0_checked : box12902_9_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_9_start = true :=
  Tree.checkToFrom_split_eq box12902_9_gram0_run box12902_9_gram0_left_eq box12902_9_gram0_right_eq box12902_9_gram1_checked box12902_9_gram6_checked

def box12902_9 : CoherenceTree 12 := .box box12902_9_gram0

theorem box12902_9_checked : box12902_9.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12902_9_gram0)
    box12902_9_start_eq box12902_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
