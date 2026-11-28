module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12902_7_start : Option (Grid 12) := box12902_7_startRows.map Grid.ofRows
private theorem box12902_7_start_eq : (some (angleStart row12902Pattern row12902Cuts (207482242207841, 207851678114774))) = box12902_7_start := by decide +kernel

private def box12902_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_start.bind (run row12902Orientation.signs 27 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a86484a9a89484a9a894a864a06384a9a894a864403184a943a661a4a86464a3))).map Grid.toRows)
private def box12902_7_gram0_run0 : Option (Grid 12) := box12902_7_gram0_run0Rows.map Grid.ofRows
private theorem box12902_7_gram0_run0_eq : (box12902_7_start.bind (run row12902Orientation.signs 27 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a86484a9a89484a9a894a864a06384a9a894a864403184a943a661a4a86464a3)) = box12902_7_gram0_run0 := by decide +kernel

private theorem box12902_7_gram0_run : box12902_7_start.bind (run row12902Orientation.signs 27 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a86484a9a89484a9a894a864a06384a9a894a864403184a943a661a4a86464a3) = box12902_7_gram0_run0 :=
  box12902_7_gram0_run0_eq

private def box12902_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram0_run0 0 0 3 9 (118224929257558) false).map Grid.toRows)
private def box12902_7_gram0_left : Option (Grid 12) := box12902_7_gram0_leftRows.map Grid.ofRows
private theorem box12902_7_gram0_left_eq : splitChild? row12902Orientation.signs box12902_7_gram0_run0 0 0 3 9 (118224929257558) false = box12902_7_gram0_left := by decide +kernel

private def box12902_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram0_run0 0 0 3 9 (118224929257558) true).map Grid.toRows)
private def box12902_7_gram0_right : Option (Grid 12) := box12902_7_gram0_rightRows.map Grid.ofRows
private theorem box12902_7_gram0_right_eq : splitChild? row12902Orientation.signs box12902_7_gram0_run0 0 0 3 9 (118224929257558) true = box12902_7_gram0_right := by decide +kernel

private def box12902_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram0_left.bind (run row12902Orientation.signs 10 0x84a9a8646032326084a9a89460846032326084a9))).map Grid.toRows)
private def box12902_7_gram1_run0 : Option (Grid 12) := box12902_7_gram1_run0Rows.map Grid.ofRows
private theorem box12902_7_gram1_run0_eq : (box12902_7_gram0_left.bind (run row12902Orientation.signs 10 0x84a9a8646032326084a9a89460846032326084a9)) = box12902_7_gram1_run0 := by decide +kernel

private theorem box12902_7_gram1_run : box12902_7_gram0_left.bind (run row12902Orientation.signs 10 0x84a9a8646032326084a9a89460846032326084a9) = box12902_7_gram1_run0 :=
  box12902_7_gram1_run0_eq

private def box12902_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram1_run0 0 0 3 9 (73411554828950) false).map Grid.toRows)
private def box12902_7_gram1_left : Option (Grid 12) := box12902_7_gram1_leftRows.map Grid.ofRows
private theorem box12902_7_gram1_left_eq : splitChild? row12902Orientation.signs box12902_7_gram1_run0 0 0 3 9 (73411554828950) false = box12902_7_gram1_left := by decide +kernel

private def box12902_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram1_run0 0 0 3 9 (73411554828950) true).map Grid.toRows)
private def box12902_7_gram1_right : Option (Grid 12) := box12902_7_gram1_rightRows.map Grid.ofRows
private theorem box12902_7_gram1_right_eq : splitChild? row12902Orientation.signs box12902_7_gram1_run0 0 0 3 9 (73411554828950) true = box12902_7_gram1_right := by decide +kernel

private def box12902_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box12902_7_gram2_run0 : Option (Grid 12) := box12902_7_gram2_run0Rows.map Grid.ofRows
private theorem box12902_7_gram2_run0_eq : (box12902_7_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493)) = box12902_7_gram2_run0 := by decide +kernel

private theorem box12902_7_gram2_run : box12902_7_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493) = box12902_7_gram2_run0 :=
  box12902_7_gram2_run0_eq

def box12902_7_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box12902_7_gram2_checked : box12902_7_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_7_gram2_run (by decide +kernel)

private def box12902_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram1_right.bind (run row12902Orientation.signs 8 0x613060323260608484a96398a894a864))).map Grid.toRows)
private def box12902_7_gram3_run0 : Option (Grid 12) := box12902_7_gram3_run0Rows.map Grid.ofRows
private theorem box12902_7_gram3_run0_eq : (box12902_7_gram1_right.bind (run row12902Orientation.signs 8 0x613060323260608484a96398a894a864)) = box12902_7_gram3_run0 := by decide +kernel

private theorem box12902_7_gram3_run : box12902_7_gram1_right.bind (run row12902Orientation.signs 8 0x613060323260608484a96398a894a864) = box12902_7_gram3_run0 :=
  box12902_7_gram3_run0_eq

private def box12902_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram3_run0 0 0 3 4 (67587860777163) false).map Grid.toRows)
private def box12902_7_gram3_left : Option (Grid 12) := box12902_7_gram3_leftRows.map Grid.ofRows
private theorem box12902_7_gram3_left_eq : splitChild? row12902Orientation.signs box12902_7_gram3_run0 0 0 3 4 (67587860777163) false = box12902_7_gram3_left := by decide +kernel

private def box12902_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram3_run0 0 0 3 4 (67587860777163) true).map Grid.toRows)
private def box12902_7_gram3_right : Option (Grid 12) := box12902_7_gram3_rightRows.map Grid.ofRows
private theorem box12902_7_gram3_right_eq : splitChild? row12902Orientation.signs box12902_7_gram3_run0 0 0 3 4 (67587860777163) true = box12902_7_gram3_right := by decide +kernel

private def box12902_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram3_left.bind (run row12902Orientation.signs 18 0x31606130639896a4936464a39643604360324061326061306398a3949643604340614031))).map Grid.toRows)
private def box12902_7_gram4_run0 : Option (Grid 12) := box12902_7_gram4_run0Rows.map Grid.ofRows
private theorem box12902_7_gram4_run0_eq : (box12902_7_gram3_left.bind (run row12902Orientation.signs 18 0x31606130639896a4936464a39643604360324061326061306398a3949643604340614031)) = box12902_7_gram4_run0 := by decide +kernel

private theorem box12902_7_gram4_run : box12902_7_gram3_left.bind (run row12902Orientation.signs 18 0x31606130639896a4936464a39643604360324061326061306398a3949643604340614031) = box12902_7_gram4_run0 :=
  box12902_7_gram4_run0_eq

def box12902_7_gram4 : Tree 12 := .close 18 0x31606130639896a4936464a39643604360324061326061306398a3949643604340614031
private theorem box12902_7_gram4_checked : box12902_7_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12902_7_gram4_run (by decide +kernel)

private def box12902_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3))).map Grid.toRows)
private def box12902_7_gram5_run0 : Option (Grid 12) := box12902_7_gram5_run0Rows.map Grid.ofRows
private theorem box12902_7_gram5_run0_eq : (box12902_7_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3)) = box12902_7_gram5_run0 := by decide +kernel

private theorem box12902_7_gram5_run : box12902_7_gram3_right.bind (run row12902Orientation.signs 2 0x639464a3) = box12902_7_gram5_run0 :=
  box12902_7_gram5_run0_eq

def box12902_7_gram5 : Tree 12 := .close 2 0x639464a3
private theorem box12902_7_gram5_checked : box12902_7_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12902_7_gram5_run (by decide +kernel)

def box12902_7_gram3 : Tree 12 := .split 8 0x613060323260608484a96398a894a864 3 4 (67587860777163) box12902_7_gram4 box12902_7_gram5
private theorem box12902_7_gram3_checked : box12902_7_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12902_7_gram3_run box12902_7_gram3_left_eq box12902_7_gram3_right_eq box12902_7_gram4_checked box12902_7_gram5_checked

def box12902_7_gram1 : Tree 12 := .split 10 0x84a9a8646032326084a9a89460846032326084a9 3 9 (73411554828950) box12902_7_gram2 box12902_7_gram3
private theorem box12902_7_gram1_checked : box12902_7_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_7_gram1_run box12902_7_gram1_left_eq box12902_7_gram1_right_eq box12902_7_gram2_checked box12902_7_gram3_checked

private def box12902_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram0_right.bind (run row12902Orientation.signs 5 0x60323260608460323260))).map Grid.toRows)
private def box12902_7_gram6_run0 : Option (Grid 12) := box12902_7_gram6_run0Rows.map Grid.ofRows
private theorem box12902_7_gram6_run0_eq : (box12902_7_gram0_right.bind (run row12902Orientation.signs 5 0x60323260608460323260)) = box12902_7_gram6_run0 := by decide +kernel

private theorem box12902_7_gram6_run : box12902_7_gram0_right.bind (run row12902Orientation.signs 5 0x60323260608460323260) = box12902_7_gram6_run0 :=
  box12902_7_gram6_run0_eq

private def box12902_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram6_run0 0 0 3 9 (163038303686166) false).map Grid.toRows)
private def box12902_7_gram6_left : Option (Grid 12) := box12902_7_gram6_leftRows.map Grid.ofRows
private theorem box12902_7_gram6_left_eq : splitChild? row12902Orientation.signs box12902_7_gram6_run0 0 0 3 9 (163038303686166) false = box12902_7_gram6_left := by decide +kernel

private def box12902_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram6_run0 0 0 3 9 (163038303686166) true).map Grid.toRows)
private def box12902_7_gram6_right : Option (Grid 12) := box12902_7_gram6_rightRows.map Grid.ofRows
private theorem box12902_7_gram6_right_eq : splitChild? row12902Orientation.signs box12902_7_gram6_run0 0 0 3 9 (163038303686166) true = box12902_7_gram6_right := by decide +kernel

private def box12902_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram6_left.bind (run row12902Orientation.signs 5 0x61306320603161306398))).map Grid.toRows)
private def box12902_7_gram7_run0 : Option (Grid 12) := box12902_7_gram7_run0Rows.map Grid.ofRows
private theorem box12902_7_gram7_run0_eq : (box12902_7_gram6_left.bind (run row12902Orientation.signs 5 0x61306320603161306398)) = box12902_7_gram7_run0 := by decide +kernel

private theorem box12902_7_gram7_run : box12902_7_gram6_left.bind (run row12902Orientation.signs 5 0x61306320603161306398) = box12902_7_gram7_run0 :=
  box12902_7_gram7_run0_eq

def box12902_7_gram7 : Tree 12 := .close 5 0x61306320603161306398
private theorem box12902_7_gram7_checked : box12902_7_gram7.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12902_7_gram7_run (by decide +kernel)

private def box12902_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram6_right.bind (run row12902Orientation.signs 7 0xa03184a94398a397a194a8649173))).map Grid.toRows)
private def box12902_7_gram8_run0 : Option (Grid 12) := box12902_7_gram8_run0Rows.map Grid.ofRows
private theorem box12902_7_gram8_run0_eq : (box12902_7_gram6_right.bind (run row12902Orientation.signs 7 0xa03184a94398a397a194a8649173)) = box12902_7_gram8_run0 := by decide +kernel

private theorem box12902_7_gram8_run : box12902_7_gram6_right.bind (run row12902Orientation.signs 7 0xa03184a94398a397a194a8649173) = box12902_7_gram8_run0 :=
  box12902_7_gram8_run0_eq

private def box12902_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram8_run0 0 0 3 4 (69811726202242) false).map Grid.toRows)
private def box12902_7_gram8_left : Option (Grid 12) := box12902_7_gram8_leftRows.map Grid.ofRows
private theorem box12902_7_gram8_left_eq : splitChild? row12902Orientation.signs box12902_7_gram8_run0 0 0 3 4 (69811726202242) false = box12902_7_gram8_left := by decide +kernel

private def box12902_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_7_gram8_run0 0 0 3 4 (69811726202242) true).map Grid.toRows)
private def box12902_7_gram8_right : Option (Grid 12) := box12902_7_gram8_rightRows.map Grid.ofRows
private theorem box12902_7_gram8_right_eq : splitChild? row12902Orientation.signs box12902_7_gram8_run0 0 0 3 4 (69811726202242) true = box12902_7_gram8_right := by decide +kernel

private def box12902_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram8_left.bind (run row12902Orientation.signs 23 0x632121306120321021a66384a263604360323260a2306130213084a9a894a3946384a86464a36043603240313260))).map Grid.toRows)
private def box12902_7_gram9_run0 : Option (Grid 12) := box12902_7_gram9_run0Rows.map Grid.ofRows
private theorem box12902_7_gram9_run0_eq : (box12902_7_gram8_left.bind (run row12902Orientation.signs 23 0x632121306120321021a66384a263604360323260a2306130213084a9a894a3946384a86464a36043603240313260)) = box12902_7_gram9_run0 := by decide +kernel

private theorem box12902_7_gram9_run : box12902_7_gram8_left.bind (run row12902Orientation.signs 23 0x632121306120321021a66384a263604360323260a2306130213084a9a894a3946384a86464a36043603240313260) = box12902_7_gram9_run0 :=
  box12902_7_gram9_run0_eq

def box12902_7_gram9 : Tree 12 := .close 23 0x632121306120321021a66384a263604360323260a2306130213084a9a894a3946384a86464a36043603240313260
private theorem box12902_7_gram9_checked : box12902_7_gram9.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12902_7_gram9_run (by decide +kernel)

private def box12902_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_7_gram8_right.bind (run row12902Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12902_7_gram10_run0 : Option (Grid 12) := box12902_7_gram10_run0Rows.map Grid.ofRows
private theorem box12902_7_gram10_run0_eq : (box12902_7_gram8_right.bind (run row12902Orientation.signs 2 0x43204031)) = box12902_7_gram10_run0 := by decide +kernel

private theorem box12902_7_gram10_run : box12902_7_gram8_right.bind (run row12902Orientation.signs 2 0x43204031) = box12902_7_gram10_run0 :=
  box12902_7_gram10_run0_eq

def box12902_7_gram10 : Tree 12 := .close 2 0x43204031
private theorem box12902_7_gram10_checked : box12902_7_gram10.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12902_7_gram10_run (by decide +kernel)

def box12902_7_gram8 : Tree 12 := .split 7 0xa03184a94398a397a194a8649173 3 4 (69811726202242) box12902_7_gram9 box12902_7_gram10
private theorem box12902_7_gram8_checked : box12902_7_gram8.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box12902_7_gram8_run box12902_7_gram8_left_eq box12902_7_gram8_right_eq box12902_7_gram9_checked box12902_7_gram10_checked

def box12902_7_gram6 : Tree 12 := .split 5 0x60323260608460323260 3 9 (163038303686166) box12902_7_gram7 box12902_7_gram8
private theorem box12902_7_gram6_checked : box12902_7_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_7_gram6_run box12902_7_gram6_left_eq box12902_7_gram6_right_eq box12902_7_gram7_checked box12902_7_gram8_checked

def box12902_7_gram0 : Tree 12 := .split 27 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a86484a9a89484a9a894a864a06384a9a894a864403184a943a661a4a86464a3 3 9 (118224929257558) box12902_7_gram1 box12902_7_gram6
private theorem box12902_7_gram0_checked : box12902_7_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_7_start = true :=
  Tree.checkToFrom_split_eq box12902_7_gram0_run box12902_7_gram0_left_eq box12902_7_gram0_right_eq box12902_7_gram1_checked box12902_7_gram6_checked

def box12902_7 : CoherenceTree 12 := .box box12902_7_gram0

theorem box12902_7_checked : box12902_7.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12902_7_gram0)
    box12902_7_start_eq box12902_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
