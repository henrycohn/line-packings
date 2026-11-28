module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13224_7_start : Option (Grid 12) := box13224_7_startRows.map Grid.ofRows
private theorem box13224_7_start_eq : (some (angleStart row13224Pattern row13224Cuts (207851678114774, 208221114021707))) = box13224_7_start := by decide +kernel

private def box13224_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_start.bind (run row13224Orientation.signs 24 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a894a86484a9a89484a9a894a864403184a943a661a4a86464a3))).map Grid.toRows)
private def box13224_7_gram0_run0 : Option (Grid 12) := box13224_7_gram0_run0Rows.map Grid.ofRows
private theorem box13224_7_gram0_run0_eq : (box13224_7_start.bind (run row13224Orientation.signs 24 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a894a86484a9a89484a9a894a864403184a943a661a4a86464a3)) = box13224_7_gram0_run0 := by decide +kernel

private theorem box13224_7_gram0_run : box13224_7_start.bind (run row13224Orientation.signs 24 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a894a86484a9a89484a9a894a864403184a943a661a4a86464a3) = box13224_7_gram0_run0 :=
  box13224_7_gram0_run0_eq

private def box13224_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram0_run0 0 0 3 9 (118922601472234) false).map Grid.toRows)
private def box13224_7_gram0_left : Option (Grid 12) := box13224_7_gram0_leftRows.map Grid.ofRows
private theorem box13224_7_gram0_left_eq : splitChild? row13224Orientation.signs box13224_7_gram0_run0 0 0 3 9 (118922601472234) false = box13224_7_gram0_left := by decide +kernel

private def box13224_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram0_run0 0 0 3 9 (118922601472234) true).map Grid.toRows)
private def box13224_7_gram0_right : Option (Grid 12) := box13224_7_gram0_rightRows.map Grid.ofRows
private theorem box13224_7_gram0_right_eq : splitChild? row13224Orientation.signs box13224_7_gram0_run0 0 0 3 9 (118922601472234) true = box13224_7_gram0_right := by decide +kernel

private theorem box13224_7_gram1_run : box13224_7_gram0_left.bind (run row13224Orientation.signs 0 0x0) = box13224_7_gram0_left :=
  run_from_zero row13224Orientation.signs 0 box13224_7_gram0_left

private def box13224_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram0_left 0 0 3 9 (74273345197498) false).map Grid.toRows)
private def box13224_7_gram1_left : Option (Grid 12) := box13224_7_gram1_leftRows.map Grid.ofRows
private theorem box13224_7_gram1_left_eq : splitChild? row13224Orientation.signs box13224_7_gram0_left 0 0 3 9 (74273345197498) false = box13224_7_gram1_left := by decide +kernel

private def box13224_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram0_left 0 0 3 9 (74273345197498) true).map Grid.toRows)
private def box13224_7_gram1_right : Option (Grid 12) := box13224_7_gram1_rightRows.map Grid.ofRows
private theorem box13224_7_gram1_right_eq : splitChild? row13224Orientation.signs box13224_7_gram0_left 0 0 3 9 (74273345197498) true = box13224_7_gram1_right := by decide +kernel

private def box13224_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box13224_7_gram2_run0 : Option (Grid 12) := box13224_7_gram2_run0Rows.map Grid.ofRows
private theorem box13224_7_gram2_run0_eq : (box13224_7_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493)) = box13224_7_gram2_run0 := by decide +kernel

private theorem box13224_7_gram2_run : box13224_7_gram1_left.bind (run row13224Orientation.signs 4 0x439884a6a8948493) = box13224_7_gram2_run0 :=
  box13224_7_gram2_run0_eq

def box13224_7_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box13224_7_gram2_checked : box13224_7_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box13224_7_gram2_run (by decide +kernel)

private def box13224_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram1_right.bind (run row13224Orientation.signs 8 0x60323260613060323260603260846398))).map Grid.toRows)
private def box13224_7_gram3_run0 : Option (Grid 12) := box13224_7_gram3_run0Rows.map Grid.ofRows
private theorem box13224_7_gram3_run0_eq : (box13224_7_gram1_right.bind (run row13224Orientation.signs 8 0x60323260613060323260603260846398)) = box13224_7_gram3_run0 := by decide +kernel

private theorem box13224_7_gram3_run : box13224_7_gram1_right.bind (run row13224Orientation.signs 8 0x60323260613060323260603260846398) = box13224_7_gram3_run0 :=
  box13224_7_gram3_run0_eq

private def box13224_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram3_run0 0 0 3 4 (66623201951484) false).map Grid.toRows)
private def box13224_7_gram3_left : Option (Grid 12) := box13224_7_gram3_leftRows.map Grid.ofRows
private theorem box13224_7_gram3_left_eq : splitChild? row13224Orientation.signs box13224_7_gram3_run0 0 0 3 4 (66623201951484) false = box13224_7_gram3_left := by decide +kernel

private def box13224_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram3_run0 0 0 3 4 (66623201951484) true).map Grid.toRows)
private def box13224_7_gram3_right : Option (Grid 12) := box13224_7_gram3_rightRows.map Grid.ofRows
private theorem box13224_7_gram3_right_eq : splitChild? row13224Orientation.signs box13224_7_gram3_run0 0 0 3 4 (66623201951484) true = box13224_7_gram3_right := by decide +kernel

private def box13224_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram3_left.bind (run row13224Orientation.signs 25 0x43a943a693a463a4a394a364649343616130639896a4936464a39643604360324061326061306398a3949643604340614031))).map Grid.toRows)
private def box13224_7_gram4_run0 : Option (Grid 12) := box13224_7_gram4_run0Rows.map Grid.ofRows
private theorem box13224_7_gram4_run0_eq : (box13224_7_gram3_left.bind (run row13224Orientation.signs 25 0x43a943a693a463a4a394a364649343616130639896a4936464a39643604360324061326061306398a3949643604340614031)) = box13224_7_gram4_run0 := by decide +kernel

private theorem box13224_7_gram4_run : box13224_7_gram3_left.bind (run row13224Orientation.signs 25 0x43a943a693a463a4a394a364649343616130639896a4936464a39643604360324061326061306398a3949643604340614031) = box13224_7_gram4_run0 :=
  box13224_7_gram4_run0_eq

def box13224_7_gram4 : Tree 12 := .close 25 0x43a943a693a463a4a394a364649343616130639896a4936464a39643604360324061326061306398a3949643604340614031
private theorem box13224_7_gram4_checked : box13224_7_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13224_7_gram4_run (by decide +kernel)

private def box13224_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3))).map Grid.toRows)
private def box13224_7_gram5_run0 : Option (Grid 12) := box13224_7_gram5_run0Rows.map Grid.ofRows
private theorem box13224_7_gram5_run0_eq : (box13224_7_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3)) = box13224_7_gram5_run0 := by decide +kernel

private theorem box13224_7_gram5_run : box13224_7_gram3_right.bind (run row13224Orientation.signs 2 0x639464a3) = box13224_7_gram5_run0 :=
  box13224_7_gram5_run0_eq

def box13224_7_gram5 : Tree 12 := .close 2 0x639464a3
private theorem box13224_7_gram5_checked : box13224_7_gram5.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13224_7_gram5_run (by decide +kernel)

def box13224_7_gram3 : Tree 12 := .split 8 0x60323260613060323260603260846398 3 4 (66623201951484) box13224_7_gram4 box13224_7_gram5
private theorem box13224_7_gram3_checked : box13224_7_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13224_7_gram3_run box13224_7_gram3_left_eq box13224_7_gram3_right_eq box13224_7_gram4_checked box13224_7_gram5_checked

def box13224_7_gram1 : Tree 12 := .split 0 0x0 3 9 (74273345197498) box13224_7_gram2 box13224_7_gram3
private theorem box13224_7_gram1_checked : box13224_7_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13224_7_gram1_run box13224_7_gram1_left_eq box13224_7_gram1_right_eq box13224_7_gram2_checked box13224_7_gram3_checked

private def box13224_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032))).map Grid.toRows)
private def box13224_7_gram6_run0 : Option (Grid 12) := box13224_7_gram6_run0Rows.map Grid.ofRows
private theorem box13224_7_gram6_run0_eq : (box13224_7_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032)) = box13224_7_gram6_run0 := by decide +kernel

private theorem box13224_7_gram6_run : box13224_7_gram0_right.bind (run row13224Orientation.signs 3 0x603232606032) = box13224_7_gram6_run0 :=
  box13224_7_gram6_run0_eq

private def box13224_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram6_run0 0 0 3 9 (163571857746970) false).map Grid.toRows)
private def box13224_7_gram6_left : Option (Grid 12) := box13224_7_gram6_leftRows.map Grid.ofRows
private theorem box13224_7_gram6_left_eq : splitChild? row13224Orientation.signs box13224_7_gram6_run0 0 0 3 9 (163571857746970) false = box13224_7_gram6_left := by decide +kernel

private def box13224_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram6_run0 0 0 3 9 (163571857746970) true).map Grid.toRows)
private def box13224_7_gram6_right : Option (Grid 12) := box13224_7_gram6_rightRows.map Grid.ofRows
private theorem box13224_7_gram6_right_eq : splitChild? row13224Orientation.signs box13224_7_gram6_run0 0 0 3 9 (163571857746970) true = box13224_7_gram6_right := by decide +kernel

private def box13224_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram6_left.bind (run row13224Orientation.signs 6 0x316063206031613063986084))).map Grid.toRows)
private def box13224_7_gram7_run0 : Option (Grid 12) := box13224_7_gram7_run0Rows.map Grid.ofRows
private theorem box13224_7_gram7_run0_eq : (box13224_7_gram6_left.bind (run row13224Orientation.signs 6 0x316063206031613063986084)) = box13224_7_gram7_run0 := by decide +kernel

private theorem box13224_7_gram7_run : box13224_7_gram6_left.bind (run row13224Orientation.signs 6 0x316063206031613063986084) = box13224_7_gram7_run0 :=
  box13224_7_gram7_run0_eq

def box13224_7_gram7 : Tree 12 := .close 6 0x316063206031613063986084
private theorem box13224_7_gram7_checked : box13224_7_gram7.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box13224_7_gram7_run (by decide +kernel)

private def box13224_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram6_right.bind (run row13224Orientation.signs 24 0x439884a9a8946084a86484a9a894a8646032406184a96084a86464a361a3a0314031326084a94398a397a19460849173))).map Grid.toRows)
private def box13224_7_gram8_run0 : Option (Grid 12) := box13224_7_gram8_run0Rows.map Grid.ofRows
private theorem box13224_7_gram8_run0_eq : (box13224_7_gram6_right.bind (run row13224Orientation.signs 24 0x439884a9a8946084a86484a9a894a8646032406184a96084a86464a361a3a0314031326084a94398a397a19460849173)) = box13224_7_gram8_run0 := by decide +kernel

private theorem box13224_7_gram8_run : box13224_7_gram6_right.bind (run row13224Orientation.signs 24 0x439884a9a8946084a86484a9a894a8646032406184a96084a86464a361a3a0314031326084a94398a397a19460849173) = box13224_7_gram8_run0 :=
  box13224_7_gram8_run0_eq

private def box13224_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram8_run0 0 0 3 4 (68987004057597) false).map Grid.toRows)
private def box13224_7_gram8_left : Option (Grid 12) := box13224_7_gram8_leftRows.map Grid.ofRows
private theorem box13224_7_gram8_left_eq : splitChild? row13224Orientation.signs box13224_7_gram8_run0 0 0 3 4 (68987004057597) false = box13224_7_gram8_left := by decide +kernel

private def box13224_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_7_gram8_run0 0 0 3 4 (68987004057597) true).map Grid.toRows)
private def box13224_7_gram8_right : Option (Grid 12) := box13224_7_gram8_rightRows.map Grid.ofRows
private theorem box13224_7_gram8_right_eq : splitChild? row13224Orientation.signs box13224_7_gram8_run0 0 0 3 4 (68987004057597) true = box13224_7_gram8_right := by decide +kernel

private def box13224_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram8_left.bind (run row13224Orientation.signs 18 0x632121306120321021a6a263604360323260a23061302130a39463846043603240313260))).map Grid.toRows)
private def box13224_7_gram9_run0 : Option (Grid 12) := box13224_7_gram9_run0Rows.map Grid.ofRows
private theorem box13224_7_gram9_run0_eq : (box13224_7_gram8_left.bind (run row13224Orientation.signs 18 0x632121306120321021a6a263604360323260a23061302130a39463846043603240313260)) = box13224_7_gram9_run0 := by decide +kernel

private theorem box13224_7_gram9_run : box13224_7_gram8_left.bind (run row13224Orientation.signs 18 0x632121306120321021a6a263604360323260a23061302130a39463846043603240313260) = box13224_7_gram9_run0 :=
  box13224_7_gram9_run0_eq

def box13224_7_gram9 : Tree 12 := .close 18 0x632121306120321021a6a263604360323260a23061302130a39463846043603240313260
private theorem box13224_7_gram9_checked : box13224_7_gram9.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box13224_7_gram9_run (by decide +kernel)

private def box13224_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_7_gram8_right.bind (run row13224Orientation.signs 7 0x6430632060848043603240313260))).map Grid.toRows)
private def box13224_7_gram10_run0 : Option (Grid 12) := box13224_7_gram10_run0Rows.map Grid.ofRows
private theorem box13224_7_gram10_run0_eq : (box13224_7_gram8_right.bind (run row13224Orientation.signs 7 0x6430632060848043603240313260)) = box13224_7_gram10_run0 := by decide +kernel

private theorem box13224_7_gram10_run : box13224_7_gram8_right.bind (run row13224Orientation.signs 7 0x6430632060848043603240313260) = box13224_7_gram10_run0 :=
  box13224_7_gram10_run0_eq

def box13224_7_gram10 : Tree 12 := .close 7 0x6430632060848043603240313260
private theorem box13224_7_gram10_checked : box13224_7_gram10.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box13224_7_gram10_run (by decide +kernel)

def box13224_7_gram8 : Tree 12 := .split 24 0x439884a9a8946084a86484a9a894a8646032406184a96084a86464a361a3a0314031326084a94398a397a19460849173 3 4 (68987004057597) box13224_7_gram9 box13224_7_gram10
private theorem box13224_7_gram8_checked : box13224_7_gram8.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box13224_7_gram8_run box13224_7_gram8_left_eq box13224_7_gram8_right_eq box13224_7_gram9_checked box13224_7_gram10_checked

def box13224_7_gram6 : Tree 12 := .split 3 0x603232606032 3 9 (163571857746970) box13224_7_gram7 box13224_7_gram8
private theorem box13224_7_gram6_checked : box13224_7_gram6.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_7_gram6_run box13224_7_gram6_left_eq box13224_7_gram6_right_eq box13224_7_gram7_checked box13224_7_gram8_checked

def box13224_7_gram0 : Tree 12 := .split 24 0x96a496a8a89484a9a894a86484a9a894a864a06384a9a894a86484a9a89484a9a894a864403184a943a661a4a86464a3 3 9 (118922601472234) box13224_7_gram1 box13224_7_gram6
private theorem box13224_7_gram0_checked : box13224_7_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_7_start = true :=
  Tree.checkToFrom_split_eq box13224_7_gram0_run box13224_7_gram0_left_eq box13224_7_gram0_right_eq box13224_7_gram1_checked box13224_7_gram6_checked

def box13224_7 : CoherenceTree 12 := .box box13224_7_gram0

theorem box13224_7_checked : box13224_7.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13224_7_gram0)
    box13224_7_start_eq box13224_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
