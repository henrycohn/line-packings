module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11104_5_start : Option (Grid 12) := box11104_5_startRows.map Grid.ofRows
private theorem box11104_5_start_eq : (some (angleStart row11104Pattern row11104Cuts (205635062673177, 206004498580110))) = box11104_5_start := by decide +kernel

private def box11104_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9))).map Grid.toRows)
private def box11104_5_gram0_run0 : Option (Grid 12) := box11104_5_gram0_run0Rows.map Grid.ofRows
private theorem box11104_5_gram0_run0_eq : (box11104_5_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9)) = box11104_5_gram0_run0 := by decide +kernel

private theorem box11104_5_gram0_run : box11104_5_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9) = box11104_5_gram0_run0 :=
  box11104_5_gram0_run0_eq

private def box11104_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram0_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box11104_5_gram0_left : Option (Grid 12) := box11104_5_gram0_leftRows.map Grid.ofRows
private theorem box11104_5_gram0_left_eq : splitChild? row11104Orientation.signs box11104_5_gram0_run0 0 0 3 6 (112494026408898) false = box11104_5_gram0_left := by decide +kernel

private def box11104_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram0_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box11104_5_gram0_right : Option (Grid 12) := box11104_5_gram0_rightRows.map Grid.ofRows
private theorem box11104_5_gram0_right_eq : splitChild? row11104Orientation.signs box11104_5_gram0_run0 0 0 3 6 (112494026408898) true = box11104_5_gram0_right := by decide +kernel

private theorem box11104_5_gram1_run : box11104_5_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_5_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_5_gram0_left

private def box11104_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram0_left 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11104_5_gram1_left : Option (Grid 12) := box11104_5_gram1_leftRows.map Grid.ofRows
private theorem box11104_5_gram1_left_eq : splitChild? row11104Orientation.signs box11104_5_gram0_left 0 0 3 4 (101186307127954) false = box11104_5_gram1_left := by decide +kernel

private def box11104_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram0_left 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11104_5_gram1_right : Option (Grid 12) := box11104_5_gram1_rightRows.map Grid.ofRows
private theorem box11104_5_gram1_right_eq : splitChild? row11104Orientation.signs box11104_5_gram0_left 0 0 3 4 (101186307127954) true = box11104_5_gram1_right := by decide +kernel

private def box11104_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11104_5_gram2_run0 : Option (Grid 12) := box11104_5_gram2_run0Rows.map Grid.ofRows
private theorem box11104_5_gram2_run0_eq : (box11104_5_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_5_gram2_run0 := by decide +kernel

private theorem box11104_5_gram2_run : box11104_5_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_5_gram2_run0 :=
  box11104_5_gram2_run0_eq

private def box11104_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram2_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box11104_5_gram2_left : Option (Grid 12) := box11104_5_gram2_leftRows.map Grid.ofRows
private theorem box11104_5_gram2_left_eq : splitChild? row11104Orientation.signs box11104_5_gram2_run0 0 0 3 6 (65738790323292) false = box11104_5_gram2_left := by decide +kernel

private def box11104_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram2_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box11104_5_gram2_right : Option (Grid 12) := box11104_5_gram2_rightRows.map Grid.ofRows
private theorem box11104_5_gram2_right_eq : splitChild? row11104Orientation.signs box11104_5_gram2_run0 0 0 3 6 (65738790323292) true = box11104_5_gram2_right := by decide +kernel

private def box11104_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram2_left.bind (run row11104Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11104_5_gram3_run0 : Option (Grid 12) := box11104_5_gram3_run0Rows.map Grid.ofRows
private theorem box11104_5_gram3_run0_eq : (box11104_5_gram2_left.bind (run row11104Orientation.signs 1 0x6031)) = box11104_5_gram3_run0 := by decide +kernel

private theorem box11104_5_gram3_run : box11104_5_gram2_left.bind (run row11104Orientation.signs 1 0x6031) = box11104_5_gram3_run0 :=
  box11104_5_gram3_run0_eq

private def box11104_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram3_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11104_5_gram3_left : Option (Grid 12) := box11104_5_gram3_leftRows.map Grid.ofRows
private theorem box11104_5_gram3_left_eq : splitChild? row11104Orientation.signs box11104_5_gram3_run0 0 0 3 4 (60084930682820) false = box11104_5_gram3_left := by decide +kernel

private def box11104_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram3_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11104_5_gram3_right : Option (Grid 12) := box11104_5_gram3_rightRows.map Grid.ofRows
private theorem box11104_5_gram3_right_eq : splitChild? row11104Orientation.signs box11104_5_gram3_run0 0 0 3 4 (60084930682820) true = box11104_5_gram3_right := by decide +kernel

private theorem box11104_5_gram4_run : box11104_5_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_5_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_5_gram3_left

private def box11104_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram3_left 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11104_5_gram4_left : Option (Grid 12) := box11104_5_gram4_leftRows.map Grid.ofRows
private theorem box11104_5_gram4_left_eq : splitChild? row11104Orientation.signs box11104_5_gram3_left 0 0 3 6 (42361172280489) false = box11104_5_gram4_left := by decide +kernel

private def box11104_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram3_left 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11104_5_gram4_right : Option (Grid 12) := box11104_5_gram4_rightRows.map Grid.ofRows
private theorem box11104_5_gram4_right_eq : splitChild? row11104Orientation.signs box11104_5_gram3_left 0 0 3 6 (42361172280489) true = box11104_5_gram4_right := by decide +kernel

private def box11104_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram4_left.bind (run row11104Orientation.signs 17 0x21303210216321303210216321303210216332602130a3b7b3979364706360326031))).map Grid.toRows)
private def box11104_5_gram5_run0 : Option (Grid 12) := box11104_5_gram5_run0Rows.map Grid.ofRows
private theorem box11104_5_gram5_run0_eq : (box11104_5_gram4_left.bind (run row11104Orientation.signs 17 0x21303210216321303210216321303210216332602130a3b7b3979364706360326031)) = box11104_5_gram5_run0 := by decide +kernel

private theorem box11104_5_gram5_run : box11104_5_gram4_left.bind (run row11104Orientation.signs 17 0x21303210216321303210216321303210216332602130a3b7b3979364706360326031) = box11104_5_gram5_run0 :=
  box11104_5_gram5_run0_eq

private def box11104_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram5_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11104_5_gram5_left : Option (Grid 12) := box11104_5_gram5_leftRows.map Grid.ofRows
private theorem box11104_5_gram5_left_eq : splitChild? row11104Orientation.signs box11104_5_gram5_run0 0 0 3 4 (39534242460253) false = box11104_5_gram5_left := by decide +kernel

private def box11104_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram5_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11104_5_gram5_right : Option (Grid 12) := box11104_5_gram5_rightRows.map Grid.ofRows
private theorem box11104_5_gram5_right_eq : splitChild? row11104Orientation.signs box11104_5_gram5_run0 0 0 3 4 (39534242460253) true = box11104_5_gram5_right := by decide +kernel

private def box11104_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram5_left.bind (run row11104Orientation.signs 7 0x108551a454638143653263413210))).map Grid.toRows)
private def box11104_5_gram6_run0 : Option (Grid 12) := box11104_5_gram6_run0Rows.map Grid.ofRows
private theorem box11104_5_gram6_run0_eq : (box11104_5_gram5_left.bind (run row11104Orientation.signs 7 0x108551a454638143653263413210)) = box11104_5_gram6_run0 := by decide +kernel

private theorem box11104_5_gram6_run : box11104_5_gram5_left.bind (run row11104Orientation.signs 7 0x108551a454638143653263413210) = box11104_5_gram6_run0 :=
  box11104_5_gram6_run0_eq

def box11104_5_gram6 : Tree 12 := .close 7 0x108551a454638143653263413210
private theorem box11104_5_gram6_checked : box11104_5_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram6_run (by decide +kernel)

private def box11104_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram5_right.bind (run row11104Orientation.signs 14 0xa764a653653232407430a3b7b397a36493644263a6536532a3414031))).map Grid.toRows)
private def box11104_5_gram7_run0 : Option (Grid 12) := box11104_5_gram7_run0Rows.map Grid.ofRows
private theorem box11104_5_gram7_run0_eq : (box11104_5_gram5_right.bind (run row11104Orientation.signs 14 0xa764a653653232407430a3b7b397a36493644263a6536532a3414031)) = box11104_5_gram7_run0 := by decide +kernel

private theorem box11104_5_gram7_run : box11104_5_gram5_right.bind (run row11104Orientation.signs 14 0xa764a653653232407430a3b7b397a36493644263a6536532a3414031) = box11104_5_gram7_run0 :=
  box11104_5_gram7_run0_eq

def box11104_5_gram7 : Tree 12 := .close 14 0xa764a653653232407430a3b7b397a36493644263a6536532a3414031
private theorem box11104_5_gram7_checked : box11104_5_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram7_run (by decide +kernel)

def box11104_5_gram5 : Tree 12 := .split 17 0x21303210216321303210216321303210216332602130a3b7b3979364706360326031 3 4 (39534242460253) box11104_5_gram6 box11104_5_gram7
private theorem box11104_5_gram5_checked : box11104_5_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram5_run box11104_5_gram5_left_eq box11104_5_gram5_right_eq box11104_5_gram6_checked box11104_5_gram7_checked

private def box11104_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram4_right.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_5_gram8_run0 : Option (Grid 12) := box11104_5_gram8_run0Rows.map Grid.ofRows
private theorem box11104_5_gram8_run0_eq : (box11104_5_gram4_right.bind (run row11104Orientation.signs 1 0x9364)) = box11104_5_gram8_run0 := by decide +kernel

private theorem box11104_5_gram8_run : box11104_5_gram4_right.bind (run row11104Orientation.signs 1 0x9364) = box11104_5_gram8_run0 :=
  box11104_5_gram8_run0_eq

private def box11104_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram8_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11104_5_gram8_left : Option (Grid 12) := box11104_5_gram8_leftRows.map Grid.ofRows
private theorem box11104_5_gram8_left_eq : splitChild? row11104Orientation.signs box11104_5_gram8_run0 0 0 3 4 (39534242460253) false = box11104_5_gram8_left := by decide +kernel

private def box11104_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram8_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11104_5_gram8_right : Option (Grid 12) := box11104_5_gram8_rightRows.map Grid.ofRows
private theorem box11104_5_gram8_right_eq : splitChild? row11104Orientation.signs box11104_5_gram8_run0 0 0 3 4 (39534242460253) true = box11104_5_gram8_right := by decide +kernel

private def box11104_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram8_left.bind (run row11104Orientation.signs 12 0x75626532b483726360313260b39754836543614360434031))).map Grid.toRows)
private def box11104_5_gram9_run0 : Option (Grid 12) := box11104_5_gram9_run0Rows.map Grid.ofRows
private theorem box11104_5_gram9_run0_eq : (box11104_5_gram8_left.bind (run row11104Orientation.signs 12 0x75626532b483726360313260b39754836543614360434031)) = box11104_5_gram9_run0 := by decide +kernel

private theorem box11104_5_gram9_run : box11104_5_gram8_left.bind (run row11104Orientation.signs 12 0x75626532b483726360313260b39754836543614360434031) = box11104_5_gram9_run0 :=
  box11104_5_gram9_run0_eq

private def box11104_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram9_run0 0 0 3 6 (54049981301890) false).map Grid.toRows)
private def box11104_5_gram9_left : Option (Grid 12) := box11104_5_gram9_leftRows.map Grid.ofRows
private theorem box11104_5_gram9_left_eq : splitChild? row11104Orientation.signs box11104_5_gram9_run0 0 0 3 6 (54049981301890) false = box11104_5_gram9_left := by decide +kernel

private def box11104_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram9_run0 0 0 3 6 (54049981301890) true).map Grid.toRows)
private def box11104_5_gram9_right : Option (Grid 12) := box11104_5_gram9_rightRows.map Grid.ofRows
private theorem box11104_5_gram9_right_eq : splitChild? row11104Orientation.signs box11104_5_gram9_run0 0 0 3 6 (54049981301890) true = box11104_5_gram9_right := by decide +kernel

private def box11104_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram9_left.bind (run row11104Orientation.signs 26 0x21a5217575a451a4a274a764a1547463546372632163a6536532756132407430a3b7a39493644263516370634063653260313260))).map Grid.toRows)
private def box11104_5_gram10_run0 : Option (Grid 12) := box11104_5_gram10_run0Rows.map Grid.ofRows
private theorem box11104_5_gram10_run0_eq : (box11104_5_gram9_left.bind (run row11104Orientation.signs 26 0x21a5217575a451a4a274a764a1547463546372632163a6536532756132407430a3b7a39493644263516370634063653260313260)) = box11104_5_gram10_run0 := by decide +kernel

private theorem box11104_5_gram10_run : box11104_5_gram9_left.bind (run row11104Orientation.signs 26 0x21a5217575a451a4a274a764a1547463546372632163a6536532756132407430a3b7a39493644263516370634063653260313260) = box11104_5_gram10_run0 :=
  box11104_5_gram10_run0_eq

def box11104_5_gram10 : Tree 12 := .close 26 0x21a5217575a451a4a274a764a1547463546372632163a6536532756132407430a3b7a39493644263516370634063653260313260
private theorem box11104_5_gram10_checked : box11104_5_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram10_run (by decide +kernel)

private def box11104_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram9_right.bind (run row11104Orientation.signs 32 0x654343526532324054bab4a7b597537675a4a7647563746354634263406395436532756160313240743093645463426371635163706340636143653260313260))).map Grid.toRows)
private def box11104_5_gram11_run0 : Option (Grid 12) := box11104_5_gram11_run0Rows.map Grid.ofRows
private theorem box11104_5_gram11_run0_eq : (box11104_5_gram9_right.bind (run row11104Orientation.signs 32 0x654343526532324054bab4a7b597537675a4a7647563746354634263406395436532756160313240743093645463426371635163706340636143653260313260)) = box11104_5_gram11_run0 := by decide +kernel

private theorem box11104_5_gram11_run : box11104_5_gram9_right.bind (run row11104Orientation.signs 32 0x654343526532324054bab4a7b597537675a4a7647563746354634263406395436532756160313240743093645463426371635163706340636143653260313260) = box11104_5_gram11_run0 :=
  box11104_5_gram11_run0_eq

def box11104_5_gram11 : Tree 12 := .close 32 0x654343526532324054bab4a7b597537675a4a7647563746354634263406395436532756160313240743093645463426371635163706340636143653260313260
private theorem box11104_5_gram11_checked : box11104_5_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram11_run (by decide +kernel)

def box11104_5_gram9 : Tree 12 := .split 12 0x75626532b483726360313260b39754836543614360434031 3 6 (54049981301890) box11104_5_gram10 box11104_5_gram11
private theorem box11104_5_gram9_checked : box11104_5_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram9_run box11104_5_gram9_left_eq box11104_5_gram9_right_eq box11104_5_gram10_checked box11104_5_gram11_checked

private def box11104_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram8_right.bind (run row11104Orientation.signs 22 0x32a5a365a674a274a764a36474637263a653a253a2436532a34032407430a09770639043a341a04190414031))).map Grid.toRows)
private def box11104_5_gram12_run0 : Option (Grid 12) := box11104_5_gram12_run0Rows.map Grid.ofRows
private theorem box11104_5_gram12_run0_eq : (box11104_5_gram8_right.bind (run row11104Orientation.signs 22 0x32a5a365a674a274a764a36474637263a653a253a2436532a34032407430a09770639043a341a04190414031)) = box11104_5_gram12_run0 := by decide +kernel

private theorem box11104_5_gram12_run : box11104_5_gram8_right.bind (run row11104Orientation.signs 22 0x32a5a365a674a274a764a36474637263a653a253a2436532a34032407430a09770639043a341a04190414031) = box11104_5_gram12_run0 :=
  box11104_5_gram12_run0_eq

def box11104_5_gram12 : Tree 12 := .close 22 0x32a5a365a674a274a764a36474637263a653a253a2436532a34032407430a09770639043a341a04190414031
private theorem box11104_5_gram12_checked : box11104_5_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram12_run (by decide +kernel)

def box11104_5_gram8 : Tree 12 := .split 1 0x9364 3 4 (39534242460253) box11104_5_gram9 box11104_5_gram12
private theorem box11104_5_gram8_checked : box11104_5_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_5_gram8_run box11104_5_gram8_left_eq box11104_5_gram8_right_eq box11104_5_gram9_checked box11104_5_gram12_checked

def box11104_5_gram4 : Tree 12 := .split 0 0x0 3 6 (42361172280489) box11104_5_gram5 box11104_5_gram8
private theorem box11104_5_gram4_checked : box11104_5_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram4_run box11104_5_gram4_left_eq box11104_5_gram4_right_eq box11104_5_gram5_checked box11104_5_gram8_checked

private def box11104_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram3_right.bind (run row11104Orientation.signs 32 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9a3b792a7a2539062a342a042a721a253a342a142a253a342a253a34292a7a25372612130a2657263a6532143653260323240a3b7b3979364a341a04190414031))).map Grid.toRows)
private def box11104_5_gram13_run0 : Option (Grid 12) := box11104_5_gram13_run0Rows.map Grid.ofRows
private theorem box11104_5_gram13_run0_eq : (box11104_5_gram3_right.bind (run row11104Orientation.signs 32 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9a3b792a7a2539062a342a042a721a253a342a142a253a342a253a34292a7a25372612130a2657263a6532143653260323240a3b7b3979364a341a04190414031)) = box11104_5_gram13_run0 := by decide +kernel

private def box11104_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram13_run0.bind (run row11104Orientation.signs 32 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9))).map Grid.toRows)
private def box11104_5_gram13_run32 : Option (Grid 12) := box11104_5_gram13_run32Rows.map Grid.ofRows
private theorem box11104_5_gram13_run32_eq : (box11104_5_gram13_run0.bind (run row11104Orientation.signs 32 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9)) = box11104_5_gram13_run32 := by decide +kernel

private def box11104_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram13_run32.bind (run row11104Orientation.signs 8 0x70a921a7a17672a4a674a764a073a653))).map Grid.toRows)
private def box11104_5_gram13_run64 : Option (Grid 12) := box11104_5_gram13_run64Rows.map Grid.ofRows
private theorem box11104_5_gram13_run64_eq : (box11104_5_gram13_run32.bind (run row11104Orientation.signs 8 0x70a921a7a17672a4a674a764a073a653)) = box11104_5_gram13_run64 := by decide +kernel

private theorem box11104_5_gram13_run : box11104_5_gram3_right.bind (run row11104Orientation.signs 72 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9a3b792a7a2539062a342a042a721a253a342a142a253a342a253a34292a7a25372612130a2657263a6532143653260323240a3b7b3979364a341a04190414031) = box11104_5_gram13_run64 :=
  run_from_eq row11104Orientation.signs 32 40 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9a3b792a7a2539062a342a042a721a253a342a142a253a342a253a34292a7a25372612130a2657263a6532143653260323240a3b7b3979364a341a04190414031 box11104_5_gram13_run0_eq (run_from_eq row11104Orientation.signs 32 8 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9 box11104_5_gram13_run32_eq (box11104_5_gram13_run64_eq))

private def box11104_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram13_run64 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11104_5_gram13_left : Option (Grid 12) := box11104_5_gram13_leftRows.map Grid.ofRows
private theorem box11104_5_gram13_left_eq : splitChild? row11104Orientation.signs box11104_5_gram13_run64 0 0 3 6 (42361172280489) false = box11104_5_gram13_left := by decide +kernel

private def box11104_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram13_run64 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11104_5_gram13_right : Option (Grid 12) := box11104_5_gram13_rightRows.map Grid.ofRows
private theorem box11104_5_gram13_right_eq : splitChild? row11104Orientation.signs box11104_5_gram13_run64 0 0 3 6 (42361172280489) true = box11104_5_gram13_right := by decide +kernel

private def box11104_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram13_left.bind (run row11104Orientation.signs 3 0x726172a0a240))).map Grid.toRows)
private def box11104_5_gram14_run0 : Option (Grid 12) := box11104_5_gram14_run0Rows.map Grid.ofRows
private theorem box11104_5_gram14_run0_eq : (box11104_5_gram13_left.bind (run row11104Orientation.signs 3 0x726172a0a240)) = box11104_5_gram14_run0 := by decide +kernel

private theorem box11104_5_gram14_run : box11104_5_gram13_left.bind (run row11104Orientation.signs 3 0x726172a0a240) = box11104_5_gram14_run0 :=
  box11104_5_gram14_run0_eq

def box11104_5_gram14 : Tree 12 := .close 3 0x726172a0a240
private theorem box11104_5_gram14_checked : box11104_5_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram14_run (by decide +kernel)

private def box11104_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram13_right.bind (run row11104Orientation.signs 3 0x726172a0a240))).map Grid.toRows)
private def box11104_5_gram15_run0 : Option (Grid 12) := box11104_5_gram15_run0Rows.map Grid.ofRows
private theorem box11104_5_gram15_run0_eq : (box11104_5_gram13_right.bind (run row11104Orientation.signs 3 0x726172a0a240)) = box11104_5_gram15_run0 := by decide +kernel

private theorem box11104_5_gram15_run : box11104_5_gram13_right.bind (run row11104Orientation.signs 3 0x726172a0a240) = box11104_5_gram15_run0 :=
  box11104_5_gram15_run0_eq

def box11104_5_gram15 : Tree 12 := .close 3 0x726172a0a240
private theorem box11104_5_gram15_checked : box11104_5_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram15_run (by decide +kernel)

def box11104_5_gram13 : Tree 12 := .split 72 0x70a921a7a17672a4a674a764a073a653a253a142a04274a0a2407430a72070a9a3b772a3a073a2539062a042a732a3b792a772a3a253a342a721a253a342a142a340a097a073a2539062a34272a970a9a3b792a7a2539062a342a042a721a253a342a142a253a342a253a34292a7a25372612130a2657263a6532143653260323240a3b7b3979364a341a04190414031 3 6 (42361172280489) box11104_5_gram14 box11104_5_gram15
private theorem box11104_5_gram13_checked : box11104_5_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_5_gram13_run box11104_5_gram13_left_eq box11104_5_gram13_right_eq box11104_5_gram14_checked box11104_5_gram15_checked

def box11104_5_gram3 : Tree 12 := .split 1 0x6031 3 4 (60084930682820) box11104_5_gram4 box11104_5_gram13
private theorem box11104_5_gram3_checked : box11104_5_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram3_run box11104_5_gram3_left_eq box11104_5_gram3_right_eq box11104_5_gram4_checked box11104_5_gram13_checked

private theorem box11104_5_gram16_run : box11104_5_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_5_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_5_gram2_right

private def box11104_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram2_right 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11104_5_gram16_left : Option (Grid 12) := box11104_5_gram16_leftRows.map Grid.ofRows
private theorem box11104_5_gram16_left_eq : splitChild? row11104Orientation.signs box11104_5_gram2_right 0 0 3 4 (60084930682820) false = box11104_5_gram16_left := by decide +kernel

private def box11104_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram2_right 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11104_5_gram16_right : Option (Grid 12) := box11104_5_gram16_rightRows.map Grid.ofRows
private theorem box11104_5_gram16_right_eq : splitChild? row11104Orientation.signs box11104_5_gram2_right 0 0 3 4 (60084930682820) true = box11104_5_gram16_right := by decide +kernel

private def box11104_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram16_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_5_gram17_run0 : Option (Grid 12) := box11104_5_gram17_run0Rows.map Grid.ofRows
private theorem box11104_5_gram17_run0_eq : (box11104_5_gram16_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_5_gram17_run0 := by decide +kernel

private theorem box11104_5_gram17_run : box11104_5_gram16_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_5_gram17_run0 :=
  box11104_5_gram17_run0_eq

private def box11104_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram17_run0 0 0 3 6 (89116408366095) false).map Grid.toRows)
private def box11104_5_gram17_left : Option (Grid 12) := box11104_5_gram17_leftRows.map Grid.ofRows
private theorem box11104_5_gram17_left_eq : splitChild? row11104Orientation.signs box11104_5_gram17_run0 0 0 3 6 (89116408366095) false = box11104_5_gram17_left := by decide +kernel

private def box11104_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram17_run0 0 0 3 6 (89116408366095) true).map Grid.toRows)
private def box11104_5_gram17_right : Option (Grid 12) := box11104_5_gram17_rightRows.map Grid.ofRows
private theorem box11104_5_gram17_right_eq : splitChild? row11104Orientation.signs box11104_5_gram17_run0 0 0 3 6 (89116408366095) true = box11104_5_gram17_right := by decide +kernel

private theorem box11104_5_gram18_run : box11104_5_gram17_left.bind (run row11104Orientation.signs 0 0x0) = box11104_5_gram17_left :=
  run_from_zero row11104Orientation.signs 0 box11104_5_gram17_left

private def box11104_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram17_left 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11104_5_gram18_left : Option (Grid 12) := box11104_5_gram18_leftRows.map Grid.ofRows
private theorem box11104_5_gram18_left_eq : splitChild? row11104Orientation.signs box11104_5_gram17_left 0 0 3 4 (39534242460253) false = box11104_5_gram18_left := by decide +kernel

private def box11104_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram17_left 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11104_5_gram18_right : Option (Grid 12) := box11104_5_gram18_rightRows.map Grid.ofRows
private theorem box11104_5_gram18_right_eq : splitChild? row11104Orientation.signs box11104_5_gram17_left 0 0 3 4 (39534242460253) true = box11104_5_gram18_right := by decide +kernel

private def box11104_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram18_left.bind (run row11104Orientation.signs 7 0x75627263653232406543a3414031))).map Grid.toRows)
private def box11104_5_gram19_run0 : Option (Grid 12) := box11104_5_gram19_run0Rows.map Grid.ofRows
private theorem box11104_5_gram19_run0_eq : (box11104_5_gram18_left.bind (run row11104Orientation.signs 7 0x75627263653232406543a3414031)) = box11104_5_gram19_run0 := by decide +kernel

private theorem box11104_5_gram19_run : box11104_5_gram18_left.bind (run row11104Orientation.signs 7 0x75627263653232406543a3414031) = box11104_5_gram19_run0 :=
  box11104_5_gram19_run0_eq

private def box11104_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram19_run0 0 0 3 6 (77427599344693) false).map Grid.toRows)
private def box11104_5_gram19_left : Option (Grid 12) := box11104_5_gram19_leftRows.map Grid.ofRows
private theorem box11104_5_gram19_left_eq : splitChild? row11104Orientation.signs box11104_5_gram19_run0 0 0 3 6 (77427599344693) false = box11104_5_gram19_left := by decide +kernel

private def box11104_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram19_run0 0 0 3 6 (77427599344693) true).map Grid.toRows)
private def box11104_5_gram19_right : Option (Grid 12) := box11104_5_gram19_rightRows.map Grid.ofRows
private theorem box11104_5_gram19_right_eq : splitChild? row11104Orientation.signs box11104_5_gram19_run0 0 0 3 6 (77427599344693) true = box11104_5_gram19_right := by decide +kernel

private def box11104_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram19_left.bind (run row11104Orientation.signs 16 0x42a55463a24365323260a376a674a76474634263603174307063614360436031))).map Grid.toRows)
private def box11104_5_gram20_run0 : Option (Grid 12) := box11104_5_gram20_run0Rows.map Grid.ofRows
private theorem box11104_5_gram20_run0_eq : (box11104_5_gram19_left.bind (run row11104Orientation.signs 16 0x42a55463a24365323260a376a674a76474634263603174307063614360436031)) = box11104_5_gram20_run0 := by decide +kernel

private theorem box11104_5_gram20_run : box11104_5_gram19_left.bind (run row11104Orientation.signs 16 0x42a55463a24365323260a376a674a76474634263603174307063614360436031) = box11104_5_gram20_run0 :=
  box11104_5_gram20_run0_eq

def box11104_5_gram20 : Tree 12 := .close 16 0x42a55463a24365323260a376a674a76474634263603174307063614360436031
private theorem box11104_5_gram20_checked : box11104_5_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram20_run (by decide +kernel)

private def box11104_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram19_right.bind (run row11104Orientation.signs 32 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573a7637563a643a2436532a361a37675a4a164a254325454a3a643a361a376a1767163a643a3766194a674a7647463914375617430936471635163706365326031))).map Grid.toRows)
private def box11104_5_gram21_run0 : Option (Grid 12) := box11104_5_gram21_run0Rows.map Grid.ofRows
private theorem box11104_5_gram21_run0_eq : (box11104_5_gram19_right.bind (run row11104Orientation.signs 32 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573a7637563a643a2436532a361a37675a4a164a254325454a3a643a361a376a1767163a643a3766194a674a7647463914375617430936471635163706365326031)) = box11104_5_gram21_run0 := by decide +kernel

private def box11104_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram21_run0.bind (run row11104Orientation.signs 16 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573))).map Grid.toRows)
private def box11104_5_gram21_run32 : Option (Grid 12) := box11104_5_gram21_run32Rows.map Grid.ofRows
private theorem box11104_5_gram21_run32_eq : (box11104_5_gram21_run0.bind (run row11104Orientation.signs 16 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573)) = box11104_5_gram21_run32 := by decide +kernel

private theorem box11104_5_gram21_run : box11104_5_gram19_right.bind (run row11104Orientation.signs 48 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573a7637563a643a2436532a361a37675a4a164a254325454a3a643a361a376a1767163a643a3766194a674a7647463914375617430936471635163706365326031) = box11104_5_gram21_run32 :=
  run_from_eq row11104Orientation.signs 32 16 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573a7637563a643a2436532a361a37675a4a164a254325454a3a643a361a376a1767163a643a3766194a674a7647463914375617430936471635163706365326031 box11104_5_gram21_run0_eq (box11104_5_gram21_run32_eq)

def box11104_5_gram21 : Tree 12 := .close 48 0x51a4a164a1545463a64351625142653232612130a376327672a575a454a36573a7637563a643a2436532a361a37675a4a164a254325454a3a643a361a376a1767163a643a3766194a674a7647463914375617430936471635163706365326031
private theorem box11104_5_gram21_checked : box11104_5_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram21_run (by decide +kernel)

def box11104_5_gram19 : Tree 12 := .split 7 0x75627263653232406543a3414031 3 6 (77427599344693) box11104_5_gram20 box11104_5_gram21
private theorem box11104_5_gram19_checked : box11104_5_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram19_run box11104_5_gram19_left_eq box11104_5_gram19_right_eq box11104_5_gram20_checked box11104_5_gram21_checked

private def box11104_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram18_right.bind (run row11104Orientation.signs 17 0x75a4a76475637463a653756265325432324074305463726370636043a34140313240))).map Grid.toRows)
private def box11104_5_gram22_run0 : Option (Grid 12) := box11104_5_gram22_run0Rows.map Grid.ofRows
private theorem box11104_5_gram22_run0_eq : (box11104_5_gram18_right.bind (run row11104Orientation.signs 17 0x75a4a76475637463a653756265325432324074305463726370636043a34140313240)) = box11104_5_gram22_run0 := by decide +kernel

private theorem box11104_5_gram22_run : box11104_5_gram18_right.bind (run row11104Orientation.signs 17 0x75a4a76475637463a653756265325432324074305463726370636043a34140313240) = box11104_5_gram22_run0 :=
  box11104_5_gram22_run0_eq

def box11104_5_gram22 : Tree 12 := .close 17 0x75a4a76475637463a653756265325432324074305463726370636043a34140313240
private theorem box11104_5_gram22_checked : box11104_5_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram22_run (by decide +kernel)

def box11104_5_gram18 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11104_5_gram19 box11104_5_gram22
private theorem box11104_5_gram18_checked : box11104_5_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram18_run box11104_5_gram18_left_eq box11104_5_gram18_right_eq box11104_5_gram19_checked box11104_5_gram22_checked

private def box11104_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram17_right.bind (run row11104Orientation.signs 2 0x54636031))).map Grid.toRows)
private def box11104_5_gram23_run0 : Option (Grid 12) := box11104_5_gram23_run0Rows.map Grid.ofRows
private theorem box11104_5_gram23_run0_eq : (box11104_5_gram17_right.bind (run row11104Orientation.signs 2 0x54636031)) = box11104_5_gram23_run0 := by decide +kernel

private theorem box11104_5_gram23_run : box11104_5_gram17_right.bind (run row11104Orientation.signs 2 0x54636031) = box11104_5_gram23_run0 :=
  box11104_5_gram23_run0_eq

private def box11104_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram23_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11104_5_gram23_left : Option (Grid 12) := box11104_5_gram23_leftRows.map Grid.ofRows
private theorem box11104_5_gram23_left_eq : splitChild? row11104Orientation.signs box11104_5_gram23_run0 0 0 3 4 (39534242460253) false = box11104_5_gram23_left := by decide +kernel

private def box11104_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram23_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11104_5_gram23_right : Option (Grid 12) := box11104_5_gram23_rightRows.map Grid.ofRows
private theorem box11104_5_gram23_right_eq : splitChild? row11104Orientation.signs box11104_5_gram23_run0 0 0 3 4 (39534242460253) true = box11104_5_gram23_right := by decide +kernel

private def box11104_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram23_left.bind (run row11104Orientation.signs 23 0xa376a643a376a643a376a643a376a643a376a643a376a643a376a6747463743272633240b39893646543a3414031))).map Grid.toRows)
private def box11104_5_gram24_run0 : Option (Grid 12) := box11104_5_gram24_run0Rows.map Grid.ofRows
private theorem box11104_5_gram24_run0_eq : (box11104_5_gram23_left.bind (run row11104Orientation.signs 23 0xa376a643a376a643a376a643a376a643a376a643a376a643a376a6747463743272633240b39893646543a3414031)) = box11104_5_gram24_run0 := by decide +kernel

private theorem box11104_5_gram24_run : box11104_5_gram23_left.bind (run row11104Orientation.signs 23 0xa376a643a376a643a376a643a376a643a376a643a376a643a376a6747463743272633240b39893646543a3414031) = box11104_5_gram24_run0 :=
  box11104_5_gram24_run0_eq

private def box11104_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram24_run0 0 0 3 6 (100805217387496) false).map Grid.toRows)
private def box11104_5_gram24_left : Option (Grid 12) := box11104_5_gram24_leftRows.map Grid.ofRows
private theorem box11104_5_gram24_left_eq : splitChild? row11104Orientation.signs box11104_5_gram24_run0 0 0 3 6 (100805217387496) false = box11104_5_gram24_left := by decide +kernel

private def box11104_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram24_run0 0 0 3 6 (100805217387496) true).map Grid.toRows)
private def box11104_5_gram24_right : Option (Grid 12) := box11104_5_gram24_rightRows.map Grid.ofRows
private theorem box11104_5_gram24_right_eq : splitChild? row11104Orientation.signs box11104_5_gram24_run0 0 0 3 6 (100805217387496) true = box11104_5_gram24_right := by decide +kernel

private def box11104_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram24_left.bind (run row11104Orientation.signs 32 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4a25454a36573a7637563a643a2435043a361a37675a4a16454a37163a643a3616031a3766194a164a6439143b5a8a376a7649364b6737463a843a64375626532))).map Grid.toRows)
private def box11104_5_gram25_run0 : Option (Grid 12) := box11104_5_gram25_run0Rows.map Grid.ofRows
private theorem box11104_5_gram25_run0_eq : (box11104_5_gram24_left.bind (run row11104Orientation.signs 32 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4a25454a36573a7637563a643a2435043a361a37675a4a16454a37163a643a3616031a3766194a164a6439143b5a8a376a7649364b6737463a843a64375626532)) = box11104_5_gram25_run0 := by decide +kernel

private def box11104_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram25_run0.bind (run row11104Orientation.signs 32 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4))).map Grid.toRows)
private def box11104_5_gram25_run32 : Option (Grid 12) := box11104_5_gram25_run32Rows.map Grid.ofRows
private theorem box11104_5_gram25_run32_eq : (box11104_5_gram25_run0.bind (run row11104Orientation.signs 32 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4)) = box11104_5_gram25_run32 := by decide +kernel

private def box11104_5_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram25_run32.bind (run row11104Orientation.signs 30 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063))).map Grid.toRows)
private def box11104_5_gram25_run64 : Option (Grid 12) := box11104_5_gram25_run64Rows.map Grid.ofRows
private theorem box11104_5_gram25_run64_eq : (box11104_5_gram25_run32.bind (run row11104Orientation.signs 30 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063)) = box11104_5_gram25_run64 := by decide +kernel

private theorem box11104_5_gram25_run : box11104_5_gram24_left.bind (run row11104Orientation.signs 94 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4a25454a36573a7637563a643a2435043a361a37675a4a16454a37163a643a3616031a3766194a164a6439143b5a8a376a7649364b6737463a843a64375626532) = box11104_5_gram25_run64 :=
  run_from_eq row11104Orientation.signs 32 62 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4a25454a36573a7637563a643a2435043a361a37675a4a16454a37163a643a3616031a3766194a164a6439143b5a8a376a7649364b6737463a843a64375626532 box11104_5_gram25_run0_eq (run_from_eq row11104Orientation.signs 32 30 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4 box11104_5_gram25_run32_eq (box11104_5_gram25_run64_eq))

def box11104_5_gram25 : Tree 12 := .close 94 0xa6b3b6a3b683b653b372a3617261725165215170326061302130b297b386b376b2763276b6a5b2a575a4a254a15454a3b57375637263716351637063a643a24350626052a3617251924160316521517021703260613072a575a4a16454a36573a76372635163706350435062605250426532a361a376327672a575a4a25454a36573a7637563a643a2435043a361a37675a4a16454a37163a643a3616031a3766194a164a6439143b5a8a376a7649364b6737463a843a64375626532
private theorem box11104_5_gram25_checked : box11104_5_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram25_run (by decide +kernel)

private def box11104_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram24_right.bind (run row11104Orientation.signs 32 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254a763a643a24354bab4a7a376b483b5736573a7637563a64392439043756265329031b5a8b398a37675a4936454a3b0737463726371637063a843a64365436031))).map Grid.toRows)
private def box11104_5_gram26_run0 : Option (Grid 12) := box11104_5_gram26_run0Rows.map Grid.ofRows
private theorem box11104_5_gram26_run0_eq : (box11104_5_gram24_right.bind (run row11104Orientation.signs 32 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254a763a643a24354bab4a7a376b483b5736573a7637563a64392439043756265329031b5a8b398a37675a4936454a3b0737463726371637063a843a64365436031)) = box11104_5_gram26_run0 := by decide +kernel

private def box11104_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram26_run0.bind (run row11104Orientation.signs 32 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254))).map Grid.toRows)
private def box11104_5_gram26_run32 : Option (Grid 12) := box11104_5_gram26_run32Rows.map Grid.ofRows
private theorem box11104_5_gram26_run32_eq : (box11104_5_gram26_run0.bind (run row11104Orientation.signs 32 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254)) = box11104_5_gram26_run32 := by decide +kernel

private def box11104_5_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram26_run32.bind (run row11104Orientation.signs 20 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba71635163))).map Grid.toRows)
private def box11104_5_gram26_run64 : Option (Grid 12) := box11104_5_gram26_run64Rows.map Grid.ofRows
private theorem box11104_5_gram26_run64_eq : (box11104_5_gram26_run32.bind (run row11104Orientation.signs 20 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba71635163)) = box11104_5_gram26_run64 := by decide +kernel

private theorem box11104_5_gram26_run : box11104_5_gram24_right.bind (run row11104Orientation.signs 84 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254a763a643a24354bab4a7a376b483b5736573a7637563a64392439043756265329031b5a8b398a37675a4936454a3b0737463726371637063a843a64365436031) = box11104_5_gram26_run64 :=
  run_from_eq row11104Orientation.signs 32 52 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254a763a643a24354bab4a7a376b483b5736573a7637563a64392439043756265329031b5a8b398a37675a4936454a3b0737463726371637063a843a64365436031 box11104_5_gram26_run0_eq (run_from_eq row11104Orientation.signs 32 20 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254 box11104_5_gram26_run32_eq (box11104_5_gram26_run64_eq))

def box11104_5_gram26 : Tree 12 := .close 84 0x504350724072756253627062705265717261725160316521517021706130321075ba54ba716351637063506260527261725160316521a79051702170b4506130b0a9b097a097a07672a565735163b063706390625062605275a465735043506254bab4a775a4a254a763a643a24354bab4a7a376b483b5736573a7637563a64392439043756265329031b5a8b398a37675a4936454a3b0737463726371637063a843a64365436031
private theorem box11104_5_gram26_checked : box11104_5_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram26_run (by decide +kernel)

def box11104_5_gram24 : Tree 12 := .split 23 0xa376a643a376a643a376a643a376a643a376a643a376a643a376a6747463743272633240b39893646543a3414031 3 6 (100805217387496) box11104_5_gram25 box11104_5_gram26
private theorem box11104_5_gram24_checked : box11104_5_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram24_run box11104_5_gram24_left_eq box11104_5_gram24_right_eq box11104_5_gram25_checked box11104_5_gram26_checked

private def box11104_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram23_right.bind (run row11104Orientation.signs 23 0x75a4a76475637463a6537562653274325432a341a34032407430a09754637263706365439043a041904140313240))).map Grid.toRows)
private def box11104_5_gram27_run0 : Option (Grid 12) := box11104_5_gram27_run0Rows.map Grid.ofRows
private theorem box11104_5_gram27_run0_eq : (box11104_5_gram23_right.bind (run row11104Orientation.signs 23 0x75a4a76475637463a6537562653274325432a341a34032407430a09754637263706365439043a041904140313240)) = box11104_5_gram27_run0 := by decide +kernel

private theorem box11104_5_gram27_run : box11104_5_gram23_right.bind (run row11104Orientation.signs 23 0x75a4a76475637463a6537562653274325432a341a34032407430a09754637263706365439043a041904140313240) = box11104_5_gram27_run0 :=
  box11104_5_gram27_run0_eq

def box11104_5_gram27 : Tree 12 := .close 23 0x75a4a76475637463a6537562653274325432a341a34032407430a09754637263706365439043a041904140313240
private theorem box11104_5_gram27_checked : box11104_5_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram27_run (by decide +kernel)

def box11104_5_gram23 : Tree 12 := .split 2 0x54636031 3 4 (39534242460253) box11104_5_gram24 box11104_5_gram27
private theorem box11104_5_gram23_checked : box11104_5_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box11104_5_gram23_run box11104_5_gram23_left_eq box11104_5_gram23_right_eq box11104_5_gram24_checked box11104_5_gram27_checked

def box11104_5_gram17 : Tree 12 := .split 1 0x4031 3 6 (89116408366095) box11104_5_gram18 box11104_5_gram23
private theorem box11104_5_gram17_checked : box11104_5_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram17_run box11104_5_gram17_left_eq box11104_5_gram17_right_eq box11104_5_gram18_checked box11104_5_gram23_checked

private def box11104_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram16_right.bind (run row11104Orientation.signs 22 0xa253a243a372a342a732a253a340a09790629264a25472634263924354326032324093645463a341a0414031))).map Grid.toRows)
private def box11104_5_gram28_run0 : Option (Grid 12) := box11104_5_gram28_run0Rows.map Grid.ofRows
private theorem box11104_5_gram28_run0_eq : (box11104_5_gram16_right.bind (run row11104Orientation.signs 22 0xa253a243a372a342a732a253a340a09790629264a25472634263924354326032324093645463a341a0414031)) = box11104_5_gram28_run0 := by decide +kernel

private theorem box11104_5_gram28_run : box11104_5_gram16_right.bind (run row11104Orientation.signs 22 0xa253a243a372a342a732a253a340a09790629264a25472634263924354326032324093645463a341a0414031) = box11104_5_gram28_run0 :=
  box11104_5_gram28_run0_eq

def box11104_5_gram28 : Tree 12 := .close 22 0xa253a243a372a342a732a253a340a09790629264a25472634263924354326032324093645463a341a0414031
private theorem box11104_5_gram28_checked : box11104_5_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram28_run (by decide +kernel)

def box11104_5_gram16 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11104_5_gram17 box11104_5_gram28
private theorem box11104_5_gram16_checked : box11104_5_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_5_gram16_run box11104_5_gram16_left_eq box11104_5_gram16_right_eq box11104_5_gram17_checked box11104_5_gram28_checked

def box11104_5_gram2 : Tree 12 := .split 1 0x3210 3 6 (65738790323292) box11104_5_gram3 box11104_5_gram16
private theorem box11104_5_gram2_checked : box11104_5_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram2_run box11104_5_gram2_left_eq box11104_5_gram2_right_eq box11104_5_gram3_checked box11104_5_gram16_checked

private def box11104_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_5_gram29_run0 : Option (Grid 12) := box11104_5_gram29_run0Rows.map Grid.ofRows
private theorem box11104_5_gram29_run0_eq : (box11104_5_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_5_gram29_run0 := by decide +kernel

private theorem box11104_5_gram29_run : box11104_5_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_5_gram29_run0 :=
  box11104_5_gram29_run0_eq

def box11104_5_gram29 : Tree 12 := .close 1 0x3041
private theorem box11104_5_gram29_checked : box11104_5_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram29_run (by decide +kernel)

def box11104_5_gram1 : Tree 12 := .split 0 0x0 3 4 (101186307127954) box11104_5_gram2 box11104_5_gram29
private theorem box11104_5_gram1_checked : box11104_5_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram1_run box11104_5_gram1_left_eq box11104_5_gram1_right_eq box11104_5_gram2_checked box11104_5_gram29_checked

private def box11104_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram0_right.bind (run row11104Orientation.signs 3 0x436565434361))).map Grid.toRows)
private def box11104_5_gram30_run0 : Option (Grid 12) := box11104_5_gram30_run0Rows.map Grid.ofRows
private theorem box11104_5_gram30_run0_eq : (box11104_5_gram0_right.bind (run row11104Orientation.signs 3 0x436565434361)) = box11104_5_gram30_run0 := by decide +kernel

private theorem box11104_5_gram30_run : box11104_5_gram0_right.bind (run row11104Orientation.signs 3 0x436565434361) = box11104_5_gram30_run0 :=
  box11104_5_gram30_run0_eq

private def box11104_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram30_run0 0 0 3 4 (70371611478352) false).map Grid.toRows)
private def box11104_5_gram30_left : Option (Grid 12) := box11104_5_gram30_leftRows.map Grid.ofRows
private theorem box11104_5_gram30_left_eq : splitChild? row11104Orientation.signs box11104_5_gram30_run0 0 0 3 4 (70371611478352) false = box11104_5_gram30_left := by decide +kernel

private def box11104_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram30_run0 0 0 3 4 (70371611478352) true).map Grid.toRows)
private def box11104_5_gram30_right : Option (Grid 12) := box11104_5_gram30_rightRows.map Grid.ofRows
private theorem box11104_5_gram30_right_eq : splitChild? row11104Orientation.signs box11104_5_gram30_run0 0 0 3 4 (70371611478352) true = box11104_5_gram30_right := by decide +kernel

private def box11104_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram30_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11104_5_gram31_run0 : Option (Grid 12) := box11104_5_gram31_run0Rows.map Grid.ofRows
private theorem box11104_5_gram31_run0_eq : (box11104_5_gram30_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_5_gram31_run0 := by decide +kernel

private theorem box11104_5_gram31_run : box11104_5_gram30_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_5_gram31_run0 :=
  box11104_5_gram31_run0_eq

private def box11104_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram31_run0 0 0 3 6 (142642347614987) false).map Grid.toRows)
private def box11104_5_gram31_left : Option (Grid 12) := box11104_5_gram31_leftRows.map Grid.ofRows
private theorem box11104_5_gram31_left_eq : splitChild? row11104Orientation.signs box11104_5_gram31_run0 0 0 3 6 (142642347614987) false = box11104_5_gram31_left := by decide +kernel

private def box11104_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram31_run0 0 0 3 6 (142642347614987) true).map Grid.toRows)
private def box11104_5_gram31_right : Option (Grid 12) := box11104_5_gram31_rightRows.map Grid.ofRows
private theorem box11104_5_gram31_right_eq : splitChild? row11104Orientation.signs box11104_5_gram31_run0 0 0 3 6 (142642347614987) true = box11104_5_gram31_right := by decide +kernel

private theorem box11104_5_gram32_run : box11104_5_gram31_left.bind (run row11104Orientation.signs 0 0x0) = box11104_5_gram31_left :=
  run_from_zero row11104Orientation.signs 0 box11104_5_gram31_left

private def box11104_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram31_left 0 0 3 4 (44677582858019) false).map Grid.toRows)
private def box11104_5_gram32_left : Option (Grid 12) := box11104_5_gram32_leftRows.map Grid.ofRows
private theorem box11104_5_gram32_left_eq : splitChild? row11104Orientation.signs box11104_5_gram31_left 0 0 3 4 (44677582858019) false = box11104_5_gram32_left := by decide +kernel

private def box11104_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram31_left 0 0 3 4 (44677582858019) true).map Grid.toRows)
private def box11104_5_gram32_right : Option (Grid 12) := box11104_5_gram32_rightRows.map Grid.ofRows
private theorem box11104_5_gram32_right_eq : splitChild? row11104Orientation.signs box11104_5_gram31_left 0 0 3 4 (44677582858019) true = box11104_5_gram32_right := by decide +kernel

private def box11104_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram32_left.bind (run row11104Orientation.signs 11 0x7562743275bab59372633240b3989364326465434031))).map Grid.toRows)
private def box11104_5_gram33_run0 : Option (Grid 12) := box11104_5_gram33_run0Rows.map Grid.ofRows
private theorem box11104_5_gram33_run0_eq : (box11104_5_gram32_left.bind (run row11104Orientation.signs 11 0x7562743275bab59372633240b3989364326465434031)) = box11104_5_gram33_run0 := by decide +kernel

private theorem box11104_5_gram33_run : box11104_5_gram32_left.bind (run row11104Orientation.signs 11 0x7562743275bab59372633240b3989364326465434031) = box11104_5_gram33_run0 :=
  box11104_5_gram33_run0_eq

private def box11104_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram33_run0 0 0 3 6 (127568187011942) false).map Grid.toRows)
private def box11104_5_gram33_left : Option (Grid 12) := box11104_5_gram33_leftRows.map Grid.ofRows
private theorem box11104_5_gram33_left_eq : splitChild? row11104Orientation.signs box11104_5_gram33_run0 0 0 3 6 (127568187011942) false = box11104_5_gram33_left := by decide +kernel

private def box11104_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram33_run0 0 0 3 6 (127568187011942) true).map Grid.toRows)
private def box11104_5_gram33_right : Option (Grid 12) := box11104_5_gram33_rightRows.map Grid.ofRows
private theorem box11104_5_gram33_right_eq : splitChild? row11104Orientation.signs box11104_5_gram33_run0 0 0 3 6 (127568187011942) true = box11104_5_gram33_right := by decide +kernel

private def box11104_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram33_left.bind (run row11104Orientation.signs 15 0xb57375b8b57375b8b5638753a397a376a674b67387637563746375626532))).map Grid.toRows)
private def box11104_5_gram34_run0 : Option (Grid 12) := box11104_5_gram34_run0Rows.map Grid.ofRows
private theorem box11104_5_gram34_run0_eq : (box11104_5_gram33_left.bind (run row11104Orientation.signs 15 0xb57375b8b57375b8b5638753a397a376a674b67387637563746375626532)) = box11104_5_gram34_run0 := by decide +kernel

private theorem box11104_5_gram34_run : box11104_5_gram33_left.bind (run row11104Orientation.signs 15 0xb57375b8b57375b8b5638753a397a376a674b67387637563746375626532) = box11104_5_gram34_run0 :=
  box11104_5_gram34_run0_eq

private def box11104_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram34_run0 0 0 3 4 (31830568547852) false).map Grid.toRows)
private def box11104_5_gram34_left : Option (Grid 12) := box11104_5_gram34_leftRows.map Grid.ofRows
private theorem box11104_5_gram34_left_eq : splitChild? row11104Orientation.signs box11104_5_gram34_run0 0 0 3 4 (31830568547852) false = box11104_5_gram34_left := by decide +kernel

private def box11104_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_5_gram34_run0 0 0 3 4 (31830568547852) true).map Grid.toRows)
private def box11104_5_gram34_right : Option (Grid 12) := box11104_5_gram34_rightRows.map Grid.ofRows
private theorem box11104_5_gram34_right_eq : splitChild? row11104Orientation.signs box11104_5_gram34_run0 0 0 3 4 (31830568547852) true = box11104_5_gram34_right := by decide +kernel

private def box11104_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram34_left.bind (run row11104Orientation.signs 21 0x32b6b376b2a5a25454a3b673b5737563b653a2436532324053b8b398b397a37693643264a643a3414031))).map Grid.toRows)
private def box11104_5_gram35_run0 : Option (Grid 12) := box11104_5_gram35_run0Rows.map Grid.ofRows
private theorem box11104_5_gram35_run0_eq : (box11104_5_gram34_left.bind (run row11104Orientation.signs 21 0x32b6b376b2a5a25454a3b673b5737563b653a2436532324053b8b398b397a37693643264a643a3414031)) = box11104_5_gram35_run0 := by decide +kernel

private theorem box11104_5_gram35_run : box11104_5_gram34_left.bind (run row11104Orientation.signs 21 0x32b6b376b2a5a25454a3b673b5737563b653a2436532324053b8b398b397a37693643264a643a3414031) = box11104_5_gram35_run0 :=
  box11104_5_gram35_run0_eq

def box11104_5_gram35 : Tree 12 := .close 21 0x32b6b376b2a5a25454a3b673b5737563b653a2436532324053b8b398b397a37693643264a643a3414031
private theorem box11104_5_gram35_checked : box11104_5_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box11104_5_gram35_run (by decide +kernel)

private def box11104_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram34_right.bind (run row11104Orientation.signs 10 0x327672a575a4a25454a3a763a643a243a3413240))).map Grid.toRows)
private def box11104_5_gram36_run0 : Option (Grid 12) := box11104_5_gram36_run0Rows.map Grid.ofRows
private theorem box11104_5_gram36_run0_eq : (box11104_5_gram34_right.bind (run row11104Orientation.signs 10 0x327672a575a4a25454a3a763a643a243a3413240)) = box11104_5_gram36_run0 := by decide +kernel

private theorem box11104_5_gram36_run : box11104_5_gram34_right.bind (run row11104Orientation.signs 10 0x327672a575a4a25454a3a763a643a243a3413240) = box11104_5_gram36_run0 :=
  box11104_5_gram36_run0_eq

def box11104_5_gram36 : Tree 12 := .close 10 0x327672a575a4a25454a3a763a643a243a3413240
private theorem box11104_5_gram36_checked : box11104_5_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram36_run (by decide +kernel)

def box11104_5_gram34 : Tree 12 := .split 15 0xb57375b8b57375b8b5638753a397a376a674b67387637563746375626532 3 4 (31830568547852) box11104_5_gram35 box11104_5_gram36
private theorem box11104_5_gram34_checked : box11104_5_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram34_run box11104_5_gram34_left_eq box11104_5_gram34_right_eq box11104_5_gram35_checked box11104_5_gram36_checked

private def box11104_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram33_right.bind (run row11104Orientation.signs 23 0xb376b685b365869465b38493b673b5737563b653b54365327521213093b8b398b39793643264b483846354635163))).map Grid.toRows)
private def box11104_5_gram37_run0 : Option (Grid 12) := box11104_5_gram37_run0Rows.map Grid.ofRows
private theorem box11104_5_gram37_run0_eq : (box11104_5_gram33_right.bind (run row11104Orientation.signs 23 0xb376b685b365869465b38493b673b5737563b653b54365327521213093b8b398b39793643264b483846354635163)) = box11104_5_gram37_run0 := by decide +kernel

private theorem box11104_5_gram37_run : box11104_5_gram33_right.bind (run row11104Orientation.signs 23 0xb376b685b365869465b38493b673b5737563b653b54365327521213093b8b398b39793643264b483846354635163) = box11104_5_gram37_run0 :=
  box11104_5_gram37_run0_eq

def box11104_5_gram37 : Tree 12 := .close 23 0xb376b685b365869465b38493b673b5737563b653b54365327521213093b8b398b39793643264b483846354635163
private theorem box11104_5_gram37_checked : box11104_5_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram37_run (by decide +kernel)

def box11104_5_gram33 : Tree 12 := .split 11 0x7562743275bab59372633240b3989364326465434031 3 6 (127568187011942) box11104_5_gram34 box11104_5_gram37
private theorem box11104_5_gram33_checked : box11104_5_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram33_run box11104_5_gram33_left_eq box11104_5_gram33_right_eq box11104_5_gram34_checked box11104_5_gram37_checked

private def box11104_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram32_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_5_gram38_run0 : Option (Grid 12) := box11104_5_gram38_run0Rows.map Grid.ofRows
private theorem box11104_5_gram38_run0_eq : (box11104_5_gram32_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_5_gram38_run0 := by decide +kernel

private theorem box11104_5_gram38_run : box11104_5_gram32_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_5_gram38_run0 :=
  box11104_5_gram38_run0_eq

def box11104_5_gram38 : Tree 12 := .close 3 0x432032644031
private theorem box11104_5_gram38_checked : box11104_5_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram38_run (by decide +kernel)

def box11104_5_gram32 : Tree 12 := .split 0 0x0 3 4 (44677582858019) box11104_5_gram33 box11104_5_gram38
private theorem box11104_5_gram32_checked : box11104_5_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram32_run box11104_5_gram32_left_eq box11104_5_gram32_right_eq box11104_5_gram33_checked box11104_5_gram38_checked

private def box11104_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram31_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_5_gram39_run0 : Option (Grid 12) := box11104_5_gram39_run0Rows.map Grid.ofRows
private theorem box11104_5_gram39_run0_eq : (box11104_5_gram31_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_5_gram39_run0 := by decide +kernel

private theorem box11104_5_gram39_run : box11104_5_gram31_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_5_gram39_run0 :=
  box11104_5_gram39_run0_eq

def box11104_5_gram39 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_5_gram39_checked : box11104_5_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram39_run (by decide +kernel)

def box11104_5_gram31 : Tree 12 := .split 1 0x3210 3 6 (142642347614987) box11104_5_gram32 box11104_5_gram39
private theorem box11104_5_gram31_checked : box11104_5_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box11104_5_gram31_run box11104_5_gram31_left_eq box11104_5_gram31_right_eq box11104_5_gram32_checked box11104_5_gram39_checked

private def box11104_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_5_gram30_right.bind (run row11104Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11104_5_gram40_run0 : Option (Grid 12) := box11104_5_gram40_run0Rows.map Grid.ofRows
private theorem box11104_5_gram40_run0_eq : (box11104_5_gram30_right.bind (run row11104Orientation.signs 2 0x31203264)) = box11104_5_gram40_run0 := by decide +kernel

private theorem box11104_5_gram40_run : box11104_5_gram30_right.bind (run row11104Orientation.signs 2 0x31203264) = box11104_5_gram40_run0 :=
  box11104_5_gram40_run0_eq

def box11104_5_gram40 : Tree 12 := .close 2 0x31203264
private theorem box11104_5_gram40_checked : box11104_5_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_5_gram40_run (by decide +kernel)

def box11104_5_gram30 : Tree 12 := .split 3 0x436565434361 3 4 (70371611478352) box11104_5_gram31 box11104_5_gram40
private theorem box11104_5_gram30_checked : box11104_5_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_5_gram30_run box11104_5_gram30_left_eq box11104_5_gram30_right_eq box11104_5_gram31_checked box11104_5_gram40_checked

def box11104_5_gram0 : Tree 12 := .split 3 0x51a4a197a7b9 3 6 (112494026408898) box11104_5_gram1 box11104_5_gram30
private theorem box11104_5_gram0_checked : box11104_5_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_5_start = true :=
  Tree.checkToFrom_split_eq box11104_5_gram0_run box11104_5_gram0_left_eq box11104_5_gram0_right_eq box11104_5_gram1_checked box11104_5_gram30_checked

def box11104_5 : CoherenceTree 12 := .box box11104_5_gram0

theorem box11104_5_checked : box11104_5.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11104_5_gram0)
    box11104_5_start_eq box11104_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
