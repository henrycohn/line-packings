module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box12431_0_start : Option (Grid 12) := box12431_0_startRows.map Grid.ofRows
private theorem box12431_0_start_eq : (some (angleStart row12431Pattern row12431Cuts (203787883138514, 205265626766245))) = box12431_0_start := by decide +kernel

private def box12431_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_start.bind (run row12431Orientation.signs 11 0x6592213084bab1a792a6a5b4b6a461a4a56487a13270))).map Grid.toRows)
private def box12431_0_gram0_run0 : Option (Grid 12) := box12431_0_gram0_run0Rows.map Grid.ofRows
private theorem box12431_0_gram0_run0_eq : (box12431_0_start.bind (run row12431Orientation.signs 11 0x6592213084bab1a792a6a5b4b6a461a4a56487a13270)) = box12431_0_gram0_run0 := by decide +kernel

private theorem box12431_0_gram0_run : box12431_0_start.bind (run row12431Orientation.signs 11 0x6592213084bab1a792a6a5b4b6a461a4a56487a13270) = box12431_0_gram0_run0 :=
  box12431_0_gram0_run0_eq

private def box12431_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_0_gram0_run0 0 0 5 10 (113929722882716) false).map Grid.toRows)
private def box12431_0_gram0_left : Option (Grid 12) := box12431_0_gram0_leftRows.map Grid.ofRows
private theorem box12431_0_gram0_left_eq : splitChild? row12431Orientation.signs box12431_0_gram0_run0 0 0 5 10 (113929722882716) false = box12431_0_gram0_left := by decide +kernel

private def box12431_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_0_gram0_run0 0 0 5 10 (113929722882716) true).map Grid.toRows)
private def box12431_0_gram0_right : Option (Grid 12) := box12431_0_gram0_rightRows.map Grid.ofRows
private theorem box12431_0_gram0_right_eq : splitChild? row12431Orientation.signs box12431_0_gram0_run0 0 0 5 10 (113929722882716) true = box12431_0_gram0_right := by decide +kernel

private def box12431_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_gram0_left.bind (run row12431Orientation.signs 32 0x3210329792a621a6a2b5a19491646152b271a2612130321051bab1a851a72176a19481946194b1649164b183917261522130321051a8a27692762176b3a5b1a581a5938576a47694615285ba65a985b751a774a551a4))).map Grid.toRows)
private def box12431_0_gram1_run0 : Option (Grid 12) := box12431_0_gram1_run0Rows.map Grid.ofRows
private theorem box12431_0_gram1_run0_eq : (box12431_0_gram0_left.bind (run row12431Orientation.signs 32 0x3210329792a621a6a2b5a19491646152b271a2612130321051bab1a851a72176a19481946194b1649164b183917261522130321051a8a27692762176b3a5b1a581a5938576a47694615285ba65a985b751a774a551a4)) = box12431_0_gram1_run0 := by decide +kernel

private def box12431_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_gram1_run0.bind (run row12431Orientation.signs 11 0x3210329792a621a6a2b5a19491646152b271a2612130))).map Grid.toRows)
private def box12431_0_gram1_run32 : Option (Grid 12) := box12431_0_gram1_run32Rows.map Grid.ofRows
private theorem box12431_0_gram1_run32_eq : (box12431_0_gram1_run0.bind (run row12431Orientation.signs 11 0x3210329792a621a6a2b5a19491646152b271a2612130)) = box12431_0_gram1_run32 := by decide +kernel

private theorem box12431_0_gram1_run : box12431_0_gram0_left.bind (run row12431Orientation.signs 43 0x3210329792a621a6a2b5a19491646152b271a2612130321051bab1a851a72176a19481946194b1649164b183917261522130321051a8a27692762176b3a5b1a581a5938576a47694615285ba65a985b751a774a551a4) = box12431_0_gram1_run32 :=
  run_from_eq row12431Orientation.signs 32 11 0x3210329792a621a6a2b5a19491646152b271a2612130321051bab1a851a72176a19481946194b1649164b183917261522130321051a8a27692762176b3a5b1a581a5938576a47694615285ba65a985b751a774a551a4 box12431_0_gram1_run0_eq (box12431_0_gram1_run32_eq)

def box12431_0_gram1 : Tree 12 := .close 43 0x3210329792a621a6a2b5a19491646152b271a2612130321051bab1a851a72176a19481946194b1649164b183917261522130321051a8a27692762176b3a5b1a581a5938576a47694615285ba65a985b751a774a551a4
private theorem box12431_0_gram1_checked : box12431_0_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_0_gram1_run (by decide +kernel)

private theorem box12431_0_gram2_run : box12431_0_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_0_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_0_gram0_right

private def box12431_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_0_gram0_right 0 0 5 10 (151089957544350) false).map Grid.toRows)
private def box12431_0_gram2_left : Option (Grid 12) := box12431_0_gram2_leftRows.map Grid.ofRows
private theorem box12431_0_gram2_left_eq : splitChild? row12431Orientation.signs box12431_0_gram0_right 0 0 5 10 (151089957544350) false = box12431_0_gram2_left := by decide +kernel

private def box12431_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_0_gram0_right 0 0 5 10 (151089957544350) true).map Grid.toRows)
private def box12431_0_gram2_right : Option (Grid 12) := box12431_0_gram2_rightRows.map Grid.ofRows
private theorem box12431_0_gram2_right_eq : splitChild? row12431Orientation.signs box12431_0_gram0_right 0 0 5 10 (151089957544350) true = box12431_0_gram2_right := by decide +kernel

private def box12431_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_gram2_left.bind (run row12431Orientation.signs 32 0xb985859085b7509687b590859065506285b790a687b58795a0856085506285b787b5879586956085506285b787b560855093a083908385b787b587958695938585ba85b7ba75b97595a465a4))).map Grid.toRows)
private def box12431_0_gram3_run0 : Option (Grid 12) := box12431_0_gram3_run0Rows.map Grid.ofRows
private theorem box12431_0_gram3_run0_eq : (box12431_0_gram2_left.bind (run row12431Orientation.signs 32 0xb985859085b7509687b590859065506285b790a687b58795a0856085506285b787b5879586956085506285b787b560855093a083908385b787b587958695938585ba85b7ba75b97595a465a4)) = box12431_0_gram3_run0 := by decide +kernel

private def box12431_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_gram3_run0.bind (run row12431Orientation.signs 6 0xb985859085b7509687b59085))).map Grid.toRows)
private def box12431_0_gram3_run32 : Option (Grid 12) := box12431_0_gram3_run32Rows.map Grid.ofRows
private theorem box12431_0_gram3_run32_eq : (box12431_0_gram3_run0.bind (run row12431Orientation.signs 6 0xb985859085b7509687b59085)) = box12431_0_gram3_run32 := by decide +kernel

private theorem box12431_0_gram3_run : box12431_0_gram2_left.bind (run row12431Orientation.signs 38 0xb985859085b7509687b590859065506285b790a687b58795a0856085506285b787b5879586956085506285b787b560855093a083908385b787b587958695938585ba85b7ba75b97595a465a4) = box12431_0_gram3_run32 :=
  run_from_eq row12431Orientation.signs 32 6 0xb985859085b7509687b590859065506285b790a687b58795a0856085506285b787b5879586956085506285b787b560855093a083908385b787b587958695938585ba85b7ba75b97595a465a4 box12431_0_gram3_run0_eq (box12431_0_gram3_run32_eq)

def box12431_0_gram3 : Tree 12 := .close 38 0xb985859085b7509687b590859065506285b790a687b58795a0856085506285b787b5879586956085506285b787b560855093a083908385b787b587958695938585ba85b7ba75b97595a465a4
private theorem box12431_0_gram3_checked : box12431_0_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_0_gram3_run (by decide +kernel)

private def box12431_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_0_gram2_right.bind (run row12431Orientation.signs 18 0x219792a621a6a2966152a27192712130321051a721979164a154615451a792a6a27565a4))).map Grid.toRows)
private def box12431_0_gram4_run0 : Option (Grid 12) := box12431_0_gram4_run0Rows.map Grid.ofRows
private theorem box12431_0_gram4_run0_eq : (box12431_0_gram2_right.bind (run row12431Orientation.signs 18 0x219792a621a6a2966152a27192712130321051a721979164a154615451a792a6a27565a4)) = box12431_0_gram4_run0 := by decide +kernel

private theorem box12431_0_gram4_run : box12431_0_gram2_right.bind (run row12431Orientation.signs 18 0x219792a621a6a2966152a27192712130321051a721979164a154615451a792a6a27565a4) = box12431_0_gram4_run0 :=
  box12431_0_gram4_run0_eq

def box12431_0_gram4 : Tree 12 := .close 18 0x219792a621a6a2966152a27192712130321051a721979164a154615451a792a6a27565a4
private theorem box12431_0_gram4_checked : box12431_0_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_0_gram4_run (by decide +kernel)

def box12431_0_gram2 : Tree 12 := .split 0 0x0 5 10 (151089957544350) box12431_0_gram3 box12431_0_gram4
private theorem box12431_0_gram2_checked : box12431_0_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_0_gram2_run box12431_0_gram2_left_eq box12431_0_gram2_right_eq box12431_0_gram3_checked box12431_0_gram4_checked

def box12431_0_gram0 : Tree 12 := .split 11 0x6592213084bab1a792a6a5b4b6a461a4a56487a13270 5 10 (113929722882716) box12431_0_gram1 box12431_0_gram2
private theorem box12431_0_gram0_checked : box12431_0_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_0_start = true :=
  Tree.checkToFrom_split_eq box12431_0_gram0_run box12431_0_gram0_left_eq box12431_0_gram0_right_eq box12431_0_gram1_checked box12431_0_gram2_checked

def box12431_0 : CoherenceTree 12 := .box box12431_0_gram0

theorem box12431_0_checked : box12431_0.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box12431_0_gram0)
    box12431_0_start_eq box12431_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
