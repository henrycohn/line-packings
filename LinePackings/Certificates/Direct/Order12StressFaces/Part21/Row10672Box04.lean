module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10672_4_start : Option (Grid 12) := box10672_4_startRows.map Grid.ofRows
private theorem box10672_4_start_eq : (some (angleStart row10672Pattern row10672Cuts (205265626766245, 205635062673177))) = box10672_4_start := by decide +kernel

private def box10672_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_start.bind (run row10672Orientation.signs 8 0x21303210213032109083439121304210))).map Grid.toRows)
private def box10672_4_gram0_run0 : Option (Grid 12) := box10672_4_gram0_run0Rows.map Grid.ofRows
private theorem box10672_4_gram0_run0_eq : (box10672_4_start.bind (run row10672Orientation.signs 8 0x21303210213032109083439121304210)) = box10672_4_gram0_run0 := by decide +kernel

private theorem box10672_4_gram0_run : box10672_4_start.bind (run row10672Orientation.signs 8 0x21303210213032109083439121304210) = box10672_4_gram0_run0 :=
  box10672_4_gram0_run0_eq

private def box10672_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram0_run0 0 0 1 10 (114066519206825) false).map Grid.toRows)
private def box10672_4_gram0_left : Option (Grid 12) := box10672_4_gram0_leftRows.map Grid.ofRows
private theorem box10672_4_gram0_left_eq : splitChild? row10672Orientation.signs box10672_4_gram0_run0 0 0 1 10 (114066519206825) false = box10672_4_gram0_left := by decide +kernel

private def box10672_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram0_run0 0 0 1 10 (114066519206825) true).map Grid.toRows)
private def box10672_4_gram0_right : Option (Grid 12) := box10672_4_gram0_rightRows.map Grid.ofRows
private theorem box10672_4_gram0_right_eq : splitChild? row10672Orientation.signs box10672_4_gram0_run0 0 0 1 10 (114066519206825) true = box10672_4_gram0_right := by decide +kernel

private def box10672_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram0_left.bind (run row10672Orientation.signs 8 0x81434310403143104031431064a84031))).map Grid.toRows)
private def box10672_4_gram1_run0 : Option (Grid 12) := box10672_4_gram1_run0Rows.map Grid.ofRows
private theorem box10672_4_gram1_run0_eq : (box10672_4_gram0_left.bind (run row10672Orientation.signs 8 0x81434310403143104031431064a84031)) = box10672_4_gram1_run0 := by decide +kernel

private theorem box10672_4_gram1_run : box10672_4_gram0_left.bind (run row10672Orientation.signs 8 0x81434310403143104031431064a84031) = box10672_4_gram1_run0 :=
  box10672_4_gram1_run0_eq

private def box10672_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram1_run0 0 0 1 8 (149280413499074) false).map Grid.toRows)
private def box10672_4_gram1_left : Option (Grid 12) := box10672_4_gram1_leftRows.map Grid.ofRows
private theorem box10672_4_gram1_left_eq : splitChild? row10672Orientation.signs box10672_4_gram1_run0 0 0 1 8 (149280413499074) false = box10672_4_gram1_left := by decide +kernel

private def box10672_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram1_run0 0 0 1 8 (149280413499074) true).map Grid.toRows)
private def box10672_4_gram1_right : Option (Grid 12) := box10672_4_gram1_rightRows.map Grid.ofRows
private theorem box10672_4_gram1_right_eq : splitChild? row10672Orientation.signs box10672_4_gram1_run0 0 0 1 8 (149280413499074) true = box10672_4_gram1_right := by decide +kernel

private def box10672_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_4_gram2_run0 : Option (Grid 12) := box10672_4_gram2_run0Rows.map Grid.ofRows
private theorem box10672_4_gram2_run0_eq : (box10672_4_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_4_gram2_run0 := by decide +kernel

private theorem box10672_4_gram2_run : box10672_4_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_4_gram2_run0 :=
  box10672_4_gram2_run0_eq

def box10672_4_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_4_gram2_checked : box10672_4_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram2_run (by decide +kernel)

private def box10672_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram1_right.bind (run row10672Orientation.signs 3 0x619771939184))).map Grid.toRows)
private def box10672_4_gram3_run0 : Option (Grid 12) := box10672_4_gram3_run0Rows.map Grid.ofRows
private theorem box10672_4_gram3_run0_eq : (box10672_4_gram1_right.bind (run row10672Orientation.signs 3 0x619771939184)) = box10672_4_gram3_run0 := by decide +kernel

private theorem box10672_4_gram3_run : box10672_4_gram1_right.bind (run row10672Orientation.signs 3 0x619771939184) = box10672_4_gram3_run0 :=
  box10672_4_gram3_run0_eq

private def box10672_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram3_run0 0 0 1 10 (68282247473649) false).map Grid.toRows)
private def box10672_4_gram3_left : Option (Grid 12) := box10672_4_gram3_leftRows.map Grid.ofRows
private theorem box10672_4_gram3_left_eq : splitChild? row10672Orientation.signs box10672_4_gram3_run0 0 0 1 10 (68282247473649) false = box10672_4_gram3_left := by decide +kernel

private def box10672_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram3_run0 0 0 1 10 (68282247473649) true).map Grid.toRows)
private def box10672_4_gram3_right : Option (Grid 12) := box10672_4_gram3_rightRows.map Grid.ofRows
private theorem box10672_4_gram3_right_eq : splitChild? row10672Orientation.signs box10672_4_gram3_run0 0 0 1 10 (68282247473649) true = box10672_4_gram3_right := by decide +kernel

private def box10672_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram3_left.bind (run row10672Orientation.signs 11 0x31203276217672a1637161a961a4a97164a9a791a971))).map Grid.toRows)
private def box10672_4_gram4_run0 : Option (Grid 12) := box10672_4_gram4_run0Rows.map Grid.ofRows
private theorem box10672_4_gram4_run0_eq : (box10672_4_gram3_left.bind (run row10672Orientation.signs 11 0x31203276217672a1637161a961a4a97164a9a791a971)) = box10672_4_gram4_run0 := by decide +kernel

private theorem box10672_4_gram4_run : box10672_4_gram3_left.bind (run row10672Orientation.signs 11 0x31203276217672a1637161a961a4a97164a9a791a971) = box10672_4_gram4_run0 :=
  box10672_4_gram4_run0_eq

def box10672_4_gram4 : Tree 12 := .close 11 0x31203276217672a1637161a961a4a97164a9a791a971
private theorem box10672_4_gram4_checked : box10672_4_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram4_run (by decide +kernel)

private def box10672_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram3_right.bind (run row10672Orientation.signs 2 0xa791a041))).map Grid.toRows)
private def box10672_4_gram5_run0 : Option (Grid 12) := box10672_4_gram5_run0Rows.map Grid.ofRows
private theorem box10672_4_gram5_run0_eq : (box10672_4_gram3_right.bind (run row10672Orientation.signs 2 0xa791a041)) = box10672_4_gram5_run0 := by decide +kernel

private theorem box10672_4_gram5_run : box10672_4_gram3_right.bind (run row10672Orientation.signs 2 0xa791a041) = box10672_4_gram5_run0 :=
  box10672_4_gram5_run0_eq

private def box10672_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram5_run0 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10672_4_gram5_left : Option (Grid 12) := box10672_4_gram5_leftRows.map Grid.ofRows
private theorem box10672_4_gram5_left_eq : splitChild? row10672Orientation.signs box10672_4_gram5_run0 0 0 1 8 (177457738086125) false = box10672_4_gram5_left := by decide +kernel

private def box10672_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram5_run0 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10672_4_gram5_right : Option (Grid 12) := box10672_4_gram5_rightRows.map Grid.ofRows
private theorem box10672_4_gram5_right_eq : splitChild? row10672Orientation.signs box10672_4_gram5_run0 0 0 1 8 (177457738086125) true = box10672_4_gram5_right := by decide +kernel

private def box10672_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram5_left.bind (run row10672Orientation.signs 22 0x9062903160a886949384649774934310403143109384748392a1879174914391a971403191844381a0818031))).map Grid.toRows)
private def box10672_4_gram6_run0 : Option (Grid 12) := box10672_4_gram6_run0Rows.map Grid.ofRows
private theorem box10672_4_gram6_run0_eq : (box10672_4_gram5_left.bind (run row10672Orientation.signs 22 0x9062903160a886949384649774934310403143109384748392a1879174914391a971403191844381a0818031)) = box10672_4_gram6_run0 := by decide +kernel

private theorem box10672_4_gram6_run : box10672_4_gram5_left.bind (run row10672Orientation.signs 22 0x9062903160a886949384649774934310403143109384748392a1879174914391a971403191844381a0818031) = box10672_4_gram6_run0 :=
  box10672_4_gram6_run0_eq

def box10672_4_gram6 : Tree 12 := .close 22 0x9062903160a886949384649774934310403143109384748392a1879174914391a971403191844381a0818031
private theorem box10672_4_gram6_checked : box10672_4_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram6_run (by decide +kernel)

private def box10672_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram5_right.bind (run row10672Orientation.signs 19 0x31202176719372a172912130321061a921a9619797a6a29661a4719392a1a791a971a9419184))).map Grid.toRows)
private def box10672_4_gram7_run0 : Option (Grid 12) := box10672_4_gram7_run0Rows.map Grid.ofRows
private theorem box10672_4_gram7_run0_eq : (box10672_4_gram5_right.bind (run row10672Orientation.signs 19 0x31202176719372a172912130321061a921a9619797a6a29661a4719392a1a791a971a9419184)) = box10672_4_gram7_run0 := by decide +kernel

private theorem box10672_4_gram7_run : box10672_4_gram5_right.bind (run row10672Orientation.signs 19 0x31202176719372a172912130321061a921a9619797a6a29661a4719392a1a791a971a9419184) = box10672_4_gram7_run0 :=
  box10672_4_gram7_run0_eq

def box10672_4_gram7 : Tree 12 := .close 19 0x31202176719372a172912130321061a921a9619797a6a29661a4719392a1a791a971a9419184
private theorem box10672_4_gram7_checked : box10672_4_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_4_gram7_run (by decide +kernel)

def box10672_4_gram5 : Tree 12 := .split 2 0xa791a041 1 8 (177457738086125) box10672_4_gram6 box10672_4_gram7
private theorem box10672_4_gram5_checked : box10672_4_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram5_run box10672_4_gram5_left_eq box10672_4_gram5_right_eq box10672_4_gram6_checked box10672_4_gram7_checked

def box10672_4_gram3 : Tree 12 := .split 3 0x619771939184 1 10 (68282247473649) box10672_4_gram4 box10672_4_gram5
private theorem box10672_4_gram3_checked : box10672_4_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram3_run box10672_4_gram3_left_eq box10672_4_gram3_right_eq box10672_4_gram4_checked box10672_4_gram5_checked

def box10672_4_gram1 : Tree 12 := .split 8 0x81434310403143104031431064a84031 1 8 (149280413499074) box10672_4_gram2 box10672_4_gram3
private theorem box10672_4_gram1_checked : box10672_4_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_4_gram1_run box10672_4_gram1_left_eq box10672_4_gram1_right_eq box10672_4_gram2_checked box10672_4_gram3_checked

private def box10672_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_4_gram8_run0 : Option (Grid 12) := box10672_4_gram8_run0Rows.map Grid.ofRows
private theorem box10672_4_gram8_run0_eq : (box10672_4_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_4_gram8_run0 := by decide +kernel

private theorem box10672_4_gram8_run : box10672_4_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_4_gram8_run0 :=
  box10672_4_gram8_run0_eq

private def box10672_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram8_run0 0 0 1 8 (149280413499074) false).map Grid.toRows)
private def box10672_4_gram8_left : Option (Grid 12) := box10672_4_gram8_leftRows.map Grid.ofRows
private theorem box10672_4_gram8_left_eq : splitChild? row10672Orientation.signs box10672_4_gram8_run0 0 0 1 8 (149280413499074) false = box10672_4_gram8_left := by decide +kernel

private def box10672_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram8_run0 0 0 1 8 (149280413499074) true).map Grid.toRows)
private def box10672_4_gram8_right : Option (Grid 12) := box10672_4_gram8_rightRows.map Grid.ofRows
private theorem box10672_4_gram8_right_eq : splitChild? row10672Orientation.signs box10672_4_gram8_run0 0 0 1 8 (149280413499074) true = box10672_4_gram8_right := by decide +kernel

private def box10672_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_4_gram9_run0 : Option (Grid 12) := box10672_4_gram9_run0Rows.map Grid.ofRows
private theorem box10672_4_gram9_run0_eq : (box10672_4_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_4_gram9_run0 := by decide +kernel

private theorem box10672_4_gram9_run : box10672_4_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_4_gram9_run0 :=
  box10672_4_gram9_run0_eq

def box10672_4_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_4_gram9_checked : box10672_4_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram9_run (by decide +kernel)

private def box10672_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram8_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_4_gram10_run0 : Option (Grid 12) := box10672_4_gram10_run0Rows.map Grid.ofRows
private theorem box10672_4_gram10_run0_eq : (box10672_4_gram8_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_4_gram10_run0 := by decide +kernel

private theorem box10672_4_gram10_run : box10672_4_gram8_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_4_gram10_run0 :=
  box10672_4_gram10_run0_eq

private def box10672_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram10_run0 0 0 1 10 (159850790940001) false).map Grid.toRows)
private def box10672_4_gram10_left : Option (Grid 12) := box10672_4_gram10_leftRows.map Grid.ofRows
private theorem box10672_4_gram10_left_eq : splitChild? row10672Orientation.signs box10672_4_gram10_run0 0 0 1 10 (159850790940001) false = box10672_4_gram10_left := by decide +kernel

private def box10672_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram10_run0 0 0 1 10 (159850790940001) true).map Grid.toRows)
private def box10672_4_gram10_right : Option (Grid 12) := box10672_4_gram10_rightRows.map Grid.ofRows
private theorem box10672_4_gram10_right_eq : splitChild? row10672Orientation.signs box10672_4_gram10_run0 0 0 1 10 (159850790940001) true = box10672_4_gram10_right := by decide +kernel

private def box10672_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram10_left.bind (run row10672Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10672_4_gram11_run0 : Option (Grid 12) := box10672_4_gram11_run0Rows.map Grid.ofRows
private theorem box10672_4_gram11_run0_eq : (box10672_4_gram10_left.bind (run row10672Orientation.signs 4 0x4310403143104031)) = box10672_4_gram11_run0 := by decide +kernel

private theorem box10672_4_gram11_run : box10672_4_gram10_left.bind (run row10672Orientation.signs 4 0x4310403143104031) = box10672_4_gram11_run0 :=
  box10672_4_gram11_run0_eq

private def box10672_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram11_run0 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10672_4_gram11_left : Option (Grid 12) := box10672_4_gram11_leftRows.map Grid.ofRows
private theorem box10672_4_gram11_left_eq : splitChild? row10672Orientation.signs box10672_4_gram11_run0 0 0 1 8 (177457738086125) false = box10672_4_gram11_left := by decide +kernel

private def box10672_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram11_run0 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10672_4_gram11_right : Option (Grid 12) := box10672_4_gram11_rightRows.map Grid.ofRows
private theorem box10672_4_gram11_right_eq : splitChild? row10672Orientation.signs box10672_4_gram11_run0 0 0 1 8 (177457738086125) true = box10672_4_gram11_right := by decide +kernel

private def box10672_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram11_left.bind (run row10672Orientation.signs 30 0x932121303210217661a432949384719364a27291923142a02140431061a84296938464a29271403142a0431071934391a081a0414031918443818031))).map Grid.toRows)
private def box10672_4_gram12_run0 : Option (Grid 12) := box10672_4_gram12_run0Rows.map Grid.ofRows
private theorem box10672_4_gram12_run0_eq : (box10672_4_gram11_left.bind (run row10672Orientation.signs 30 0x932121303210217661a432949384719364a27291923142a02140431061a84296938464a29271403142a0431071934391a081a0414031918443818031)) = box10672_4_gram12_run0 := by decide +kernel

private theorem box10672_4_gram12_run : box10672_4_gram11_left.bind (run row10672Orientation.signs 30 0x932121303210217661a432949384719364a27291923142a02140431061a84296938464a29271403142a0431071934391a081a0414031918443818031) = box10672_4_gram12_run0 :=
  box10672_4_gram12_run0_eq

def box10672_4_gram12 : Tree 12 := .close 30 0x932121303210217661a432949384719364a27291923142a02140431061a84296938464a29271403142a0431071934391a081a0414031918443818031
private theorem box10672_4_gram12_checked : box10672_4_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram12_run (by decide +kernel)

private def box10672_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram11_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_4_gram13_run0 : Option (Grid 12) := box10672_4_gram13_run0Rows.map Grid.ofRows
private theorem box10672_4_gram13_run0_eq : (box10672_4_gram11_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_4_gram13_run0 := by decide +kernel

private theorem box10672_4_gram13_run : box10672_4_gram11_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_4_gram13_run0 :=
  box10672_4_gram13_run0_eq

private def box10672_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram13_run0 0 0 1 10 (136958655073413) false).map Grid.toRows)
private def box10672_4_gram13_left : Option (Grid 12) := box10672_4_gram13_leftRows.map Grid.ofRows
private theorem box10672_4_gram13_left_eq : splitChild? row10672Orientation.signs box10672_4_gram13_run0 0 0 1 10 (136958655073413) false = box10672_4_gram13_left := by decide +kernel

private def box10672_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram13_run0 0 0 1 10 (136958655073413) true).map Grid.toRows)
private def box10672_4_gram13_right : Option (Grid 12) := box10672_4_gram13_rightRows.map Grid.ofRows
private theorem box10672_4_gram13_right_eq : splitChild? row10672Orientation.signs box10672_4_gram13_run0 0 0 1 10 (136958655073413) true = box10672_4_gram13_right := by decide +kernel

private def box10672_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram13_left.bind (run row10672Orientation.signs 5 0x312032a921a9a391a941))).map Grid.toRows)
private def box10672_4_gram14_run0 : Option (Grid 12) := box10672_4_gram14_run0Rows.map Grid.ofRows
private theorem box10672_4_gram14_run0_eq : (box10672_4_gram13_left.bind (run row10672Orientation.signs 5 0x312032a921a9a391a941)) = box10672_4_gram14_run0 := by decide +kernel

private theorem box10672_4_gram14_run : box10672_4_gram13_left.bind (run row10672Orientation.signs 5 0x312032a921a9a391a941) = box10672_4_gram14_run0 :=
  box10672_4_gram14_run0_eq

def box10672_4_gram14 : Tree 12 := .close 5 0x312032a921a9a391a941
private theorem box10672_4_gram14_checked : box10672_4_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram14_run (by decide +kernel)

private def box10672_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram13_right.bind (run row10672Orientation.signs 10 0x321032a921a9a39792a3a791a391a941a981a841))).map Grid.toRows)
private def box10672_4_gram15_run0 : Option (Grid 12) := box10672_4_gram15_run0Rows.map Grid.ofRows
private theorem box10672_4_gram15_run0_eq : (box10672_4_gram13_right.bind (run row10672Orientation.signs 10 0x321032a921a9a39792a3a791a391a941a981a841)) = box10672_4_gram15_run0 := by decide +kernel

private theorem box10672_4_gram15_run : box10672_4_gram13_right.bind (run row10672Orientation.signs 10 0x321032a921a9a39792a3a791a391a941a981a841) = box10672_4_gram15_run0 :=
  box10672_4_gram15_run0_eq

def box10672_4_gram15 : Tree 12 := .close 10 0x321032a921a9a39792a3a791a391a941a981a841
private theorem box10672_4_gram15_checked : box10672_4_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_4_gram15_run (by decide +kernel)

def box10672_4_gram13 : Tree 12 := .split 1 0x9184 1 10 (136958655073413) box10672_4_gram14 box10672_4_gram15
private theorem box10672_4_gram13_checked : box10672_4_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram13_run box10672_4_gram13_left_eq box10672_4_gram13_right_eq box10672_4_gram14_checked box10672_4_gram15_checked

def box10672_4_gram11 : Tree 12 := .split 4 0x4310403143104031 1 8 (177457738086125) box10672_4_gram12 box10672_4_gram13
private theorem box10672_4_gram11_checked : box10672_4_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_4_gram11_run box10672_4_gram11_left_eq box10672_4_gram11_right_eq box10672_4_gram12_checked box10672_4_gram13_checked

private def box10672_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram10_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_4_gram16_run0 : Option (Grid 12) := box10672_4_gram16_run0Rows.map Grid.ofRows
private theorem box10672_4_gram16_run0_eq : (box10672_4_gram10_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_4_gram16_run0 := by decide +kernel

private theorem box10672_4_gram16_run : box10672_4_gram10_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_4_gram16_run0 :=
  box10672_4_gram16_run0_eq

private def box10672_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram16_run0 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10672_4_gram16_left : Option (Grid 12) := box10672_4_gram16_leftRows.map Grid.ofRows
private theorem box10672_4_gram16_left_eq : splitChild? row10672Orientation.signs box10672_4_gram16_run0 0 0 1 8 (177457738086125) false = box10672_4_gram16_left := by decide +kernel

private def box10672_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_4_gram16_run0 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10672_4_gram16_right : Option (Grid 12) := box10672_4_gram16_rightRows.map Grid.ofRows
private theorem box10672_4_gram16_right_eq : splitChild? row10672Orientation.signs box10672_4_gram16_run0 0 0 1 8 (177457738086125) true = box10672_4_gram16_right := by decide +kernel

private def box10672_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram16_left.bind (run row10672Orientation.signs 20 0x312032a921a9938492a3a943a391a341a98043103210938490844031431043914031918443818031))).map Grid.toRows)
private def box10672_4_gram17_run0 : Option (Grid 12) := box10672_4_gram17_run0Rows.map Grid.ofRows
private theorem box10672_4_gram17_run0_eq : (box10672_4_gram16_left.bind (run row10672Orientation.signs 20 0x312032a921a9938492a3a943a391a341a98043103210938490844031431043914031918443818031)) = box10672_4_gram17_run0 := by decide +kernel

private theorem box10672_4_gram17_run : box10672_4_gram16_left.bind (run row10672Orientation.signs 20 0x312032a921a9938492a3a943a391a341a98043103210938490844031431043914031918443818031) = box10672_4_gram17_run0 :=
  box10672_4_gram17_run0_eq

def box10672_4_gram17 : Tree 12 := .close 20 0x312032a921a9938492a3a943a391a341a98043103210938490844031431043914031918443818031
private theorem box10672_4_gram17_checked : box10672_4_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_4_gram17_run (by decide +kernel)

private def box10672_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram16_right.bind (run row10672Orientation.signs 32 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a04242a0649842968694a0426498429686949271725142a06498869464988694649774917493759174514031743051a4719370934391743190315198918443818031))).map Grid.toRows)
private def box10672_4_gram18_run0 : Option (Grid 12) := box10672_4_gram18_run0Rows.map Grid.ofRows
private theorem box10672_4_gram18_run0_eq : (box10672_4_gram16_right.bind (run row10672Orientation.signs 32 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a04242a0649842968694a0426498429686949271725142a06498869464988694649774917493759174514031743051a4719370934391743190315198918443818031)) = box10672_4_gram18_run0 := by decide +kernel

private def box10672_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_4_gram18_run0.bind (run row10672Orientation.signs 18 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a042))).map Grid.toRows)
private def box10672_4_gram18_run32 : Option (Grid 12) := box10672_4_gram18_run32Rows.map Grid.ofRows
private theorem box10672_4_gram18_run32_eq : (box10672_4_gram18_run0.bind (run row10672Orientation.signs 18 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a042)) = box10672_4_gram18_run32 := by decide +kernel

private theorem box10672_4_gram18_run : box10672_4_gram16_right.bind (run row10672Orientation.signs 50 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a04242a0649842968694a0426498429686949271725142a06498869464988694649774917493759174514031743051a4719370934391743190315198918443818031) = box10672_4_gram18_run32 :=
  run_from_eq row10672Orientation.signs 32 18 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a04242a0649842968694a0426498429686949271725142a06498869464988694649774917493759174514031743051a4719370934391743190315198918443818031 box10672_4_gram18_run0_eq (box10672_4_gram18_run32_eq)

def box10672_4_gram18 : Tree 12 := .close 50 0x94319321219032402140431040982197429664a290629271725142a0214060a86084a04242a0649842968694a0426498429686949271725142a06498869464988694649774917493759174514031743051a4719370934391743190315198918443818031
private theorem box10672_4_gram18_checked : box10672_4_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box10672_4_gram18_run (by decide +kernel)

def box10672_4_gram16 : Tree 12 := .split 1 0xa041 1 8 (177457738086125) box10672_4_gram17 box10672_4_gram18
private theorem box10672_4_gram16_checked : box10672_4_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram16_run box10672_4_gram16_left_eq box10672_4_gram16_right_eq box10672_4_gram17_checked box10672_4_gram18_checked

def box10672_4_gram10 : Tree 12 := .split 2 0x43919184 1 10 (159850790940001) box10672_4_gram11 box10672_4_gram16
private theorem box10672_4_gram10_checked : box10672_4_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram10_run box10672_4_gram10_left_eq box10672_4_gram10_right_eq box10672_4_gram11_checked box10672_4_gram16_checked

def box10672_4_gram8 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (149280413499074) box10672_4_gram9 box10672_4_gram10
private theorem box10672_4_gram8_checked : box10672_4_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_4_gram8_run box10672_4_gram8_left_eq box10672_4_gram8_right_eq box10672_4_gram9_checked box10672_4_gram10_checked

def box10672_4_gram0 : Tree 12 := .split 8 0x21303210213032109083439121304210 1 10 (114066519206825) box10672_4_gram1 box10672_4_gram8
private theorem box10672_4_gram0_checked : box10672_4_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_4_start = true :=
  Tree.checkToFrom_split_eq box10672_4_gram0_run box10672_4_gram0_left_eq box10672_4_gram0_right_eq box10672_4_gram1_checked box10672_4_gram8_checked

def box10672_4 : CoherenceTree 12 := .box box10672_4_gram0

theorem box10672_4_checked : box10672_4.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10672_4_gram0)
    box10672_4_start_eq box10672_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
