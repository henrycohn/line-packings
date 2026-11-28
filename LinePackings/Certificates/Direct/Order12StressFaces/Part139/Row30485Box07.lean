module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30485_7_start : Option (Grid 12) := box30485_7_startRows.map Grid.ofRows
private theorem box30485_7_start_eq : (some (angleStart row30485Pattern row30485Cuts (206373934487043, 206743370393976))) = box30485_7_start := by decide +kernel

private def box30485_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_start.bind (run row30485Orientation.signs 1 0xa274))).map Grid.toRows)
private def box30485_7_gram0_run0 : Option (Grid 12) := box30485_7_gram0_run0Rows.map Grid.ofRows
private theorem box30485_7_gram0_run0_eq : (box30485_7_start.bind (run row30485Orientation.signs 1 0xa274)) = box30485_7_gram0_run0 := by decide +kernel

private theorem box30485_7_gram0_run : box30485_7_start.bind (run row30485Orientation.signs 1 0xa274) = box30485_7_gram0_run0 :=
  box30485_7_gram0_run0_eq

private def box30485_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram0_run0 0 0 5 6 (115465587793197) false).map Grid.toRows)
private def box30485_7_gram0_left : Option (Grid 12) := box30485_7_gram0_leftRows.map Grid.ofRows
private theorem box30485_7_gram0_left_eq : splitChild? row30485Orientation.signs box30485_7_gram0_run0 0 0 5 6 (115465587793197) false = box30485_7_gram0_left := by decide +kernel

private def box30485_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram0_run0 0 0 5 6 (115465587793197) true).map Grid.toRows)
private def box30485_7_gram0_right : Option (Grid 12) := box30485_7_gram0_rightRows.map Grid.ofRows
private theorem box30485_7_gram0_right_eq : splitChild? row30485Orientation.signs box30485_7_gram0_run0 0 0 5 6 (115465587793197) true = box30485_7_gram0_right := by decide +kernel

private def box30485_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062))).map Grid.toRows)
private def box30485_7_gram1_run0 : Option (Grid 12) := box30485_7_gram1_run0Rows.map Grid.ofRows
private theorem box30485_7_gram1_run0_eq : (box30485_7_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062)) = box30485_7_gram1_run0 := by decide +kernel

private theorem box30485_7_gram1_run : box30485_7_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062) = box30485_7_gram1_run0 :=
  box30485_7_gram1_run0_eq

private def box30485_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram1_run0 0 0 4 5 (99553524653255) false).map Grid.toRows)
private def box30485_7_gram1_left : Option (Grid 12) := box30485_7_gram1_leftRows.map Grid.ofRows
private theorem box30485_7_gram1_left_eq : splitChild? row30485Orientation.signs box30485_7_gram1_run0 0 0 4 5 (99553524653255) false = box30485_7_gram1_left := by decide +kernel

private def box30485_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram1_run0 0 0 4 5 (99553524653255) true).map Grid.toRows)
private def box30485_7_gram1_right : Option (Grid 12) := box30485_7_gram1_rightRows.map Grid.ofRows
private theorem box30485_7_gram1_right_eq : splitChild? row30485Orientation.signs box30485_7_gram1_run0 0 0 4 5 (99553524653255) true = box30485_7_gram1_right := by decide +kernel

private theorem box30485_7_gram2_run : box30485_7_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_7_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_7_gram1_left

private def box30485_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram1_left 0 0 5 6 (70500901578604) false).map Grid.toRows)
private def box30485_7_gram2_left : Option (Grid 12) := box30485_7_gram2_leftRows.map Grid.ofRows
private theorem box30485_7_gram2_left_eq : splitChild? row30485Orientation.signs box30485_7_gram1_left 0 0 5 6 (70500901578604) false = box30485_7_gram2_left := by decide +kernel

private def box30485_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram1_left 0 0 5 6 (70500901578604) true).map Grid.toRows)
private def box30485_7_gram2_right : Option (Grid 12) := box30485_7_gram2_rightRows.map Grid.ofRows
private theorem box30485_7_gram2_right_eq : splitChild? row30485Orientation.signs box30485_7_gram1_left 0 0 5 6 (70500901578604) true = box30485_7_gram2_right := by decide +kernel

private def box30485_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram2_left.bind (run row30485Orientation.signs 13 0xb497b4657465b762b452546161506510b2655062765260525061))).map Grid.toRows)
private def box30485_7_gram3_run0 : Option (Grid 12) := box30485_7_gram3_run0Rows.map Grid.ofRows
private theorem box30485_7_gram3_run0_eq : (box30485_7_gram2_left.bind (run row30485Orientation.signs 13 0xb497b4657465b762b452546161506510b2655062765260525061)) = box30485_7_gram3_run0 := by decide +kernel

private theorem box30485_7_gram3_run : box30485_7_gram2_left.bind (run row30485Orientation.signs 13 0xb497b4657465b762b452546161506510b2655062765260525061) = box30485_7_gram3_run0 :=
  box30485_7_gram3_run0_eq

def box30485_7_gram3 : Tree 12 := .close 13 0xb497b4657465b762b452546161506510b2655062765260525061
private theorem box30485_7_gram3_checked : box30485_7_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_7_gram3_run (by decide +kernel)

private def box30485_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram2_right.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
private def box30485_7_gram4_run0 : Option (Grid 12) := box30485_7_gram4_run0Rows.map Grid.ofRows
private theorem box30485_7_gram4_run0_eq : (box30485_7_gram2_right.bind (run row30485Orientation.signs 1 0xb265)) = box30485_7_gram4_run0 := by decide +kernel

private theorem box30485_7_gram4_run : box30485_7_gram2_right.bind (run row30485Orientation.signs 1 0xb265) = box30485_7_gram4_run0 :=
  box30485_7_gram4_run0_eq

private def box30485_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram4_run0 0 0 4 5 (60350063063017) false).map Grid.toRows)
private def box30485_7_gram4_left : Option (Grid 12) := box30485_7_gram4_leftRows.map Grid.ofRows
private theorem box30485_7_gram4_left_eq : splitChild? row30485Orientation.signs box30485_7_gram4_run0 0 0 4 5 (60350063063017) false = box30485_7_gram4_left := by decide +kernel

private def box30485_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram4_run0 0 0 4 5 (60350063063017) true).map Grid.toRows)
private def box30485_7_gram4_right : Option (Grid 12) := box30485_7_gram4_rightRows.map Grid.ofRows
private theorem box30485_7_gram4_right_eq : splitChild? row30485Orientation.signs box30485_7_gram4_run0 0 0 4 5 (60350063063017) true = box30485_7_gram4_right := by decide +kernel

private def box30485_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram4_left.bind (run row30485Orientation.signs 8 0x95b795b692749254b76296a795747654))).map Grid.toRows)
private def box30485_7_gram5_run0 : Option (Grid 12) := box30485_7_gram5_run0Rows.map Grid.ofRows
private theorem box30485_7_gram5_run0_eq : (box30485_7_gram4_left.bind (run row30485Orientation.signs 8 0x95b795b692749254b76296a795747654)) = box30485_7_gram5_run0 := by decide +kernel

private theorem box30485_7_gram5_run : box30485_7_gram4_left.bind (run row30485Orientation.signs 8 0x95b795b692749254b76296a795747654) = box30485_7_gram5_run0 :=
  box30485_7_gram5_run0_eq

private def box30485_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram5_run0 0 0 5 6 (92983244685900) false).map Grid.toRows)
private def box30485_7_gram5_left : Option (Grid 12) := box30485_7_gram5_leftRows.map Grid.ofRows
private theorem box30485_7_gram5_left_eq : splitChild? row30485Orientation.signs box30485_7_gram5_run0 0 0 5 6 (92983244685900) false = box30485_7_gram5_left := by decide +kernel

private def box30485_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram5_run0 0 0 5 6 (92983244685900) true).map Grid.toRows)
private def box30485_7_gram5_right : Option (Grid 12) := box30485_7_gram5_rightRows.map Grid.ofRows
private theorem box30485_7_gram5_right_eq : splitChild? row30485Orientation.signs box30485_7_gram5_run0 0 0 5 6 (92983244685900) true = box30485_7_gram5_right := by decide +kernel

private def box30485_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram5_left.bind (run row30485Orientation.signs 32 0x53a8a3975397a395a5749574a9649754754253a895b796a7539742b696b5b7957495b475a3759574a964a56497549654754274b995b754b642b6b465b497b475b762b7a9b765b265))).map Grid.toRows)
private def box30485_7_gram6_run0 : Option (Grid 12) := box30485_7_gram6_run0Rows.map Grid.ofRows
private theorem box30485_7_gram6_run0_eq : (box30485_7_gram5_left.bind (run row30485Orientation.signs 32 0x53a8a3975397a395a5749574a9649754754253a895b796a7539742b696b5b7957495b475a3759574a964a56497549654754274b995b754b642b6b465b497b475b762b7a9b765b265)) = box30485_7_gram6_run0 := by decide +kernel

private def box30485_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram6_run0.bind (run row30485Orientation.signs 4 0x53a8a3975397a395))).map Grid.toRows)
private def box30485_7_gram6_run32 : Option (Grid 12) := box30485_7_gram6_run32Rows.map Grid.ofRows
private theorem box30485_7_gram6_run32_eq : (box30485_7_gram6_run0.bind (run row30485Orientation.signs 4 0x53a8a3975397a395)) = box30485_7_gram6_run32 := by decide +kernel

private theorem box30485_7_gram6_run : box30485_7_gram5_left.bind (run row30485Orientation.signs 36 0x53a8a3975397a395a5749574a9649754754253a895b796a7539742b696b5b7957495b475a3759574a964a56497549654754274b995b754b642b6b465b497b475b762b7a9b765b265) = box30485_7_gram6_run32 :=
  run_from_eq row30485Orientation.signs 32 4 0x53a8a3975397a395a5749574a9649754754253a895b796a7539742b696b5b7957495b475a3759574a964a56497549654754274b995b754b642b6b465b497b475b762b7a9b765b265 box30485_7_gram6_run0_eq (box30485_7_gram6_run32_eq)

def box30485_7_gram6 : Tree 12 := .close 36 0x53a8a3975397a395a5749574a9649754754253a895b796a7539742b696b5b7957495b475a3759574a964a56497549654754274b995b754b642b6b465b497b475b762b7a9b765b265
private theorem box30485_7_gram6_checked : box30485_7_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30485_7_gram6_run (by decide +kernel)

private def box30485_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram5_right.bind (run row30485Orientation.signs 19 0x52b6b29696b59574927496b295b2749296527542b2a9a297429795b692b696b5b26595747562))).map Grid.toRows)
private def box30485_7_gram7_run0 : Option (Grid 12) := box30485_7_gram7_run0Rows.map Grid.ofRows
private theorem box30485_7_gram7_run0_eq : (box30485_7_gram5_right.bind (run row30485Orientation.signs 19 0x52b6b29696b59574927496b295b2749296527542b2a9a297429795b692b696b5b26595747562)) = box30485_7_gram7_run0 := by decide +kernel

private theorem box30485_7_gram7_run : box30485_7_gram5_right.bind (run row30485Orientation.signs 19 0x52b6b29696b59574927496b295b2749296527542b2a9a297429795b692b696b5b26595747562) = box30485_7_gram7_run0 :=
  box30485_7_gram7_run0_eq

def box30485_7_gram7 : Tree 12 := .close 19 0x52b6b29696b59574927496b295b2749296527542b2a9a297429795b692b696b5b26595747562
private theorem box30485_7_gram7_checked : box30485_7_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30485_7_gram7_run (by decide +kernel)

def box30485_7_gram5 : Tree 12 := .split 8 0x95b795b692749254b76296a795747654 5 6 (92983244685900) box30485_7_gram6 box30485_7_gram7
private theorem box30485_7_gram5_checked : box30485_7_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_7_gram5_run box30485_7_gram5_left_eq box30485_7_gram5_right_eq box30485_7_gram6_checked box30485_7_gram7_checked

private def box30485_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram4_right.bind (run row30485Orientation.signs 25 0x5074705440527541504171204075507470544072547174517541712070544072216074502150605250414072705440515041))).map Grid.toRows)
private def box30485_7_gram8_run0 : Option (Grid 12) := box30485_7_gram8_run0Rows.map Grid.ofRows
private theorem box30485_7_gram8_run0_eq : (box30485_7_gram4_right.bind (run row30485Orientation.signs 25 0x5074705440527541504171204075507470544072547174517541712070544072216074502150605250414072705440515041)) = box30485_7_gram8_run0 := by decide +kernel

private theorem box30485_7_gram8_run : box30485_7_gram4_right.bind (run row30485Orientation.signs 25 0x5074705440527541504171204075507470544072547174517541712070544072216074502150605250414072705440515041) = box30485_7_gram8_run0 :=
  box30485_7_gram8_run0_eq

def box30485_7_gram8 : Tree 12 := .close 25 0x5074705440527541504171204075507470544072547174517541712070544072216074502150605250414072705440515041
private theorem box30485_7_gram8_checked : box30485_7_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30485_7_gram8_run (by decide +kernel)

def box30485_7_gram4 : Tree 12 := .split 1 0xb265 4 5 (60350063063017) box30485_7_gram5 box30485_7_gram8
private theorem box30485_7_gram4_checked : box30485_7_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_7_gram4_run box30485_7_gram4_left_eq box30485_7_gram4_right_eq box30485_7_gram5_checked box30485_7_gram8_checked

def box30485_7_gram2 : Tree 12 := .split 0 0x0 5 6 (70500901578604) box30485_7_gram3 box30485_7_gram4
private theorem box30485_7_gram2_checked : box30485_7_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_7_gram2_run box30485_7_gram2_left_eq box30485_7_gram2_right_eq box30485_7_gram3_checked box30485_7_gram4_checked

private def box30485_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram1_right.bind (run row30485Orientation.signs 4 0x7420706540515041))).map Grid.toRows)
private def box30485_7_gram9_run0 : Option (Grid 12) := box30485_7_gram9_run0Rows.map Grid.ofRows
private theorem box30485_7_gram9_run0_eq : (box30485_7_gram1_right.bind (run row30485Orientation.signs 4 0x7420706540515041)) = box30485_7_gram9_run0 := by decide +kernel

private theorem box30485_7_gram9_run : box30485_7_gram1_right.bind (run row30485Orientation.signs 4 0x7420706540515041) = box30485_7_gram9_run0 :=
  box30485_7_gram9_run0_eq

def box30485_7_gram9 : Tree 12 := .close 4 0x7420706540515041
private theorem box30485_7_gram9_checked : box30485_7_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_7_gram9_run (by decide +kernel)

def box30485_7_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (99553524653255) box30485_7_gram2 box30485_7_gram9
private theorem box30485_7_gram1_checked : box30485_7_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_7_gram1_run box30485_7_gram1_left_eq box30485_7_gram1_right_eq box30485_7_gram2_checked box30485_7_gram9_checked

private def box30485_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461))).map Grid.toRows)
private def box30485_7_gram10_run0 : Option (Grid 12) := box30485_7_gram10_run0Rows.map Grid.ofRows
private theorem box30485_7_gram10_run0_eq : (box30485_7_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461)) = box30485_7_gram10_run0 := by decide +kernel

private theorem box30485_7_gram10_run : box30485_7_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461) = box30485_7_gram10_run0 :=
  box30485_7_gram10_run0_eq

private def box30485_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram10_run0 0 0 4 5 (77338089438719) false).map Grid.toRows)
private def box30485_7_gram10_left : Option (Grid 12) := box30485_7_gram10_leftRows.map Grid.ofRows
private theorem box30485_7_gram10_left_eq : splitChild? row30485Orientation.signs box30485_7_gram10_run0 0 0 4 5 (77338089438719) false = box30485_7_gram10_left := by decide +kernel

private def box30485_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram10_run0 0 0 4 5 (77338089438719) true).map Grid.toRows)
private def box30485_7_gram10_right : Option (Grid 12) := box30485_7_gram10_rightRows.map Grid.ofRows
private theorem box30485_7_gram10_right_eq : splitChild? row30485Orientation.signs box30485_7_gram10_run0 0 0 4 5 (77338089438719) true = box30485_7_gram10_right := by decide +kernel

private def box30485_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram10_left.bind (run row30485Orientation.signs 14 0x95b6925496a776949574756296a7769496a7769496a7769496a765a4))).map Grid.toRows)
private def box30485_7_gram11_run0 : Option (Grid 12) := box30485_7_gram11_run0Rows.map Grid.ofRows
private theorem box30485_7_gram11_run0_eq : (box30485_7_gram10_left.bind (run row30485Orientation.signs 14 0x95b6925496a776949574756296a7769496a7769496a7769496a765a4)) = box30485_7_gram11_run0 := by decide +kernel

private theorem box30485_7_gram11_run : box30485_7_gram10_left.bind (run row30485Orientation.signs 14 0x95b6925496a776949574756296a7769496a7769496a7769496a765a4) = box30485_7_gram11_run0 :=
  box30485_7_gram11_run0_eq

private def box30485_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram11_run0 0 0 5 6 (144627156195655) false).map Grid.toRows)
private def box30485_7_gram11_left : Option (Grid 12) := box30485_7_gram11_leftRows.map Grid.ofRows
private theorem box30485_7_gram11_left_eq : splitChild? row30485Orientation.signs box30485_7_gram11_run0 0 0 5 6 (144627156195655) false = box30485_7_gram11_left := by decide +kernel

private def box30485_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_7_gram11_run0 0 0 5 6 (144627156195655) true).map Grid.toRows)
private def box30485_7_gram11_right : Option (Grid 12) := box30485_7_gram11_rightRows.map Grid.ofRows
private theorem box30485_7_gram11_right_eq : splitChild? row30485Orientation.signs box30485_7_gram11_run0 0 0 5 6 (144627156195655) true = box30485_7_gram11_right := by decide +kernel

private def box30485_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram11_left.bind (run row30485Orientation.signs 12 0x42b942979274b4a2749292ba92a7a29792b696b5a2b5b265))).map Grid.toRows)
private def box30485_7_gram12_run0 : Option (Grid 12) := box30485_7_gram12_run0Rows.map Grid.ofRows
private theorem box30485_7_gram12_run0_eq : (box30485_7_gram11_left.bind (run row30485Orientation.signs 12 0x42b942979274b4a2749292ba92a7a29792b696b5a2b5b265)) = box30485_7_gram12_run0 := by decide +kernel

private theorem box30485_7_gram12_run : box30485_7_gram11_left.bind (run row30485Orientation.signs 12 0x42b942979274b4a2749292ba92a7a29792b696b5a2b5b265) = box30485_7_gram12_run0 :=
  box30485_7_gram12_run0_eq

def box30485_7_gram12 : Tree 12 := .close 12 0x42b942979274b4a2749292ba92a7a29792b696b5a2b5b265
private theorem box30485_7_gram12_checked : box30485_7_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30485_7_gram12_run (by decide +kernel)

private def box30485_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram11_right.bind (run row30485Orientation.signs 2 0x82108165))).map Grid.toRows)
private def box30485_7_gram13_run0 : Option (Grid 12) := box30485_7_gram13_run0Rows.map Grid.ofRows
private theorem box30485_7_gram13_run0_eq : (box30485_7_gram11_right.bind (run row30485Orientation.signs 2 0x82108165)) = box30485_7_gram13_run0 := by decide +kernel

private theorem box30485_7_gram13_run : box30485_7_gram11_right.bind (run row30485Orientation.signs 2 0x82108165) = box30485_7_gram13_run0 :=
  box30485_7_gram13_run0_eq

def box30485_7_gram13 : Tree 12 := .close 2 0x82108165
private theorem box30485_7_gram13_checked : box30485_7_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30485_7_gram13_run (by decide +kernel)

def box30485_7_gram11 : Tree 12 := .split 14 0x95b6925496a776949574756296a7769496a7769496a7769496a765a4 5 6 (144627156195655) box30485_7_gram12 box30485_7_gram13
private theorem box30485_7_gram11_checked : box30485_7_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30485_7_gram11_run box30485_7_gram11_left_eq box30485_7_gram11_right_eq box30485_7_gram12_checked box30485_7_gram13_checked

private def box30485_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_7_gram10_right.bind (run row30485Orientation.signs 8 0xa2b9a29792b6b26565a4927496549254))).map Grid.toRows)
private def box30485_7_gram14_run0 : Option (Grid 12) := box30485_7_gram14_run0Rows.map Grid.ofRows
private theorem box30485_7_gram14_run0_eq : (box30485_7_gram10_right.bind (run row30485Orientation.signs 8 0xa2b9a29792b6b26565a4927496549254)) = box30485_7_gram14_run0 := by decide +kernel

private theorem box30485_7_gram14_run : box30485_7_gram10_right.bind (run row30485Orientation.signs 8 0xa2b9a29792b6b26565a4927496549254) = box30485_7_gram14_run0 :=
  box30485_7_gram14_run0_eq

def box30485_7_gram14 : Tree 12 := .close 8 0xa2b9a29792b6b26565a4927496549254
private theorem box30485_7_gram14_checked : box30485_7_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30485_7_gram14_run (by decide +kernel)

def box30485_7_gram10 : Tree 12 := .split 2 0x76a55461 4 5 (77338089438719) box30485_7_gram11 box30485_7_gram14
private theorem box30485_7_gram10_checked : box30485_7_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_7_gram10_run box30485_7_gram10_left_eq box30485_7_gram10_right_eq box30485_7_gram11_checked box30485_7_gram14_checked

def box30485_7_gram0 : Tree 12 := .split 1 0xa274 5 6 (115465587793197) box30485_7_gram1 box30485_7_gram10
private theorem box30485_7_gram0_checked : box30485_7_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_7_start = true :=
  Tree.checkToFrom_split_eq box30485_7_gram0_run box30485_7_gram0_left_eq box30485_7_gram0_right_eq box30485_7_gram1_checked box30485_7_gram10_checked

def box30485_7 : CoherenceTree 12 := .box box30485_7_gram0

theorem box30485_7_checked : box30485_7.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30485_7_gram0)
    box30485_7_start_eq box30485_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
