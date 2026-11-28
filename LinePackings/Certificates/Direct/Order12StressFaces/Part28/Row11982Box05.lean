module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11982_5_start : Option (Grid 12) := box11982_5_startRows.map Grid.ofRows
private theorem box11982_5_start_eq : (some (angleStart row11982Pattern row11982Cuts (205635062673177, 206004498580110))) = box11982_5_start := by decide +kernel

private def box11982_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_start.bind (run row11982Orientation.signs 12 0x703260322130327692b5b2637632b2763276763240313270))).map Grid.toRows)
private def box11982_5_gram0_run0 : Option (Grid 12) := box11982_5_gram0_run0Rows.map Grid.ofRows
private theorem box11982_5_gram0_run0_eq : (box11982_5_start.bind (run row11982Orientation.signs 12 0x703260322130327692b5b2637632b2763276763240313270)) = box11982_5_gram0_run0 := by decide +kernel

private theorem box11982_5_gram0_run : box11982_5_start.bind (run row11982Orientation.signs 12 0x703260322130327692b5b2637632b2763276763240313270) = box11982_5_gram0_run0 :=
  box11982_5_gram0_run0_eq

private def box11982_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram0_run0 0 0 0 5 (112494026408898) false).map Grid.toRows)
private def box11982_5_gram0_left : Option (Grid 12) := box11982_5_gram0_leftRows.map Grid.ofRows
private theorem box11982_5_gram0_left_eq : splitChild? row11982Orientation.signs box11982_5_gram0_run0 0 0 0 5 (112494026408898) false = box11982_5_gram0_left := by decide +kernel

private def box11982_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram0_run0 0 0 0 5 (112494026408898) true).map Grid.toRows)
private def box11982_5_gram0_right : Option (Grid 12) := box11982_5_gram0_rightRows.map Grid.ofRows
private theorem box11982_5_gram0_right_eq : splitChild? row11982Orientation.signs box11982_5_gram0_run0 0 0 0 5 (112494026408898) true = box11982_5_gram0_right := by decide +kernel

private theorem box11982_5_gram1_run : box11982_5_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram0_left

private def box11982_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram0_left 0 0 3 5 (-127459561297801) false).map Grid.toRows)
private def box11982_5_gram1_left : Option (Grid 12) := box11982_5_gram1_leftRows.map Grid.ofRows
private theorem box11982_5_gram1_left_eq : splitChild? row11982Orientation.signs box11982_5_gram0_left 0 0 3 5 (-127459561297801) false = box11982_5_gram1_left := by decide +kernel

private def box11982_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram0_left 0 0 3 5 (-127459561297801) true).map Grid.toRows)
private def box11982_5_gram1_right : Option (Grid 12) := box11982_5_gram1_rightRows.map Grid.ofRows
private theorem box11982_5_gram1_right_eq : splitChild? row11982Orientation.signs box11982_5_gram0_left 0 0 3 5 (-127459561297801) true = box11982_5_gram1_right := by decide +kernel

private theorem box11982_5_gram2_run : box11982_5_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram1_left

private def box11982_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram1_left 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11982_5_gram2_left : Option (Grid 12) := box11982_5_gram2_leftRows.map Grid.ofRows
private theorem box11982_5_gram2_left_eq : splitChild? row11982Orientation.signs box11982_5_gram1_left 0 0 0 5 (65738790323292) false = box11982_5_gram2_left := by decide +kernel

private def box11982_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram1_left 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11982_5_gram2_right : Option (Grid 12) := box11982_5_gram2_rightRows.map Grid.ofRows
private theorem box11982_5_gram2_right_eq : splitChild? row11982Orientation.signs box11982_5_gram1_left 0 0 0 5 (65738790323292) true = box11982_5_gram2_right := by decide +kernel

private theorem box11982_5_gram3_run : box11982_5_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram2_left

private def box11982_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram2_left 0 0 3 5 (-166732029938956) false).map Grid.toRows)
private def box11982_5_gram3_left : Option (Grid 12) := box11982_5_gram3_leftRows.map Grid.ofRows
private theorem box11982_5_gram3_left_eq : splitChild? row11982Orientation.signs box11982_5_gram2_left 0 0 3 5 (-166732029938956) false = box11982_5_gram3_left := by decide +kernel

private def box11982_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram2_left 0 0 3 5 (-166732029938956) true).map Grid.toRows)
private def box11982_5_gram3_right : Option (Grid 12) := box11982_5_gram3_rightRows.map Grid.ofRows
private theorem box11982_5_gram3_right_eq : splitChild? row11982Orientation.signs box11982_5_gram2_left 0 0 3 5 (-166732029938956) true = box11982_5_gram3_right := by decide +kernel

private def box11982_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250))).map Grid.toRows)
private def box11982_5_gram4_run0 : Option (Grid 12) := box11982_5_gram4_run0Rows.map Grid.ofRows
private theorem box11982_5_gram4_run0_eq : (box11982_5_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250)) = box11982_5_gram4_run0 := by decide +kernel

private theorem box11982_5_gram4_run : box11982_5_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250) = box11982_5_gram4_run0 :=
  box11982_5_gram4_run0_eq

private def box11982_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram4_run0 0 0 0 5 (41171410526733) false).map Grid.toRows)
private def box11982_5_gram4_left : Option (Grid 12) := box11982_5_gram4_leftRows.map Grid.ofRows
private theorem box11982_5_gram4_left_eq : splitChild? row11982Orientation.signs box11982_5_gram4_run0 0 0 0 5 (41171410526733) false = box11982_5_gram4_left := by decide +kernel

private def box11982_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram4_run0 0 0 0 5 (41171410526733) true).map Grid.toRows)
private def box11982_5_gram4_right : Option (Grid 12) := box11982_5_gram4_rightRows.map Grid.ofRows
private theorem box11982_5_gram4_right_eq : splitChild? row11982Orientation.signs box11982_5_gram4_run0 0 0 0 5 (41171410526733) true = box11982_5_gram4_right := by decide +kernel

private def box11982_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram4_left.bind (run row11982Orientation.signs 21 0x40a1a075a15470838753a253a05354a1531051a4a154a1838150a3755132213096b55183653270323250))).map Grid.toRows)
private def box11982_5_gram5_run0 : Option (Grid 12) := box11982_5_gram5_run0Rows.map Grid.ofRows
private theorem box11982_5_gram5_run0_eq : (box11982_5_gram4_left.bind (run row11982Orientation.signs 21 0x40a1a075a15470838753a253a05354a1531051a4a154a1838150a3755132213096b55183653270323250)) = box11982_5_gram5_run0 := by decide +kernel

private theorem box11982_5_gram5_run : box11982_5_gram4_left.bind (run row11982Orientation.signs 21 0x40a1a075a15470838753a253a05354a1531051a4a154a1838150a3755132213096b55183653270323250) = box11982_5_gram5_run0 :=
  box11982_5_gram5_run0_eq

private def box11982_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram5_run0 0 0 3 5 (-185303872182704) false).map Grid.toRows)
private def box11982_5_gram5_left : Option (Grid 12) := box11982_5_gram5_leftRows.map Grid.ofRows
private theorem box11982_5_gram5_left_eq : splitChild? row11982Orientation.signs box11982_5_gram5_run0 0 0 3 5 (-185303872182704) false = box11982_5_gram5_left := by decide +kernel

private def box11982_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram5_run0 0 0 3 5 (-185303872182704) true).map Grid.toRows)
private def box11982_5_gram5_right : Option (Grid 12) := box11982_5_gram5_rightRows.map Grid.ofRows
private theorem box11982_5_gram5_right_eq : splitChild? row11982Orientation.signs box11982_5_gram5_run0 0 0 3 5 (-185303872182704) true = box11982_5_gram5_right := by decide +kernel

private def box11982_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram6_run0 : Option (Grid 12) := box11982_5_gram6_run0Rows.map Grid.ofRows
private theorem box11982_5_gram6_run0_eq : (box11982_5_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram6_run0 := by decide +kernel

private theorem box11982_5_gram6_run : box11982_5_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram6_run0 :=
  box11982_5_gram6_run0_eq

def box11982_5_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram6_checked : box11982_5_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram6_run (by decide +kernel)

private def box11982_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram5_right.bind (run row11982Orientation.signs 32 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a19651a05190519041619872a542a5a87591a451a487a3a183a253a053613240a1915081502150613063a89085a875a3758275a0755183708380738753a6529041))).map Grid.toRows)
private def box11982_5_gram7_run0 : Option (Grid 12) := box11982_5_gram7_run0Rows.map Grid.ofRows
private theorem box11982_5_gram7_run0_eq : (box11982_5_gram5_right.bind (run row11982Orientation.signs 32 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a19651a05190519041619872a542a5a87591a451a487a3a183a253a053613240a1915081502150613063a89085a875a3758275a0755183708380738753a6529041)) = box11982_5_gram7_run0 := by decide +kernel

private def box11982_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram7_run0.bind (run row11982Orientation.signs 21 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1))).map Grid.toRows)
private def box11982_5_gram7_run32 : Option (Grid 12) := box11982_5_gram7_run32Rows.map Grid.ofRows
private theorem box11982_5_gram7_run32_eq : (box11982_5_gram7_run0.bind (run row11982Orientation.signs 21 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1)) = box11982_5_gram7_run32 := by decide +kernel

private theorem box11982_5_gram7_run : box11982_5_gram5_right.bind (run row11982Orientation.signs 53 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a19651a05190519041619872a542a5a87591a451a487a3a183a253a053613240a1915081502150613063a89085a875a3758275a0755183708380738753a6529041) = box11982_5_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 21 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a19651a05190519041619872a542a5a87591a451a487a3a183a253a053613240a1915081502150613063a89085a875a3758275a0755183708380738753a6529041 box11982_5_gram7_run0_eq (box11982_5_gram7_run32_eq)

def box11982_5_gram7 : Tree 12 := .close 53 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a19651a05190519041619872a542a5a87591a451a487a3a183a253a053613240a1915081502150613063a89085a875a3758275a0755183708380738753a6529041
private theorem box11982_5_gram7_checked : box11982_5_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram7_run (by decide +kernel)

def box11982_5_gram5 : Tree 12 := .split 21 0x40a1a075a15470838753a253a05354a1531051a4a154a1838150a3755132213096b55183653270323250 3 5 (-185303872182704) box11982_5_gram6 box11982_5_gram7
private theorem box11982_5_gram5_checked : box11982_5_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram5_run box11982_5_gram5_left_eq box11982_5_gram5_right_eq box11982_5_gram6_checked box11982_5_gram7_checked

private def box11982_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram8_run0 : Option (Grid 12) := box11982_5_gram8_run0Rows.map Grid.ofRows
private theorem box11982_5_gram8_run0_eq : (box11982_5_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram8_run0 := by decide +kernel

private theorem box11982_5_gram8_run : box11982_5_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram8_run0 :=
  box11982_5_gram8_run0_eq

def box11982_5_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram8_checked : box11982_5_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram8_run (by decide +kernel)

def box11982_5_gram4 : Tree 12 := .split 4 0x8170875370323250 0 5 (41171410526733) box11982_5_gram5 box11982_5_gram8
private theorem box11982_5_gram4_checked : box11982_5_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram4_run box11982_5_gram4_left_eq box11982_5_gram4_right_eq box11982_5_gram5_checked box11982_5_gram8_checked

private theorem box11982_5_gram9_run : box11982_5_gram3_right.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram3_right :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram3_right

private def box11982_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram3_right 0 0 0 5 (42361172280489) false).map Grid.toRows)
private def box11982_5_gram9_left : Option (Grid 12) := box11982_5_gram9_leftRows.map Grid.ofRows
private theorem box11982_5_gram9_left_eq : splitChild? row11982Orientation.signs box11982_5_gram3_right 0 0 0 5 (42361172280489) false = box11982_5_gram9_left := by decide +kernel

private def box11982_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram3_right 0 0 0 5 (42361172280489) true).map Grid.toRows)
private def box11982_5_gram9_right : Option (Grid 12) := box11982_5_gram9_rightRows.map Grid.ofRows
private theorem box11982_5_gram9_right_eq : splitChild? row11982Orientation.signs box11982_5_gram3_right 0 0 0 5 (42361172280489) true = box11982_5_gram9_right := by decide +kernel

private def box11982_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram9_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_5_gram10_run0 : Option (Grid 12) := box11982_5_gram10_run0Rows.map Grid.ofRows
private theorem box11982_5_gram10_run0_eq : (box11982_5_gram9_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_5_gram10_run0 := by decide +kernel

private theorem box11982_5_gram10_run : box11982_5_gram9_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_5_gram10_run0 :=
  box11982_5_gram10_run0_eq

private def box11982_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram10_run0 0 0 3 5 (-147095795618379) false).map Grid.toRows)
private def box11982_5_gram10_left : Option (Grid 12) := box11982_5_gram10_leftRows.map Grid.ofRows
private theorem box11982_5_gram10_left_eq : splitChild? row11982Orientation.signs box11982_5_gram10_run0 0 0 3 5 (-147095795618379) false = box11982_5_gram10_left := by decide +kernel

private def box11982_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram10_run0 0 0 3 5 (-147095795618379) true).map Grid.toRows)
private def box11982_5_gram10_right : Option (Grid 12) := box11982_5_gram10_rightRows.map Grid.ofRows
private theorem box11982_5_gram10_right_eq : splitChild? row11982Orientation.signs box11982_5_gram10_run0 0 0 3 5 (-147095795618379) true = box11982_5_gram10_right := by decide +kernel

private def box11982_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram10_left.bind (run row11982Orientation.signs 32 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a1838150215051a4a18380735132703281502130321021502130321051a4a183904181502150928691a451a4a1838172613021309687a985a875a37582758273875332505130))).map Grid.toRows)
private def box11982_5_gram11_run0 : Option (Grid 12) := box11982_5_gram11_run0Rows.map Grid.ofRows
private theorem box11982_5_gram11_run0_eq : (box11982_5_gram10_left.bind (run row11982Orientation.signs 32 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a1838150215051a4a18380735132703281502130321021502130321051a4a183904181502150928691a451a4a1838172613021309687a985a875a37582758273875332505130)) = box11982_5_gram11_run0 := by decide +kernel

private def box11982_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram11_run0.bind (run row11982Orientation.signs 32 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a18381502150))).map Grid.toRows)
private def box11982_5_gram11_run32 : Option (Grid 12) := box11982_5_gram11_run32Rows.map Grid.ofRows
private theorem box11982_5_gram11_run32_eq : (box11982_5_gram11_run0.bind (run row11982Orientation.signs 32 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a18381502150)) = box11982_5_gram11_run32 := by decide +kernel

private def box11982_5_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram11_run32.bind (run row11982Orientation.signs 31 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130))).map Grid.toRows)
private def box11982_5_gram11_run64 : Option (Grid 12) := box11982_5_gram11_run64Rows.map Grid.ofRows
private theorem box11982_5_gram11_run64_eq : (box11982_5_gram11_run32.bind (run row11982Orientation.signs 31 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130)) = box11982_5_gram11_run64 := by decide +kernel

private theorem box11982_5_gram11_run : box11982_5_gram10_left.bind (run row11982Orientation.signs 95 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a1838150215051a4a18380735132703281502130321021502130321051a4a183904181502150928691a451a4a1838172613021309687a985a875a37582758273875332505130) = box11982_5_gram11_run64 :=
  run_from_eq row11982Orientation.signs 32 63 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a1838150215051a4a18380735132703281502130321021502130321051a4a183904181502150928691a451a4a1838172613021309687a985a875a37582758273875332505130 box11982_5_gram11_run0_eq (run_from_eq row11982Orientation.signs 32 31 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a18381502150 box11982_5_gram11_run32_eq (box11982_5_gram11_run64_eq))

private def box11982_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram11_run64 0 0 0 5 (30672363259087) false).map Grid.toRows)
private def box11982_5_gram11_left : Option (Grid 12) := box11982_5_gram11_leftRows.map Grid.ofRows
private theorem box11982_5_gram11_left_eq : splitChild? row11982Orientation.signs box11982_5_gram11_run64 0 0 0 5 (30672363259087) false = box11982_5_gram11_left := by decide +kernel

private def box11982_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram11_run64 0 0 0 5 (30672363259087) true).map Grid.toRows)
private def box11982_5_gram11_right : Option (Grid 12) := box11982_5_gram11_rightRows.map Grid.ofRows
private theorem box11982_5_gram11_right_eq : splitChild? row11982Orientation.signs box11982_5_gram11_run64 0 0 0 5 (30672363259087) true = box11982_5_gram11_right := by decide +kernel

private def box11982_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram11_left.bind (run row11982Orientation.signs 19 0x9362923193219350925091502130321090b5b09591a4a183b052905190419150815021505120))).map Grid.toRows)
private def box11982_5_gram12_run0 : Option (Grid 12) := box11982_5_gram12_run0Rows.map Grid.ofRows
private theorem box11982_5_gram12_run0_eq : (box11982_5_gram11_left.bind (run row11982Orientation.signs 19 0x9362923193219350925091502130321090b5b09591a4a183b052905190419150815021505120)) = box11982_5_gram12_run0 := by decide +kernel

private theorem box11982_5_gram12_run : box11982_5_gram11_left.bind (run row11982Orientation.signs 19 0x9362923193219350925091502130321090b5b09591a4a183b052905190419150815021505120) = box11982_5_gram12_run0 :=
  box11982_5_gram12_run0_eq

def box11982_5_gram12 : Tree 12 := .close 19 0x9362923193219350925091502130321090b5b09591a4a183b052905190419150815021505120
private theorem box11982_5_gram12_checked : box11982_5_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram12_run (by decide +kernel)

private def box11982_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram11_right.bind (run row11982Orientation.signs 32 0xa164a15464a3a69364935493619351929362a65296529132439165719251a94192319321659095809350925091502130321061986132905190419150215021303210908591a451a4a1838073a253617276327032904191508150215051303210))).map Grid.toRows)
private def box11982_5_gram13_run0 : Option (Grid 12) := box11982_5_gram13_run0Rows.map Grid.ofRows
private theorem box11982_5_gram13_run0_eq : (box11982_5_gram11_right.bind (run row11982Orientation.signs 32 0xa164a15464a3a69364935493619351929362a65296529132439165719251a94192319321659095809350925091502130321061986132905190419150215021303210908591a451a4a1838073a253617276327032904191508150215051303210)) = box11982_5_gram13_run0 := by decide +kernel

private def box11982_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram13_run0.bind (run row11982Orientation.signs 16 0xa164a15464a3a69364935493619351929362a65296529132439165719251a941))).map Grid.toRows)
private def box11982_5_gram13_run32 : Option (Grid 12) := box11982_5_gram13_run32Rows.map Grid.ofRows
private theorem box11982_5_gram13_run32_eq : (box11982_5_gram13_run0.bind (run row11982Orientation.signs 16 0xa164a15464a3a69364935493619351929362a65296529132439165719251a941)) = box11982_5_gram13_run32 := by decide +kernel

private theorem box11982_5_gram13_run : box11982_5_gram11_right.bind (run row11982Orientation.signs 48 0xa164a15464a3a69364935493619351929362a65296529132439165719251a94192319321659095809350925091502130321061986132905190419150215021303210908591a451a4a1838073a253617276327032904191508150215051303210) = box11982_5_gram13_run32 :=
  run_from_eq row11982Orientation.signs 32 16 0xa164a15464a3a69364935493619351929362a65296529132439165719251a94192319321659095809350925091502130321061986132905190419150215021303210908591a451a4a1838073a253617276327032904191508150215051303210 box11982_5_gram13_run0_eq (box11982_5_gram13_run32_eq)

def box11982_5_gram13 : Tree 12 := .close 48 0xa164a15464a3a69364935493619351929362a65296529132439165719251a94192319321659095809350925091502130321061986132905190419150215021303210908591a451a4a1838073a253617276327032904191508150215051303210
private theorem box11982_5_gram13_checked : box11982_5_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram13_run (by decide +kernel)

def box11982_5_gram11 : Tree 12 := .split 95 0x908591a451a4a1839041915081502130321091a451a4a183807351327032904191508150215021303210908591a451a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a183807351327032815021502130321051a4a1838150215051a4a18380735132703281502130321021502130321051a4a183904181502150928691a451a4a1838172613021309687a985a875a37582758273875332505130 0 5 (30672363259087) box11982_5_gram12 box11982_5_gram13
private theorem box11982_5_gram11_checked : box11982_5_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram11_run box11982_5_gram11_left_eq box11982_5_gram11_right_eq box11982_5_gram12_checked box11982_5_gram13_checked

private def box11982_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram10_right.bind (run row11982Orientation.signs 29 0xa194a183a95393728172915292719721723021303210928691a4a18370538150215051309687a98597857085a875a37582755183827381738753))).map Grid.toRows)
private def box11982_5_gram14_run0 : Option (Grid 12) := box11982_5_gram14_run0Rows.map Grid.ofRows
private theorem box11982_5_gram14_run0_eq : (box11982_5_gram10_right.bind (run row11982Orientation.signs 29 0xa194a183a95393728172915292719721723021303210928691a4a18370538150215051309687a98597857085a875a37582755183827381738753)) = box11982_5_gram14_run0 := by decide +kernel

private theorem box11982_5_gram14_run : box11982_5_gram10_right.bind (run row11982Orientation.signs 29 0xa194a183a95393728172915292719721723021303210928691a4a18370538150215051309687a98597857085a875a37582755183827381738753) = box11982_5_gram14_run0 :=
  box11982_5_gram14_run0_eq

def box11982_5_gram14 : Tree 12 := .close 29 0xa194a183a95393728172915292719721723021303210928691a4a18370538150215051309687a98597857085a875a37582755183827381738753
private theorem box11982_5_gram14_checked : box11982_5_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram14_run (by decide +kernel)

def box11982_5_gram10 : Tree 12 := .split 1 0x5120 3 5 (-147095795618379) box11982_5_gram11 box11982_5_gram14
private theorem box11982_5_gram10_checked : box11982_5_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram10_run box11982_5_gram10_left_eq box11982_5_gram10_right_eq box11982_5_gram11_checked box11982_5_gram14_checked

private def box11982_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram9_right.bind (run row11982Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11982_5_gram15_run0 : Option (Grid 12) := box11982_5_gram15_run0Rows.map Grid.ofRows
private theorem box11982_5_gram15_run0_eq : (box11982_5_gram9_right.bind (run row11982Orientation.signs 1 0x6130)) = box11982_5_gram15_run0 := by decide +kernel

private theorem box11982_5_gram15_run : box11982_5_gram9_right.bind (run row11982Orientation.signs 1 0x6130) = box11982_5_gram15_run0 :=
  box11982_5_gram15_run0_eq

private def box11982_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram15_run0 0 0 3 5 (-147095795618379) false).map Grid.toRows)
private def box11982_5_gram15_left : Option (Grid 12) := box11982_5_gram15_leftRows.map Grid.ofRows
private theorem box11982_5_gram15_left_eq : splitChild? row11982Orientation.signs box11982_5_gram15_run0 0 0 3 5 (-147095795618379) false = box11982_5_gram15_left := by decide +kernel

private def box11982_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram15_run0 0 0 3 5 (-147095795618379) true).map Grid.toRows)
private def box11982_5_gram15_right : Option (Grid 12) := box11982_5_gram15_rightRows.map Grid.ofRows
private theorem box11982_5_gram15_right_eq : splitChild? row11982Orientation.signs box11982_5_gram15_run0 0 0 3 5 (-147095795618379) true = box11982_5_gram15_right := by decide +kernel

private def box11982_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram15_left.bind (run row11982Orientation.signs 32 0xa194a963a65296529152923165909580935090519041915090a440a12150928691a451a4a183a083a673a253a053607281509687a9859085a875a37582758175a1545183708382738173807387537032603232505130))).map Grid.toRows)
private def box11982_5_gram16_run0 : Option (Grid 12) := box11982_5_gram16_run0Rows.map Grid.ofRows
private theorem box11982_5_gram16_run0_eq : (box11982_5_gram15_left.bind (run row11982Orientation.signs 32 0xa194a963a65296529152923165909580935090519041915090a440a12150928691a451a4a183a083a673a253a053607281509687a9859085a875a37582758175a1545183708382738173807387537032603232505130)) = box11982_5_gram16_run0 := by decide +kernel

private def box11982_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram16_run0.bind (run row11982Orientation.signs 11 0xa194a963a65296529152923165909580935090519041))).map Grid.toRows)
private def box11982_5_gram16_run32 : Option (Grid 12) := box11982_5_gram16_run32Rows.map Grid.ofRows
private theorem box11982_5_gram16_run32_eq : (box11982_5_gram16_run0.bind (run row11982Orientation.signs 11 0xa194a963a65296529152923165909580935090519041)) = box11982_5_gram16_run32 := by decide +kernel

private theorem box11982_5_gram16_run : box11982_5_gram15_left.bind (run row11982Orientation.signs 43 0xa194a963a65296529152923165909580935090519041915090a440a12150928691a451a4a183a083a673a253a053607281509687a9859085a875a37582758175a1545183708382738173807387537032603232505130) = box11982_5_gram16_run32 :=
  run_from_eq row11982Orientation.signs 32 11 0xa194a963a65296529152923165909580935090519041915090a440a12150928691a451a4a183a083a673a253a053607281509687a9859085a875a37582758175a1545183708382738173807387537032603232505130 box11982_5_gram16_run0_eq (box11982_5_gram16_run32_eq)

def box11982_5_gram16 : Tree 12 := .close 43 0xa194a963a65296529152923165909580935090519041915090a440a12150928691a451a4a183a083a673a253a053607281509687a9859085a875a37582758175a1545183708382738173807387537032603232505130
private theorem box11982_5_gram16_checked : box11982_5_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram16_run (by decide +kernel)

private def box11982_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram15_right.bind (run row11982Orientation.signs 16 0x9172928691a4a183518381709687a98597857085a875a3758275708382738753))).map Grid.toRows)
private def box11982_5_gram17_run0 : Option (Grid 12) := box11982_5_gram17_run0Rows.map Grid.ofRows
private theorem box11982_5_gram17_run0_eq : (box11982_5_gram15_right.bind (run row11982Orientation.signs 16 0x9172928691a4a183518381709687a98597857085a875a3758275708382738753)) = box11982_5_gram17_run0 := by decide +kernel

private theorem box11982_5_gram17_run : box11982_5_gram15_right.bind (run row11982Orientation.signs 16 0x9172928691a4a183518381709687a98597857085a875a3758275708382738753) = box11982_5_gram17_run0 :=
  box11982_5_gram17_run0_eq

private def box11982_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram17_run0 0 0 0 5 (54049981301890) false).map Grid.toRows)
private def box11982_5_gram17_left : Option (Grid 12) := box11982_5_gram17_leftRows.map Grid.ofRows
private theorem box11982_5_gram17_left_eq : splitChild? row11982Orientation.signs box11982_5_gram17_run0 0 0 0 5 (54049981301890) false = box11982_5_gram17_left := by decide +kernel

private def box11982_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram17_run0 0 0 0 5 (54049981301890) true).map Grid.toRows)
private def box11982_5_gram17_right : Option (Grid 12) := box11982_5_gram17_rightRows.map Grid.ofRows
private theorem box11982_5_gram17_right_eq : splitChild? row11982Orientation.signs box11982_5_gram17_run0 0 0 0 5 (54049981301890) true = box11982_5_gram17_right := by decide +kernel

private def box11982_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram17_left.bind (run row11982Orientation.signs 27 0x953232919231932195809350915021303210219591a4a1839271905190419150815051302130908591a451a4a1839041325081505130))).map Grid.toRows)
private def box11982_5_gram18_run0 : Option (Grid 12) := box11982_5_gram18_run0Rows.map Grid.ofRows
private theorem box11982_5_gram18_run0_eq : (box11982_5_gram17_left.bind (run row11982Orientation.signs 27 0x953232919231932195809350915021303210219591a4a1839271905190419150815051302130908591a451a4a1839041325081505130)) = box11982_5_gram18_run0 := by decide +kernel

private theorem box11982_5_gram18_run : box11982_5_gram17_left.bind (run row11982Orientation.signs 27 0x953232919231932195809350915021303210219591a4a1839271905190419150815051302130908591a451a4a1839041325081505130) = box11982_5_gram18_run0 :=
  box11982_5_gram18_run0_eq

def box11982_5_gram18 : Tree 12 := .close 27 0x953232919231932195809350915021303210219591a4a1839271905190419150815051302130908591a451a4a1839041325081505130
private theorem box11982_5_gram18_checked : box11982_5_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram18_run (by decide +kernel)

private def box11982_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram17_right.bind (run row11982Orientation.signs 25 0x61986197968791a4a1947183a9538153519293729152613292719721617021503210219591a451a4a1839271815021505130))).map Grid.toRows)
private def box11982_5_gram19_run0 : Option (Grid 12) := box11982_5_gram19_run0Rows.map Grid.ofRows
private theorem box11982_5_gram19_run0_eq : (box11982_5_gram17_right.bind (run row11982Orientation.signs 25 0x61986197968791a4a1947183a9538153519293729152613292719721617021503210219591a451a4a1839271815021505130)) = box11982_5_gram19_run0 := by decide +kernel

private theorem box11982_5_gram19_run : box11982_5_gram17_right.bind (run row11982Orientation.signs 25 0x61986197968791a4a1947183a9538153519293729152613292719721617021503210219591a451a4a1839271815021505130) = box11982_5_gram19_run0 :=
  box11982_5_gram19_run0_eq

def box11982_5_gram19 : Tree 12 := .close 25 0x61986197968791a4a1947183a9538153519293729152613292719721617021503210219591a451a4a1839271815021505130
private theorem box11982_5_gram19_checked : box11982_5_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram19_run (by decide +kernel)

def box11982_5_gram17 : Tree 12 := .split 16 0x9172928691a4a183518381709687a98597857085a875a3758275708382738753 0 5 (54049981301890) box11982_5_gram18 box11982_5_gram19
private theorem box11982_5_gram17_checked : box11982_5_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram17_run box11982_5_gram17_left_eq box11982_5_gram17_right_eq box11982_5_gram18_checked box11982_5_gram19_checked

def box11982_5_gram15 : Tree 12 := .split 1 0x6130 3 5 (-147095795618379) box11982_5_gram16 box11982_5_gram17
private theorem box11982_5_gram15_checked : box11982_5_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram15_run box11982_5_gram15_left_eq box11982_5_gram15_right_eq box11982_5_gram16_checked box11982_5_gram17_checked

def box11982_5_gram9 : Tree 12 := .split 0 0x0 0 5 (42361172280489) box11982_5_gram10 box11982_5_gram15
private theorem box11982_5_gram9_checked : box11982_5_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram9_run box11982_5_gram9_left_eq box11982_5_gram9_right_eq box11982_5_gram10_checked box11982_5_gram15_checked

def box11982_5_gram3 : Tree 12 := .split 0 0x0 3 5 (-166732029938956) box11982_5_gram4 box11982_5_gram9
private theorem box11982_5_gram3_checked : box11982_5_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram3_run box11982_5_gram3_left_eq box11982_5_gram3_right_eq box11982_5_gram4_checked box11982_5_gram9_checked

private theorem box11982_5_gram20_run : box11982_5_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram2_right

private def box11982_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram2_right 0 0 3 5 (-160122473610949) false).map Grid.toRows)
private def box11982_5_gram20_left : Option (Grid 12) := box11982_5_gram20_leftRows.map Grid.ofRows
private theorem box11982_5_gram20_left_eq : splitChild? row11982Orientation.signs box11982_5_gram2_right 0 0 3 5 (-160122473610949) false = box11982_5_gram20_left := by decide +kernel

private def box11982_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram2_right 0 0 3 5 (-160122473610949) true).map Grid.toRows)
private def box11982_5_gram20_right : Option (Grid 12) := box11982_5_gram20_rightRows.map Grid.ofRows
private theorem box11982_5_gram20_right_eq : splitChild? row11982Orientation.signs box11982_5_gram2_right 0 0 3 5 (-160122473610949) true = box11982_5_gram20_right := by decide +kernel

private def box11982_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram21_run0 : Option (Grid 12) := box11982_5_gram21_run0Rows.map Grid.ofRows
private theorem box11982_5_gram21_run0_eq : (box11982_5_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram21_run0 := by decide +kernel

private theorem box11982_5_gram21_run : box11982_5_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram21_run0 :=
  box11982_5_gram21_run0_eq

def box11982_5_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram21_checked : box11982_5_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram21_run (by decide +kernel)

private def box11982_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram20_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_5_gram22_run0 : Option (Grid 12) := box11982_5_gram22_run0Rows.map Grid.ofRows
private theorem box11982_5_gram22_run0_eq : (box11982_5_gram20_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_5_gram22_run0 := by decide +kernel

private theorem box11982_5_gram22_run : box11982_5_gram20_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_5_gram22_run0 :=
  box11982_5_gram22_run0_eq

private def box11982_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram22_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11982_5_gram22_left : Option (Grid 12) := box11982_5_gram22_leftRows.map Grid.ofRows
private theorem box11982_5_gram22_left_eq : splitChild? row11982Orientation.signs box11982_5_gram22_run0 0 0 0 5 (89116408366095) false = box11982_5_gram22_left := by decide +kernel

private def box11982_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram22_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11982_5_gram22_right : Option (Grid 12) := box11982_5_gram22_rightRows.map Grid.ofRows
private theorem box11982_5_gram22_right_eq : splitChild? row11982Orientation.signs box11982_5_gram22_run0 0 0 0 5 (89116408366095) true = box11982_5_gram22_right := by decide +kernel

private def box11982_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130))).map Grid.toRows)
private def box11982_5_gram23_run0 : Option (Grid 12) := box11982_5_gram23_run0Rows.map Grid.ofRows
private theorem box11982_5_gram23_run0_eq : (box11982_5_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130)) = box11982_5_gram23_run0 := by decide +kernel

private theorem box11982_5_gram23_run : box11982_5_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130) = box11982_5_gram23_run0 :=
  box11982_5_gram23_run0_eq

private def box11982_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram23_run0 0 0 3 5 (-143791017454375) false).map Grid.toRows)
private def box11982_5_gram23_left : Option (Grid 12) := box11982_5_gram23_leftRows.map Grid.ofRows
private theorem box11982_5_gram23_left_eq : splitChild? row11982Orientation.signs box11982_5_gram23_run0 0 0 3 5 (-143791017454375) false = box11982_5_gram23_left := by decide +kernel

private def box11982_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram23_run0 0 0 3 5 (-143791017454375) true).map Grid.toRows)
private def box11982_5_gram23_right : Option (Grid 12) := box11982_5_gram23_rightRows.map Grid.ofRows
private theorem box11982_5_gram23_right_eq : splitChild? row11982Orientation.signs box11982_5_gram23_run0 0 0 3 5 (-143791017454375) true = box11982_5_gram23_right := by decide +kernel

private def box11982_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram24_run0 : Option (Grid 12) := box11982_5_gram24_run0Rows.map Grid.ofRows
private theorem box11982_5_gram24_run0_eq : (box11982_5_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram24_run0 := by decide +kernel

private theorem box11982_5_gram24_run : box11982_5_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram24_run0 :=
  box11982_5_gram24_run0_eq

def box11982_5_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram24_checked : box11982_5_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram24_run (by decide +kernel)

private def box11982_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram23_right.bind (run row11982Orientation.signs 26 0x9231932191502150512032109286219591a451a490a4a183a083a05381709687a9859085a875a375937582758273807387537053))).map Grid.toRows)
private def box11982_5_gram25_run0 : Option (Grid 12) := box11982_5_gram25_run0Rows.map Grid.ofRows
private theorem box11982_5_gram25_run0_eq : (box11982_5_gram23_right.bind (run row11982Orientation.signs 26 0x9231932191502150512032109286219591a451a490a4a183a083a05381709687a9859085a875a375937582758273807387537053)) = box11982_5_gram25_run0 := by decide +kernel

private theorem box11982_5_gram25_run : box11982_5_gram23_right.bind (run row11982Orientation.signs 26 0x9231932191502150512032109286219591a451a490a4a183a083a05381709687a9859085a875a375937582758273807387537053) = box11982_5_gram25_run0 :=
  box11982_5_gram25_run0_eq

def box11982_5_gram25 : Tree 12 := .close 26 0x9231932191502150512032109286219591a451a490a4a183a083a05381709687a9859085a875a375937582758273807387537053
private theorem box11982_5_gram25_checked : box11982_5_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram25_run (by decide +kernel)

def box11982_5_gram23 : Tree 12 := .split 2 0x92b65130 3 5 (-143791017454375) box11982_5_gram24 box11982_5_gram25
private theorem box11982_5_gram23_checked : box11982_5_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram23_run box11982_5_gram23_left_eq box11982_5_gram23_right_eq box11982_5_gram24_checked box11982_5_gram25_checked

private def box11982_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram26_run0 : Option (Grid 12) := box11982_5_gram26_run0Rows.map Grid.ofRows
private theorem box11982_5_gram26_run0_eq : (box11982_5_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram26_run0 := by decide +kernel

private theorem box11982_5_gram26_run : box11982_5_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram26_run0 :=
  box11982_5_gram26_run0_eq

def box11982_5_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram26_checked : box11982_5_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram26_run (by decide +kernel)

def box11982_5_gram22 : Tree 12 := .split 2 0x96878753 0 5 (89116408366095) box11982_5_gram23 box11982_5_gram26
private theorem box11982_5_gram22_checked : box11982_5_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram22_run box11982_5_gram22_left_eq box11982_5_gram22_right_eq box11982_5_gram23_checked box11982_5_gram26_checked

def box11982_5_gram20 : Tree 12 := .split 0 0x0 3 5 (-160122473610949) box11982_5_gram21 box11982_5_gram22
private theorem box11982_5_gram20_checked : box11982_5_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram20_run box11982_5_gram20_left_eq box11982_5_gram20_right_eq box11982_5_gram21_checked box11982_5_gram22_checked

def box11982_5_gram2 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box11982_5_gram3 box11982_5_gram20
private theorem box11982_5_gram2_checked : box11982_5_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram2_run box11982_5_gram2_left_eq box11982_5_gram2_right_eq box11982_5_gram3_checked box11982_5_gram20_checked

private def box11982_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram1_right.bind (run row11982Orientation.signs 2 0x93755173))).map Grid.toRows)
private def box11982_5_gram27_run0 : Option (Grid 12) := box11982_5_gram27_run0Rows.map Grid.ofRows
private theorem box11982_5_gram27_run0_eq : (box11982_5_gram1_right.bind (run row11982Orientation.signs 2 0x93755173)) = box11982_5_gram27_run0 := by decide +kernel

private theorem box11982_5_gram27_run : box11982_5_gram1_right.bind (run row11982Orientation.signs 2 0x93755173) = box11982_5_gram27_run0 :=
  box11982_5_gram27_run0_eq

private def box11982_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11982_5_gram27_left : Option (Grid 12) := box11982_5_gram27_leftRows.map Grid.ofRows
private theorem box11982_5_gram27_left_eq : splitChild? row11982Orientation.signs box11982_5_gram27_run0 0 0 0 5 (65738790323292) false = box11982_5_gram27_left := by decide +kernel

private def box11982_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11982_5_gram27_right : Option (Grid 12) := box11982_5_gram27_rightRows.map Grid.ofRows
private theorem box11982_5_gram27_right_eq : splitChild? row11982Orientation.signs box11982_5_gram27_run0 0 0 0 5 (65738790323292) true = box11982_5_gram27_right := by decide +kernel

private theorem box11982_5_gram28_run : box11982_5_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram27_left

private def box11982_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_left 0 0 3 5 (-88187092656646) false).map Grid.toRows)
private def box11982_5_gram28_left : Option (Grid 12) := box11982_5_gram28_leftRows.map Grid.ofRows
private theorem box11982_5_gram28_left_eq : splitChild? row11982Orientation.signs box11982_5_gram27_left 0 0 3 5 (-88187092656646) false = box11982_5_gram28_left := by decide +kernel

private def box11982_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_left 0 0 3 5 (-88187092656646) true).map Grid.toRows)
private def box11982_5_gram28_right : Option (Grid 12) := box11982_5_gram28_rightRows.map Grid.ofRows
private theorem box11982_5_gram28_right_eq : splitChild? row11982Orientation.signs box11982_5_gram27_left 0 0 3 5 (-88187092656646) true = box11982_5_gram28_right := by decide +kernel

private def box11982_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram28_left.bind (run row11982Orientation.signs 5 0x96877085a875a3758753))).map Grid.toRows)
private def box11982_5_gram29_run0 : Option (Grid 12) := box11982_5_gram29_run0Rows.map Grid.ofRows
private theorem box11982_5_gram29_run0_eq : (box11982_5_gram28_left.bind (run row11982Orientation.signs 5 0x96877085a875a3758753)) = box11982_5_gram29_run0 := by decide +kernel

private theorem box11982_5_gram29_run : box11982_5_gram28_left.bind (run row11982Orientation.signs 5 0x96877085a875a3758753) = box11982_5_gram29_run0 :=
  box11982_5_gram29_run0_eq

private def box11982_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram29_run0 0 0 0 5 (42361172280489) false).map Grid.toRows)
private def box11982_5_gram29_left : Option (Grid 12) := box11982_5_gram29_leftRows.map Grid.ofRows
private theorem box11982_5_gram29_left_eq : splitChild? row11982Orientation.signs box11982_5_gram29_run0 0 0 0 5 (42361172280489) false = box11982_5_gram29_left := by decide +kernel

private def box11982_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram29_run0 0 0 0 5 (42361172280489) true).map Grid.toRows)
private def box11982_5_gram29_right : Option (Grid 12) := box11982_5_gram29_rightRows.map Grid.ofRows
private theorem box11982_5_gram29_right_eq : splitChild? row11982Orientation.signs box11982_5_gram29_run0 0 0 0 5 (42361172280489) true = box11982_5_gram29_right := by decide +kernel

private def box11982_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram29_left.bind (run row11982Orientation.signs 31 0xa194a983a1839152927197809150815021507130513092869365826590655183605270326580825072308130908380737053607265209085708581755120))).map Grid.toRows)
private def box11982_5_gram30_run0 : Option (Grid 12) := box11982_5_gram30_run0Rows.map Grid.ofRows
private theorem box11982_5_gram30_run0_eq : (box11982_5_gram29_left.bind (run row11982Orientation.signs 31 0xa194a983a1839152927197809150815021507130513092869365826590655183605270326580825072308130908380737053607265209085708581755120)) = box11982_5_gram30_run0 := by decide +kernel

private theorem box11982_5_gram30_run : box11982_5_gram29_left.bind (run row11982Orientation.signs 31 0xa194a983a1839152927197809150815021507130513092869365826590655183605270326580825072308130908380737053607265209085708581755120) = box11982_5_gram30_run0 :=
  box11982_5_gram30_run0_eq

def box11982_5_gram30 : Tree 12 := .close 31 0xa194a983a1839152927197809150815021507130513092869365826590655183605270326580825072308130908380737053607265209085708581755120
private theorem box11982_5_gram30_checked : box11982_5_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram30_run (by decide +kernel)

private theorem box11982_5_gram31_run : box11982_5_gram29_right.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram29_right :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram29_right

private def box11982_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram29_right 0 0 3 5 (-107823326977224) false).map Grid.toRows)
private def box11982_5_gram31_left : Option (Grid 12) := box11982_5_gram31_leftRows.map Grid.ofRows
private theorem box11982_5_gram31_left_eq : splitChild? row11982Orientation.signs box11982_5_gram29_right 0 0 3 5 (-107823326977224) false = box11982_5_gram31_left := by decide +kernel

private def box11982_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram29_right 0 0 3 5 (-107823326977224) true).map Grid.toRows)
private def box11982_5_gram31_right : Option (Grid 12) := box11982_5_gram31_rightRows.map Grid.ofRows
private theorem box11982_5_gram31_right_eq : splitChild? row11982Orientation.signs box11982_5_gram29_right 0 0 3 5 (-107823326977224) true = box11982_5_gram31_right := by decide +kernel

private def box11982_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram31_left.bind (run row11982Orientation.signs 18 0x927191a4a1835183813092b68073b263a9537053978593857085a875b375a37581738753))).map Grid.toRows)
private def box11982_5_gram32_run0 : Option (Grid 12) := box11982_5_gram32_run0Rows.map Grid.ofRows
private theorem box11982_5_gram32_run0_eq : (box11982_5_gram31_left.bind (run row11982Orientation.signs 18 0x927191a4a1835183813092b68073b263a9537053978593857085a875b375a37581738753)) = box11982_5_gram32_run0 := by decide +kernel

private theorem box11982_5_gram32_run : box11982_5_gram31_left.bind (run row11982Orientation.signs 18 0x927191a4a1835183813092b68073b263a9537053978593857085a875b375a37581738753) = box11982_5_gram32_run0 :=
  box11982_5_gram32_run0_eq

private def box11982_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram32_run0 0 0 0 5 (54049981301890) false).map Grid.toRows)
private def box11982_5_gram32_left : Option (Grid 12) := box11982_5_gram32_leftRows.map Grid.ofRows
private theorem box11982_5_gram32_left_eq : splitChild? row11982Orientation.signs box11982_5_gram32_run0 0 0 0 5 (54049981301890) false = box11982_5_gram32_left := by decide +kernel

private def box11982_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram32_run0 0 0 0 5 (54049981301890) true).map Grid.toRows)
private def box11982_5_gram32_right : Option (Grid 12) := box11982_5_gram32_rightRows.map Grid.ofRows
private theorem box11982_5_gram32_right_eq : splitChild? row11982Orientation.signs box11982_5_gram32_run0 0 0 0 5 (54049981301890) true = box11982_5_gram32_right := by decide +kernel

private def box11982_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram32_left.bind (run row11982Orientation.signs 14 0x7610619881a571a5708591a4a194a183915261528150215051306520))).map Grid.toRows)
private def box11982_5_gram33_run0 : Option (Grid 12) := box11982_5_gram33_run0Rows.map Grid.ofRows
private theorem box11982_5_gram33_run0_eq : (box11982_5_gram32_left.bind (run row11982Orientation.signs 14 0x7610619881a571a5708591a4a194a183915261528150215051306520)) = box11982_5_gram33_run0 := by decide +kernel

private theorem box11982_5_gram33_run : box11982_5_gram32_left.bind (run row11982Orientation.signs 14 0x7610619881a571a5708591a4a194a183915261528150215051306520) = box11982_5_gram33_run0 :=
  box11982_5_gram33_run0_eq

def box11982_5_gram33 : Tree 12 := .close 14 0x7610619881a571a5708591a4a194a183915261528150215051306520
private theorem box11982_5_gram33_checked : box11982_5_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram33_run (by decide +kernel)

private def box11982_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram32_right.bind (run row11982Orientation.signs 11 0x9052927190519031513091a4a1835183817090857085))).map Grid.toRows)
private def box11982_5_gram34_run0 : Option (Grid 12) := box11982_5_gram34_run0Rows.map Grid.ofRows
private theorem box11982_5_gram34_run0_eq : (box11982_5_gram32_right.bind (run row11982Orientation.signs 11 0x9052927190519031513091a4a1835183817090857085)) = box11982_5_gram34_run0 := by decide +kernel

private theorem box11982_5_gram34_run : box11982_5_gram32_right.bind (run row11982Orientation.signs 11 0x9052927190519031513091a4a1835183817090857085) = box11982_5_gram34_run0 :=
  box11982_5_gram34_run0_eq

def box11982_5_gram34 : Tree 12 := .close 11 0x9052927190519031513091a4a1835183817090857085
private theorem box11982_5_gram34_checked : box11982_5_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram34_run (by decide +kernel)

def box11982_5_gram32 : Tree 12 := .split 18 0x927191a4a1835183813092b68073b263a9537053978593857085a875b375a37581738753 0 5 (54049981301890) box11982_5_gram33 box11982_5_gram34
private theorem box11982_5_gram32_checked : box11982_5_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram32_run box11982_5_gram32_left_eq box11982_5_gram32_right_eq box11982_5_gram33_checked box11982_5_gram34_checked

private def box11982_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram31_right.bind (run row11982Orientation.signs 19 0x2197928691a49783a95382507230a130968782769385a085a875a3759375a075807387537053))).map Grid.toRows)
private def box11982_5_gram35_run0 : Option (Grid 12) := box11982_5_gram35_run0Rows.map Grid.ofRows
private theorem box11982_5_gram35_run0_eq : (box11982_5_gram31_right.bind (run row11982Orientation.signs 19 0x2197928691a49783a95382507230a130968782769385a085a875a3759375a075807387537053)) = box11982_5_gram35_run0 := by decide +kernel

private theorem box11982_5_gram35_run : box11982_5_gram31_right.bind (run row11982Orientation.signs 19 0x2197928691a49783a95382507230a130968782769385a085a875a3759375a075807387537053) = box11982_5_gram35_run0 :=
  box11982_5_gram35_run0_eq

def box11982_5_gram35 : Tree 12 := .close 19 0x2197928691a49783a95382507230a130968782769385a085a875a3759375a075807387537053
private theorem box11982_5_gram35_checked : box11982_5_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram35_run (by decide +kernel)

def box11982_5_gram31 : Tree 12 := .split 0 0x0 3 5 (-107823326977224) box11982_5_gram32 box11982_5_gram35
private theorem box11982_5_gram31_checked : box11982_5_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram31_run box11982_5_gram31_left_eq box11982_5_gram31_right_eq box11982_5_gram32_checked box11982_5_gram35_checked

def box11982_5_gram29 : Tree 12 := .split 5 0x96877085a875a3758753 0 5 (42361172280489) box11982_5_gram30 box11982_5_gram31
private theorem box11982_5_gram29_checked : box11982_5_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram29_run box11982_5_gram29_left_eq box11982_5_gram29_right_eq box11982_5_gram30_checked box11982_5_gram31_checked

private def box11982_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram28_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_5_gram36_run0 : Option (Grid 12) := box11982_5_gram36_run0Rows.map Grid.ofRows
private theorem box11982_5_gram36_run0_eq : (box11982_5_gram28_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_5_gram36_run0 := by decide +kernel

private theorem box11982_5_gram36_run : box11982_5_gram28_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_5_gram36_run0 :=
  box11982_5_gram36_run0_eq

def box11982_5_gram36 : Tree 12 := .close 2 0x96878753
private theorem box11982_5_gram36_checked : box11982_5_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram36_run (by decide +kernel)

def box11982_5_gram28 : Tree 12 := .split 0 0x0 3 5 (-88187092656646) box11982_5_gram29 box11982_5_gram36
private theorem box11982_5_gram28_checked : box11982_5_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram28_run box11982_5_gram28_left_eq box11982_5_gram28_right_eq box11982_5_gram29_checked box11982_5_gram36_checked

private theorem box11982_5_gram37_run : box11982_5_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram27_right

private def box11982_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_right 0 0 3 5 (-88187092656646) false).map Grid.toRows)
private def box11982_5_gram37_left : Option (Grid 12) := box11982_5_gram37_leftRows.map Grid.ofRows
private theorem box11982_5_gram37_left_eq : splitChild? row11982Orientation.signs box11982_5_gram27_right 0 0 3 5 (-88187092656646) false = box11982_5_gram37_left := by decide +kernel

private def box11982_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram27_right 0 0 3 5 (-88187092656646) true).map Grid.toRows)
private def box11982_5_gram37_right : Option (Grid 12) := box11982_5_gram37_rightRows.map Grid.ofRows
private theorem box11982_5_gram37_right_eq : splitChild? row11982Orientation.signs box11982_5_gram27_right 0 0 3 5 (-88187092656646) true = box11982_5_gram37_right := by decide +kernel

private def box11982_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753))).map Grid.toRows)
private def box11982_5_gram38_run0 : Option (Grid 12) := box11982_5_gram38_run0Rows.map Grid.ofRows
private theorem box11982_5_gram38_run0_eq : (box11982_5_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753)) = box11982_5_gram38_run0 := by decide +kernel

private theorem box11982_5_gram38_run : box11982_5_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753) = box11982_5_gram38_run0 :=
  box11982_5_gram38_run0_eq

private def box11982_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram38_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11982_5_gram38_left : Option (Grid 12) := box11982_5_gram38_leftRows.map Grid.ofRows
private theorem box11982_5_gram38_left_eq : splitChild? row11982Orientation.signs box11982_5_gram38_run0 0 0 0 5 (89116408366095) false = box11982_5_gram38_left := by decide +kernel

private def box11982_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram38_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11982_5_gram38_right : Option (Grid 12) := box11982_5_gram38_rightRows.map Grid.ofRows
private theorem box11982_5_gram38_right_eq : splitChild? row11982Orientation.signs box11982_5_gram38_run0 0 0 0 5 (89116408366095) true = box11982_5_gram38_right := by decide +kernel

private theorem box11982_5_gram39_run : box11982_5_gram38_left.bind (run row11982Orientation.signs 0 0x0) = box11982_5_gram38_left :=
  run_from_zero row11982Orientation.signs 0 box11982_5_gram38_left

private def box11982_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram38_left 0 0 3 5 (-107823326977224) false).map Grid.toRows)
private def box11982_5_gram39_left : Option (Grid 12) := box11982_5_gram39_leftRows.map Grid.ofRows
private theorem box11982_5_gram39_left_eq : splitChild? row11982Orientation.signs box11982_5_gram38_left 0 0 3 5 (-107823326977224) false = box11982_5_gram39_left := by decide +kernel

private def box11982_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram38_left 0 0 3 5 (-107823326977224) true).map Grid.toRows)
private def box11982_5_gram39_right : Option (Grid 12) := box11982_5_gram39_rightRows.map Grid.ofRows
private theorem box11982_5_gram39_right_eq : splitChild? row11982Orientation.signs box11982_5_gram38_left 0 0 3 5 (-107823326977224) true = box11982_5_gram39_right := by decide +kernel

private def box11982_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram39_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219792b692b591a4a183b263a95391728170978593857085a875b375a37570838753))).map Grid.toRows)
private def box11982_5_gram40_run0 : Option (Grid 12) := box11982_5_gram40_run0Rows.map Grid.ofRows
private theorem box11982_5_gram40_run0_eq : (box11982_5_gram39_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219792b692b591a4a183b263a95391728170978593857085a875b375a37570838753)) = box11982_5_gram40_run0 := by decide +kernel

private theorem box11982_5_gram40_run : box11982_5_gram39_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219792b692b591a4a183b263a95391728170978593857085a875b375a37570838753) = box11982_5_gram40_run0 :=
  box11982_5_gram40_run0_eq

def box11982_5_gram40 : Tree 12 := .close 22 0x97319721932121303210219792b692b591a4a183b263a95391728170978593857085a875b375a37570838753
private theorem box11982_5_gram40_checked : box11982_5_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram40_run (by decide +kernel)

private def box11982_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram39_right.bind (run row11982Orientation.signs 32 0xa321a1502130321051a75197219792867285a07591a4a1949783a173a263a953a653a253a05391728250213065b9a687968792b6b276827632769785768593857085a37593756583657351738753))).map Grid.toRows)
private def box11982_5_gram41_run0 : Option (Grid 12) := box11982_5_gram41_run0Rows.map Grid.ofRows
private theorem box11982_5_gram41_run0_eq : (box11982_5_gram39_right.bind (run row11982Orientation.signs 32 0xa321a1502130321051a75197219792867285a07591a4a1949783a173a263a953a653a253a05391728250213065b9a687968792b6b276827632769785768593857085a37593756583657351738753)) = box11982_5_gram41_run0 := by decide +kernel

private def box11982_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram41_run0.bind (run row11982Orientation.signs 7 0xa321a1502130321051a751972197))).map Grid.toRows)
private def box11982_5_gram41_run32 : Option (Grid 12) := box11982_5_gram41_run32Rows.map Grid.ofRows
private theorem box11982_5_gram41_run32_eq : (box11982_5_gram41_run0.bind (run row11982Orientation.signs 7 0xa321a1502130321051a751972197)) = box11982_5_gram41_run32 := by decide +kernel

private theorem box11982_5_gram41_run : box11982_5_gram39_right.bind (run row11982Orientation.signs 39 0xa321a1502130321051a75197219792867285a07591a4a1949783a173a263a953a653a253a05391728250213065b9a687968792b6b276827632769785768593857085a37593756583657351738753) = box11982_5_gram41_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0xa321a1502130321051a75197219792867285a07591a4a1949783a173a263a953a653a253a05391728250213065b9a687968792b6b276827632769785768593857085a37593756583657351738753 box11982_5_gram41_run0_eq (box11982_5_gram41_run32_eq)

def box11982_5_gram41 : Tree 12 := .close 39 0xa321a1502130321051a75197219792867285a07591a4a1949783a173a263a953a653a253a05391728250213065b9a687968792b6b276827632769785768593857085a37593756583657351738753
private theorem box11982_5_gram41_checked : box11982_5_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram41_run (by decide +kernel)

def box11982_5_gram39 : Tree 12 := .split 0 0x0 3 5 (-107823326977224) box11982_5_gram40 box11982_5_gram41
private theorem box11982_5_gram39_checked : box11982_5_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram39_run box11982_5_gram39_left_eq box11982_5_gram39_right_eq box11982_5_gram40_checked box11982_5_gram41_checked

private def box11982_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram38_right.bind (run row11982Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11982_5_gram42_run0 : Option (Grid 12) := box11982_5_gram42_run0Rows.map Grid.ofRows
private theorem box11982_5_gram42_run0_eq : (box11982_5_gram38_right.bind (run row11982Orientation.signs 1 0x6130)) = box11982_5_gram42_run0 := by decide +kernel

private theorem box11982_5_gram42_run : box11982_5_gram38_right.bind (run row11982Orientation.signs 1 0x6130) = box11982_5_gram42_run0 :=
  box11982_5_gram42_run0_eq

private def box11982_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram42_run0 0 0 3 5 (-107823326977224) false).map Grid.toRows)
private def box11982_5_gram42_left : Option (Grid 12) := box11982_5_gram42_leftRows.map Grid.ofRows
private theorem box11982_5_gram42_left_eq : splitChild? row11982Orientation.signs box11982_5_gram42_run0 0 0 3 5 (-107823326977224) false = box11982_5_gram42_left := by decide +kernel

private def box11982_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram42_run0 0 0 3 5 (-107823326977224) true).map Grid.toRows)
private def box11982_5_gram42_right : Option (Grid 12) := box11982_5_gram42_rightRows.map Grid.ofRows
private theorem box11982_5_gram42_right_eq : splitChild? row11982Orientation.signs box11982_5_gram42_run0 0 0 3 5 (-107823326977224) true = box11982_5_gram42_right := by decide +kernel

private def box11982_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a1837183a9539172817061709785a37587537053))).map Grid.toRows)
private def box11982_5_gram43_run0 : Option (Grid 12) := box11982_5_gram43_run0Rows.map Grid.ofRows
private theorem box11982_5_gram43_run0_eq : (box11982_5_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a1837183a9539172817061709785a37587537053)) = box11982_5_gram43_run0 := by decide +kernel

private theorem box11982_5_gram43_run : box11982_5_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a1837183a9539172817061709785a37587537053) = box11982_5_gram43_run0 :=
  box11982_5_gram43_run0_eq

def box11982_5_gram43 : Tree 12 := .close 13 0x6198619791a4a1837183a9539172817061709785a37587537053
private theorem box11982_5_gram43_checked : box11982_5_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram43_run (by decide +kernel)

private def box11982_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053))).map Grid.toRows)
private def box11982_5_gram44_run0 : Option (Grid 12) := box11982_5_gram44_run0Rows.map Grid.ofRows
private theorem box11982_5_gram44_run0_eq : (box11982_5_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053)) = box11982_5_gram44_run0 := by decide +kernel

private theorem box11982_5_gram44_run : box11982_5_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053) = box11982_5_gram44_run0 :=
  box11982_5_gram44_run0_eq

def box11982_5_gram44 : Tree 12 := .close 12 0xa194a183a9539172817097859385a875a375937587537053
private theorem box11982_5_gram44_checked : box11982_5_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram44_run (by decide +kernel)

def box11982_5_gram42 : Tree 12 := .split 1 0x6130 3 5 (-107823326977224) box11982_5_gram43 box11982_5_gram44
private theorem box11982_5_gram42_checked : box11982_5_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram42_run box11982_5_gram42_left_eq box11982_5_gram42_right_eq box11982_5_gram43_checked box11982_5_gram44_checked

def box11982_5_gram38 : Tree 12 := .split 5 0x92b6b2639687b3758753 0 5 (89116408366095) box11982_5_gram39 box11982_5_gram42
private theorem box11982_5_gram38_checked : box11982_5_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram38_run box11982_5_gram38_left_eq box11982_5_gram38_right_eq box11982_5_gram39_checked box11982_5_gram42_checked

private def box11982_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram37_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_5_gram45_run0 : Option (Grid 12) := box11982_5_gram45_run0Rows.map Grid.ofRows
private theorem box11982_5_gram45_run0_eq : (box11982_5_gram37_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_5_gram45_run0 := by decide +kernel

private theorem box11982_5_gram45_run : box11982_5_gram37_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_5_gram45_run0 :=
  box11982_5_gram45_run0_eq

def box11982_5_gram45 : Tree 12 := .close 2 0x96878753
private theorem box11982_5_gram45_checked : box11982_5_gram45.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram45_run (by decide +kernel)

def box11982_5_gram37 : Tree 12 := .split 0 0x0 3 5 (-88187092656646) box11982_5_gram38 box11982_5_gram45
private theorem box11982_5_gram37_checked : box11982_5_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram37_run box11982_5_gram37_left_eq box11982_5_gram37_right_eq box11982_5_gram38_checked box11982_5_gram45_checked

def box11982_5_gram27 : Tree 12 := .split 2 0x93755173 0 5 (65738790323292) box11982_5_gram28 box11982_5_gram37
private theorem box11982_5_gram27_checked : box11982_5_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram27_run box11982_5_gram27_left_eq box11982_5_gram27_right_eq box11982_5_gram28_checked box11982_5_gram37_checked

def box11982_5_gram1 : Tree 12 := .split 0 0x0 3 5 (-127459561297801) box11982_5_gram2 box11982_5_gram27
private theorem box11982_5_gram1_checked : box11982_5_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_5_gram1_run box11982_5_gram1_left_eq box11982_5_gram1_right_eq box11982_5_gram2_checked box11982_5_gram27_checked

private def box11982_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram0_right.bind (run row11982Orientation.signs 5 0x8163613096b560526580))).map Grid.toRows)
private def box11982_5_gram46_run0 : Option (Grid 12) := box11982_5_gram46_run0Rows.map Grid.ofRows
private theorem box11982_5_gram46_run0_eq : (box11982_5_gram0_right.bind (run row11982Orientation.signs 5 0x8163613096b560526580)) = box11982_5_gram46_run0 := by decide +kernel

private theorem box11982_5_gram46_run : box11982_5_gram0_right.bind (run row11982Orientation.signs 5 0x8163613096b560526580) = box11982_5_gram46_run0 :=
  box11982_5_gram46_run0_eq

private def box11982_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram46_run0 0 0 3 5 (-104993342503032) false).map Grid.toRows)
private def box11982_5_gram46_left : Option (Grid 12) := box11982_5_gram46_leftRows.map Grid.ofRows
private theorem box11982_5_gram46_left_eq : splitChild? row11982Orientation.signs box11982_5_gram46_run0 0 0 3 5 (-104993342503032) false = box11982_5_gram46_left := by decide +kernel

private def box11982_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_5_gram46_run0 0 0 3 5 (-104993342503032) true).map Grid.toRows)
private def box11982_5_gram46_right : Option (Grid 12) := box11982_5_gram46_rightRows.map Grid.ofRows
private theorem box11982_5_gram46_right_eq : splitChild? row11982Orientation.signs box11982_5_gram46_run0 0 0 3 5 (-104993342503032) true = box11982_5_gram46_right := by decide +kernel

private def box11982_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram46_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_5_gram47_run0 : Option (Grid 12) := box11982_5_gram47_run0Rows.map Grid.ofRows
private theorem box11982_5_gram47_run0_eq : (box11982_5_gram46_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_5_gram47_run0 := by decide +kernel

private theorem box11982_5_gram47_run : box11982_5_gram46_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_5_gram47_run0 :=
  box11982_5_gram47_run0_eq

def box11982_5_gram47 : Tree 12 := .close 1 0x5130
private theorem box11982_5_gram47_checked : box11982_5_gram47.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box11982_5_gram47_run (by decide +kernel)

private def box11982_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_5_gram46_right.bind (run row11982Orientation.signs 17 0x619861979687768591a49783a183a9538753917253a892b697859385a87593758753))).map Grid.toRows)
private def box11982_5_gram48_run0 : Option (Grid 12) := box11982_5_gram48_run0Rows.map Grid.ofRows
private theorem box11982_5_gram48_run0_eq : (box11982_5_gram46_right.bind (run row11982Orientation.signs 17 0x619861979687768591a49783a183a9538753917253a892b697859385a87593758753)) = box11982_5_gram48_run0 := by decide +kernel

private theorem box11982_5_gram48_run : box11982_5_gram46_right.bind (run row11982Orientation.signs 17 0x619861979687768591a49783a183a9538753917253a892b697859385a87593758753) = box11982_5_gram48_run0 :=
  box11982_5_gram48_run0_eq

def box11982_5_gram48 : Tree 12 := .close 17 0x619861979687768591a49783a183a9538753917253a892b697859385a87593758753
private theorem box11982_5_gram48_checked : box11982_5_gram48.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box11982_5_gram48_run (by decide +kernel)

def box11982_5_gram46 : Tree 12 := .split 5 0x8163613096b560526580 3 5 (-104993342503032) box11982_5_gram47 box11982_5_gram48
private theorem box11982_5_gram46_checked : box11982_5_gram46.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11982_5_gram46_run box11982_5_gram46_left_eq box11982_5_gram46_right_eq box11982_5_gram47_checked box11982_5_gram48_checked

def box11982_5_gram0 : Tree 12 := .split 12 0x703260322130327692b5b2637632b2763276763240313270 0 5 (112494026408898) box11982_5_gram1 box11982_5_gram46
private theorem box11982_5_gram0_checked : box11982_5_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_5_start = true :=
  Tree.checkToFrom_split_eq box11982_5_gram0_run box11982_5_gram0_left_eq box11982_5_gram0_right_eq box11982_5_gram1_checked box11982_5_gram46_checked

def box11982_5 : CoherenceTree 12 := .box box11982_5_gram0

theorem box11982_5_checked : box11982_5.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11982_5_gram0)
    box11982_5_start_eq box11982_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
