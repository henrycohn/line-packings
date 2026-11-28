module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10672_10_start : Option (Grid 12) := box10672_10_startRows.map Grid.ofRows
private theorem box10672_10_start_eq : (some (angleStart row10672Pattern row10672Cuts (207482242207841, 207851678114774))) = box10672_10_start := by decide +kernel

private def box10672_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_start.bind (run row10672Orientation.signs 8 0x2130321064a590834391213042103210))).map Grid.toRows)
private def box10672_10_gram0_run0 : Option (Grid 12) := box10672_10_gram0_run0Rows.map Grid.ofRows
private theorem box10672_10_gram0_run0_eq : (box10672_10_start.bind (run row10672Orientation.signs 8 0x2130321064a590834391213042103210)) = box10672_10_gram0_run0 := by decide +kernel

private theorem box10672_10_gram0_run : box10672_10_start.bind (run row10672Orientation.signs 8 0x2130321064a590834391213042103210) = box10672_10_gram0_run0 :=
  box10672_10_gram0_run0_eq

private def box10672_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram0_run0 0 0 1 10 (118224929257558) false).map Grid.toRows)
private def box10672_10_gram0_left : Option (Grid 12) := box10672_10_gram0_leftRows.map Grid.ofRows
private theorem box10672_10_gram0_left_eq : splitChild? row10672Orientation.signs box10672_10_gram0_run0 0 0 1 10 (118224929257558) false = box10672_10_gram0_left := by decide +kernel

private def box10672_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram0_run0 0 0 1 10 (118224929257558) true).map Grid.toRows)
private def box10672_10_gram0_right : Option (Grid 12) := box10672_10_gram0_rightRows.map Grid.ofRows
private theorem box10672_10_gram0_right_eq : splitChild? row10672Orientation.signs box10672_10_gram0_run0 0 0 1 10 (118224929257558) true = box10672_10_gram0_right := by decide +kernel

private def box10672_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031))).map Grid.toRows)
private def box10672_10_gram1_run0 : Option (Grid 12) := box10672_10_gram1_run0Rows.map Grid.ofRows
private theorem box10672_10_gram1_run0_eq : (box10672_10_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031)) = box10672_10_gram1_run0 := by decide +kernel

private theorem box10672_10_gram1_run : box10672_10_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031) = box10672_10_gram1_run0 :=
  box10672_10_gram1_run0_eq

private def box10672_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram1_run0 0 0 1 8 (152036890760348) false).map Grid.toRows)
private def box10672_10_gram1_left : Option (Grid 12) := box10672_10_gram1_leftRows.map Grid.ofRows
private theorem box10672_10_gram1_left_eq : splitChild? row10672Orientation.signs box10672_10_gram1_run0 0 0 1 8 (152036890760348) false = box10672_10_gram1_left := by decide +kernel

private def box10672_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram1_run0 0 0 1 8 (152036890760348) true).map Grid.toRows)
private def box10672_10_gram1_right : Option (Grid 12) := box10672_10_gram1_rightRows.map Grid.ofRows
private theorem box10672_10_gram1_right_eq : splitChild? row10672Orientation.signs box10672_10_gram1_run0 0 0 1 8 (152036890760348) true = box10672_10_gram1_right := by decide +kernel

private def box10672_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_10_gram2_run0 : Option (Grid 12) := box10672_10_gram2_run0Rows.map Grid.ofRows
private theorem box10672_10_gram2_run0_eq : (box10672_10_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_10_gram2_run0 := by decide +kernel

private theorem box10672_10_gram2_run : box10672_10_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_10_gram2_run0 :=
  box10672_10_gram2_run0_eq

def box10672_10_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_10_gram2_checked : box10672_10_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram2_run (by decide +kernel)

private theorem box10672_10_gram3_run : box10672_10_gram1_right.bind (run row10672Orientation.signs 0 0x0) = box10672_10_gram1_right :=
  run_from_zero row10672Orientation.signs 0 box10672_10_gram1_right

private def box10672_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram1_right 0 0 1 10 (73411554828950) false).map Grid.toRows)
private def box10672_10_gram3_left : Option (Grid 12) := box10672_10_gram3_leftRows.map Grid.ofRows
private theorem box10672_10_gram3_left_eq : splitChild? row10672Orientation.signs box10672_10_gram1_right 0 0 1 10 (73411554828950) false = box10672_10_gram3_left := by decide +kernel

private def box10672_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram1_right 0 0 1 10 (73411554828950) true).map Grid.toRows)
private def box10672_10_gram3_right : Option (Grid 12) := box10672_10_gram3_rightRows.map Grid.ofRows
private theorem box10672_10_gram3_right_eq : splitChild? row10672Orientation.signs box10672_10_gram1_right 0 0 1 10 (73411554828950) true = box10672_10_gram3_right := by decide +kernel

private def box10672_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram3_left.bind (run row10672Orientation.signs 5 0xa894a971a041a791a971))).map Grid.toRows)
private def box10672_10_gram4_run0 : Option (Grid 12) := box10672_10_gram4_run0Rows.map Grid.ofRows
private theorem box10672_10_gram4_run0_eq : (box10672_10_gram3_left.bind (run row10672Orientation.signs 5 0xa894a971a041a791a971)) = box10672_10_gram4_run0 := by decide +kernel

private theorem box10672_10_gram4_run : box10672_10_gram3_left.bind (run row10672Orientation.signs 5 0xa894a971a041a791a971) = box10672_10_gram4_run0 :=
  box10672_10_gram4_run0_eq

private def box10672_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram4_run0 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10672_10_gram4_left : Option (Grid 12) := box10672_10_gram4_leftRows.map Grid.ofRows
private theorem box10672_10_gram4_left_eq : splitChild? row10672Orientation.signs box10672_10_gram4_run0 0 0 1 8 (179944284437561) false = box10672_10_gram4_left := by decide +kernel

private def box10672_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram4_run0 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10672_10_gram4_right : Option (Grid 12) := box10672_10_gram4_rightRows.map Grid.ofRows
private theorem box10672_10_gram4_right_eq : splitChild? row10672Orientation.signs box10672_10_gram4_run0 0 0 1 8 (179944284437561) true = box10672_10_gram4_right := by decide +kernel

private def box10672_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram4_left.bind (run row10672Orientation.signs 15 0x43989384439193104310906292a1a94190314031918460a24381a0818031))).map Grid.toRows)
private def box10672_10_gram5_run0 : Option (Grid 12) := box10672_10_gram5_run0Rows.map Grid.ofRows
private theorem box10672_10_gram5_run0_eq : (box10672_10_gram4_left.bind (run row10672Orientation.signs 15 0x43989384439193104310906292a1a94190314031918460a24381a0818031)) = box10672_10_gram5_run0 := by decide +kernel

private theorem box10672_10_gram5_run : box10672_10_gram4_left.bind (run row10672Orientation.signs 15 0x43989384439193104310906292a1a94190314031918460a24381a0818031) = box10672_10_gram5_run0 :=
  box10672_10_gram5_run0_eq

def box10672_10_gram5 : Tree 12 := .close 15 0x43989384439193104310906292a1a94190314031918460a24381a0818031
private theorem box10672_10_gram5_checked : box10672_10_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram5_run (by decide +kernel)

private def box10672_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram4_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_10_gram6_run0 : Option (Grid 12) := box10672_10_gram6_run0Rows.map Grid.ofRows
private theorem box10672_10_gram6_run0_eq : (box10672_10_gram4_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_10_gram6_run0 := by decide +kernel

private theorem box10672_10_gram6_run : box10672_10_gram4_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_10_gram6_run0 :=
  box10672_10_gram6_run0_eq

private def box10672_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram6_run0 0 0 1 10 (51004867614646) false).map Grid.toRows)
private def box10672_10_gram6_left : Option (Grid 12) := box10672_10_gram6_leftRows.map Grid.ofRows
private theorem box10672_10_gram6_left_eq : splitChild? row10672Orientation.signs box10672_10_gram6_run0 0 0 1 10 (51004867614646) false = box10672_10_gram6_left := by decide +kernel

private def box10672_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram6_run0 0 0 1 10 (51004867614646) true).map Grid.toRows)
private def box10672_10_gram6_right : Option (Grid 12) := box10672_10_gram6_rightRows.map Grid.ofRows
private theorem box10672_10_gram6_right_eq : splitChild? row10672Orientation.signs box10672_10_gram6_run0 0 0 1 10 (51004867614646) true = box10672_10_gram6_right := by decide +kernel

private def box10672_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram6_left.bind (run row10672Orientation.signs 10 0x32103276217672a1637161a9619761a497a1a971))).map Grid.toRows)
private def box10672_10_gram7_run0 : Option (Grid 12) := box10672_10_gram7_run0Rows.map Grid.ofRows
private theorem box10672_10_gram7_run0_eq : (box10672_10_gram6_left.bind (run row10672Orientation.signs 10 0x32103276217672a1637161a9619761a497a1a971)) = box10672_10_gram7_run0 := by decide +kernel

private theorem box10672_10_gram7_run : box10672_10_gram6_left.bind (run row10672Orientation.signs 10 0x32103276217672a1637161a9619761a497a1a971) = box10672_10_gram7_run0 :=
  box10672_10_gram7_run0_eq

def box10672_10_gram7 : Tree 12 := .close 10 0x32103276217672a1637161a9619761a497a1a971
private theorem box10672_10_gram7_checked : box10672_10_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram7_run (by decide +kernel)

private def box10672_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram6_right.bind (run row10672Orientation.signs 12 0x3120217672a161a96197a29661a4719397a192a1a971a941))).map Grid.toRows)
private def box10672_10_gram8_run0 : Option (Grid 12) := box10672_10_gram8_run0Rows.map Grid.ofRows
private theorem box10672_10_gram8_run0_eq : (box10672_10_gram6_right.bind (run row10672Orientation.signs 12 0x3120217672a161a96197a29661a4719397a192a1a971a941)) = box10672_10_gram8_run0 := by decide +kernel

private theorem box10672_10_gram8_run : box10672_10_gram6_right.bind (run row10672Orientation.signs 12 0x3120217672a161a96197a29661a4719397a192a1a971a941) = box10672_10_gram8_run0 :=
  box10672_10_gram8_run0_eq

def box10672_10_gram8 : Tree 12 := .close 12 0x3120217672a161a96197a29661a4719397a192a1a971a941
private theorem box10672_10_gram8_checked : box10672_10_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box10672_10_gram8_run (by decide +kernel)

def box10672_10_gram6 : Tree 12 := .split 2 0x71939184 1 10 (51004867614646) box10672_10_gram7 box10672_10_gram8
private theorem box10672_10_gram6_checked : box10672_10_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram6_run box10672_10_gram6_left_eq box10672_10_gram6_right_eq box10672_10_gram7_checked box10672_10_gram8_checked

def box10672_10_gram4 : Tree 12 := .split 5 0xa894a971a041a791a971 1 8 (179944284437561) box10672_10_gram5 box10672_10_gram6
private theorem box10672_10_gram4_checked : box10672_10_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_10_gram4_run box10672_10_gram4_left_eq box10672_10_gram4_right_eq box10672_10_gram5_checked box10672_10_gram6_checked

private def box10672_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041))).map Grid.toRows)
private def box10672_10_gram9_run0 : Option (Grid 12) := box10672_10_gram9_run0Rows.map Grid.ofRows
private theorem box10672_10_gram9_run0_eq : (box10672_10_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041)) = box10672_10_gram9_run0 := by decide +kernel

private theorem box10672_10_gram9_run : box10672_10_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041) = box10672_10_gram9_run0 :=
  box10672_10_gram9_run0_eq

private def box10672_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram9_run0 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10672_10_gram9_left : Option (Grid 12) := box10672_10_gram9_leftRows.map Grid.ofRows
private theorem box10672_10_gram9_left_eq : splitChild? row10672Orientation.signs box10672_10_gram9_run0 0 0 1 8 (179944284437561) false = box10672_10_gram9_left := by decide +kernel

private def box10672_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram9_run0 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10672_10_gram9_right : Option (Grid 12) := box10672_10_gram9_rightRows.map Grid.ofRows
private theorem box10672_10_gram9_right_eq : splitChild? row10672Orientation.signs box10672_10_gram9_run0 0 0 1 8 (179944284437561) true = box10672_10_gram9_right := by decide +kernel

private def box10672_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram9_left.bind (run row10672Orientation.signs 32 0x90629231903132a060a88694a0949062a9719231403132a02140431060a86498a79486949384a391a971403142a0431064977493719374914031431093844031743043104031431070937483a7914391a3419031403191844381a0818031))).map Grid.toRows)
private def box10672_10_gram10_run0 : Option (Grid 12) := box10672_10_gram10_run0Rows.map Grid.ofRows
private theorem box10672_10_gram10_run0_eq : (box10672_10_gram9_left.bind (run row10672Orientation.signs 32 0x90629231903132a060a88694a0949062a9719231403132a02140431060a86498a79486949384a391a971403142a0431064977493719374914031431093844031743043104031431070937483a7914391a3419031403191844381a0818031)) = box10672_10_gram10_run0 := by decide +kernel

private def box10672_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram10_run0.bind (run row10672Orientation.signs 15 0x90629231903132a060a88694a0949062a9719231403132a02140431060a8))).map Grid.toRows)
private def box10672_10_gram10_run32 : Option (Grid 12) := box10672_10_gram10_run32Rows.map Grid.ofRows
private theorem box10672_10_gram10_run32_eq : (box10672_10_gram10_run0.bind (run row10672Orientation.signs 15 0x90629231903132a060a88694a0949062a9719231403132a02140431060a8)) = box10672_10_gram10_run32 := by decide +kernel

private theorem box10672_10_gram10_run : box10672_10_gram9_left.bind (run row10672Orientation.signs 47 0x90629231903132a060a88694a0949062a9719231403132a02140431060a86498a79486949384a391a971403142a0431064977493719374914031431093844031743043104031431070937483a7914391a3419031403191844381a0818031) = box10672_10_gram10_run32 :=
  run_from_eq row10672Orientation.signs 32 15 0x90629231903132a060a88694a0949062a9719231403132a02140431060a86498a79486949384a391a971403142a0431064977493719374914031431093844031743043104031431070937483a7914391a3419031403191844381a0818031 box10672_10_gram10_run0_eq (box10672_10_gram10_run32_eq)

def box10672_10_gram10 : Tree 12 := .close 47 0x90629231903132a060a88694a0949062a9719231403132a02140431060a86498a79486949384a391a971403142a0431064977493719374914031431093844031743043104031431070937483a7914391a3419031403191844381a0818031
private theorem box10672_10_gram10_checked : box10672_10_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram10_run (by decide +kernel)

private def box10672_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram9_right.bind (run row10672Orientation.signs 32 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a081a971a041403197a67193a7914391a971a9419031918443818031))).map Grid.toRows)
private def box10672_10_gram11_run0 : Option (Grid 12) := box10672_10_gram11_run0Rows.map Grid.ofRows
private theorem box10672_10_gram11_run0_eq : (box10672_10_gram9_right.bind (run row10672Orientation.signs 32 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a081a971a041403197a67193a7914391a971a9419031918443818031)) = box10672_10_gram11_run0 := by decide +kernel

private def box10672_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram11_run0.bind (run row10672Orientation.signs 32 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a894))).map Grid.toRows)
private def box10672_10_gram11_run32 : Option (Grid 12) := box10672_10_gram11_run32Rows.map Grid.ofRows
private theorem box10672_10_gram11_run32_eq : (box10672_10_gram11_run0.bind (run row10672Orientation.signs 32 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a894)) = box10672_10_gram11_run32 := by decide +kernel

private def box10672_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram11_run32.bind (run row10672Orientation.signs 17 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193))).map Grid.toRows)
private def box10672_10_gram11_run64 : Option (Grid 12) := box10672_10_gram11_run64Rows.map Grid.ofRows
private theorem box10672_10_gram11_run64_eq : (box10672_10_gram11_run32.bind (run row10672Orientation.signs 17 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193)) = box10672_10_gram11_run64 := by decide +kernel

private theorem box10672_10_gram11_run : box10672_10_gram9_right.bind (run row10672Orientation.signs 81 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a081a971a041403197a67193a7914391a971a9419031918443818031) = box10672_10_gram11_run64 :=
  run_from_eq row10672Orientation.signs 32 49 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a081a971a041403197a67193a7914391a971a9419031918443818031 box10672_10_gram11_run0_eq (run_from_eq row10672Orientation.signs 32 17 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a894 box10672_10_gram11_run32_eq (box10672_10_gram11_run64_eq))

def box10672_10_gram11 : Tree 12 := .close 81 0x906292a0a096a09460849062a04292a1a97142a021a064984296a096869460847193906292a1a97164a8649897a6a894869460847193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a081a971a041403197a67193a7914391a971a9419031918443818031
private theorem box10672_10_gram11_checked : box10672_10_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box10672_10_gram11_run (by decide +kernel)

def box10672_10_gram9 : Tree 12 := .split 3 0xa791a971a041 1 8 (179944284437561) box10672_10_gram10 box10672_10_gram11
private theorem box10672_10_gram9_checked : box10672_10_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram9_run box10672_10_gram9_left_eq box10672_10_gram9_right_eq box10672_10_gram10_checked box10672_10_gram11_checked

def box10672_10_gram3 : Tree 12 := .split 0 0x0 1 10 (73411554828950) box10672_10_gram4 box10672_10_gram9
private theorem box10672_10_gram3_checked : box10672_10_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram3_run box10672_10_gram3_left_eq box10672_10_gram3_right_eq box10672_10_gram4_checked box10672_10_gram9_checked

def box10672_10_gram1 : Tree 12 := .split 8 0x814343104031431040314310a9414031 1 8 (152036890760348) box10672_10_gram2 box10672_10_gram3
private theorem box10672_10_gram1_checked : box10672_10_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_10_gram1_run box10672_10_gram1_left_eq box10672_10_gram1_right_eq box10672_10_gram2_checked box10672_10_gram3_checked

private def box10672_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_10_gram12_run0 : Option (Grid 12) := box10672_10_gram12_run0Rows.map Grid.ofRows
private theorem box10672_10_gram12_run0_eq : (box10672_10_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_10_gram12_run0 := by decide +kernel

private theorem box10672_10_gram12_run : box10672_10_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_10_gram12_run0 :=
  box10672_10_gram12_run0_eq

private def box10672_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram12_run0 0 0 1 8 (152036890760348) false).map Grid.toRows)
private def box10672_10_gram12_left : Option (Grid 12) := box10672_10_gram12_leftRows.map Grid.ofRows
private theorem box10672_10_gram12_left_eq : splitChild? row10672Orientation.signs box10672_10_gram12_run0 0 0 1 8 (152036890760348) false = box10672_10_gram12_left := by decide +kernel

private def box10672_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram12_run0 0 0 1 8 (152036890760348) true).map Grid.toRows)
private def box10672_10_gram12_right : Option (Grid 12) := box10672_10_gram12_rightRows.map Grid.ofRows
private theorem box10672_10_gram12_right_eq : splitChild? row10672Orientation.signs box10672_10_gram12_run0 0 0 1 8 (152036890760348) true = box10672_10_gram12_right := by decide +kernel

private def box10672_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram12_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_10_gram13_run0 : Option (Grid 12) := box10672_10_gram13_run0Rows.map Grid.ofRows
private theorem box10672_10_gram13_run0_eq : (box10672_10_gram12_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_10_gram13_run0 := by decide +kernel

private theorem box10672_10_gram13_run : box10672_10_gram12_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_10_gram13_run0 :=
  box10672_10_gram13_run0_eq

def box10672_10_gram13 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_10_gram13_checked : box10672_10_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram13_run (by decide +kernel)

private def box10672_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram12_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_10_gram14_run0 : Option (Grid 12) := box10672_10_gram14_run0Rows.map Grid.ofRows
private theorem box10672_10_gram14_run0_eq : (box10672_10_gram12_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_10_gram14_run0 := by decide +kernel

private theorem box10672_10_gram14_run : box10672_10_gram12_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_10_gram14_run0 :=
  box10672_10_gram14_run0_eq

private def box10672_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram14_run0 0 0 1 10 (163038303686166) false).map Grid.toRows)
private def box10672_10_gram14_left : Option (Grid 12) := box10672_10_gram14_leftRows.map Grid.ofRows
private theorem box10672_10_gram14_left_eq : splitChild? row10672Orientation.signs box10672_10_gram14_run0 0 0 1 10 (163038303686166) false = box10672_10_gram14_left := by decide +kernel

private def box10672_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram14_run0 0 0 1 10 (163038303686166) true).map Grid.toRows)
private def box10672_10_gram14_right : Option (Grid 12) := box10672_10_gram14_rightRows.map Grid.ofRows
private theorem box10672_10_gram14_right_eq : splitChild? row10672Orientation.signs box10672_10_gram14_run0 0 0 1 10 (163038303686166) true = box10672_10_gram14_right := by decide +kernel

private def box10672_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram14_left.bind (run row10672Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box10672_10_gram15_run0 : Option (Grid 12) := box10672_10_gram15_run0Rows.map Grid.ofRows
private theorem box10672_10_gram15_run0_eq : (box10672_10_gram14_left.bind (run row10672Orientation.signs 2 0x43104031)) = box10672_10_gram15_run0 := by decide +kernel

private theorem box10672_10_gram15_run : box10672_10_gram14_left.bind (run row10672Orientation.signs 2 0x43104031) = box10672_10_gram15_run0 :=
  box10672_10_gram15_run0_eq

private def box10672_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram15_run0 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10672_10_gram15_left : Option (Grid 12) := box10672_10_gram15_leftRows.map Grid.ofRows
private theorem box10672_10_gram15_left_eq : splitChild? row10672Orientation.signs box10672_10_gram15_run0 0 0 1 8 (179944284437561) false = box10672_10_gram15_left := by decide +kernel

private def box10672_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram15_run0 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10672_10_gram15_right : Option (Grid 12) := box10672_10_gram15_rightRows.map Grid.ofRows
private theorem box10672_10_gram15_right_eq : splitChild? row10672Orientation.signs box10672_10_gram15_run0 0 0 1 8 (179944284437561) true = box10672_10_gram15_right := by decide +kernel

private def box10672_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram15_left.bind (run row10672Orientation.signs 32 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193879172919231403142a0a84021404310321064a8649886949384719364a2403182a042a0a840214043109384403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_10_gram16_run0 : Option (Grid 12) := box10672_10_gram16_run0Rows.map Grid.ofRows
private theorem box10672_10_gram16_run0_eq : (box10672_10_gram15_left.bind (run row10672Orientation.signs 32 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193879172919231403142a0a84021404310321064a8649886949384719364a2403182a042a0a840214043109384403142a043104391a081a0414031918443818031)) = box10672_10_gram16_run0 := by decide +kernel

private def box10672_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram16_run0.bind (run row10672Orientation.signs 26 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193))).map Grid.toRows)
private def box10672_10_gram16_run32 : Option (Grid 12) := box10672_10_gram16_run32Rows.map Grid.ofRows
private theorem box10672_10_gram16_run32_eq : (box10672_10_gram16_run0.bind (run row10672Orientation.signs 26 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193)) = box10672_10_gram16_run32 := by decide +kernel

private theorem box10672_10_gram16_run : box10672_10_gram15_left.bind (run row10672Orientation.signs 58 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193879172919231403142a0a84021404310321064a8649886949384719364a2403182a042a0a840214043109384403142a043104391a081a0414031918443818031) = box10672_10_gram16_run32 :=
  run_from_eq row10672Orientation.signs 32 26 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193879172919231403142a0a84021404310321064a8649886949384719364a2403182a042a0a840214043109384403142a043104391a081a0414031918443818031 box10672_10_gram16_run0_eq (box10672_10_gram16_run32_eq)

def box10672_10_gram16 : Tree 12 := .close 58 0x9132329192313240213032104298217661a4329493847193729182719231403142a021404310321064a864984298869493847193879172919231403142a0a84021404310321064a8649886949384719364a2403182a042a0a840214043109384403142a043104391a081a0414031918443818031
private theorem box10672_10_gram16_checked : box10672_10_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram16_run (by decide +kernel)

private def box10672_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram15_right.bind (run row10672Orientation.signs 3 0x439191844381))).map Grid.toRows)
private def box10672_10_gram17_run0 : Option (Grid 12) := box10672_10_gram17_run0Rows.map Grid.ofRows
private theorem box10672_10_gram17_run0_eq : (box10672_10_gram15_right.bind (run row10672Orientation.signs 3 0x439191844381)) = box10672_10_gram17_run0 := by decide +kernel

private theorem box10672_10_gram17_run : box10672_10_gram15_right.bind (run row10672Orientation.signs 3 0x439191844381) = box10672_10_gram17_run0 :=
  box10672_10_gram17_run0_eq

private def box10672_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram17_run0 0 0 1 10 (140631616471862) false).map Grid.toRows)
private def box10672_10_gram17_left : Option (Grid 12) := box10672_10_gram17_leftRows.map Grid.ofRows
private theorem box10672_10_gram17_left_eq : splitChild? row10672Orientation.signs box10672_10_gram17_run0 0 0 1 10 (140631616471862) false = box10672_10_gram17_left := by decide +kernel

private def box10672_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram17_run0 0 0 1 10 (140631616471862) true).map Grid.toRows)
private def box10672_10_gram17_right : Option (Grid 12) := box10672_10_gram17_rightRows.map Grid.ofRows
private theorem box10672_10_gram17_right_eq : splitChild? row10672Orientation.signs box10672_10_gram17_run0 0 0 1 10 (140631616471862) true = box10672_10_gram17_right := by decide +kernel

private def box10672_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram17_left.bind (run row10672Orientation.signs 10 0xa9212130321032a921a9a39792a3a791a391a941))).map Grid.toRows)
private def box10672_10_gram18_run0 : Option (Grid 12) := box10672_10_gram18_run0Rows.map Grid.ofRows
private theorem box10672_10_gram18_run0_eq : (box10672_10_gram17_left.bind (run row10672Orientation.signs 10 0xa9212130321032a921a9a39792a3a791a391a941)) = box10672_10_gram18_run0 := by decide +kernel

private theorem box10672_10_gram18_run : box10672_10_gram17_left.bind (run row10672Orientation.signs 10 0xa9212130321032a921a9a39792a3a791a391a941) = box10672_10_gram18_run0 :=
  box10672_10_gram18_run0_eq

def box10672_10_gram18 : Tree 12 := .close 10 0xa9212130321032a921a9a39792a3a791a391a941
private theorem box10672_10_gram18_checked : box10672_10_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram18_run (by decide +kernel)

private def box10672_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram17_right.bind (run row10672Orientation.signs 1 0xa341))).map Grid.toRows)
private def box10672_10_gram19_run0 : Option (Grid 12) := box10672_10_gram19_run0Rows.map Grid.ofRows
private theorem box10672_10_gram19_run0_eq : (box10672_10_gram17_right.bind (run row10672Orientation.signs 1 0xa341)) = box10672_10_gram19_run0 := by decide +kernel

private theorem box10672_10_gram19_run : box10672_10_gram17_right.bind (run row10672Orientation.signs 1 0xa341) = box10672_10_gram19_run0 :=
  box10672_10_gram19_run0_eq

private def box10672_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram19_run0 0 0 1 8 (193897981276167) false).map Grid.toRows)
private def box10672_10_gram19_left : Option (Grid 12) := box10672_10_gram19_leftRows.map Grid.ofRows
private theorem box10672_10_gram19_left_eq : splitChild? row10672Orientation.signs box10672_10_gram19_run0 0 0 1 8 (193897981276167) false = box10672_10_gram19_left := by decide +kernel

private def box10672_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram19_run0 0 0 1 8 (193897981276167) true).map Grid.toRows)
private def box10672_10_gram19_right : Option (Grid 12) := box10672_10_gram19_rightRows.map Grid.ofRows
private theorem box10672_10_gram19_right_eq : splitChild? row10672Orientation.signs box10672_10_gram19_run0 0 0 1 8 (193897981276167) true = box10672_10_gram19_right := by decide +kernel

private def box10672_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram19_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184))).map Grid.toRows)
private def box10672_10_gram20_run0 : Option (Grid 12) := box10672_10_gram20_run0Rows.map Grid.ofRows
private theorem box10672_10_gram20_run0_eq : (box10672_10_gram19_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184)) = box10672_10_gram20_run0 := by decide +kernel

private theorem box10672_10_gram20_run : box10672_10_gram19_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184) = box10672_10_gram20_run0 :=
  box10672_10_gram20_run0_eq

def box10672_10_gram20 : Tree 12 := .close 8 0x321032a921a992a3a3919381a9419184
private theorem box10672_10_gram20_checked : box10672_10_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram20_run (by decide +kernel)

private def box10672_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram19_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841))).map Grid.toRows)
private def box10672_10_gram21_run0 : Option (Grid 12) := box10672_10_gram21_run0Rows.map Grid.ofRows
private theorem box10672_10_gram21_run0_eq : (box10672_10_gram19_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841)) = box10672_10_gram21_run0 := by decide +kernel

private theorem box10672_10_gram21_run : box10672_10_gram19_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841) = box10672_10_gram21_run0 :=
  box10672_10_gram21_run0_eq

def box10672_10_gram21 : Tree 12 := .close 10 0xa8968694a94164a99184a943a391a9814381a841
private theorem box10672_10_gram21_checked : box10672_10_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box10672_10_gram21_run (by decide +kernel)

def box10672_10_gram19 : Tree 12 := .split 1 0xa341 1 8 (193897981276167) box10672_10_gram20 box10672_10_gram21
private theorem box10672_10_gram19_checked : box10672_10_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram19_run box10672_10_gram19_left_eq box10672_10_gram19_right_eq box10672_10_gram20_checked box10672_10_gram21_checked

def box10672_10_gram17 : Tree 12 := .split 3 0x439191844381 1 10 (140631616471862) box10672_10_gram18 box10672_10_gram19
private theorem box10672_10_gram17_checked : box10672_10_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram17_run box10672_10_gram17_left_eq box10672_10_gram17_right_eq box10672_10_gram18_checked box10672_10_gram19_checked

def box10672_10_gram15 : Tree 12 := .split 2 0x43104031 1 8 (179944284437561) box10672_10_gram16 box10672_10_gram17
private theorem box10672_10_gram15_checked : box10672_10_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box10672_10_gram15_run box10672_10_gram15_left_eq box10672_10_gram15_right_eq box10672_10_gram16_checked box10672_10_gram17_checked

private def box10672_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram14_right.bind (run row10672Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10672_10_gram22_run0 : Option (Grid 12) := box10672_10_gram22_run0Rows.map Grid.ofRows
private theorem box10672_10_gram22_run0_eq : (box10672_10_gram14_right.bind (run row10672Orientation.signs 2 0x51a4a041)) = box10672_10_gram22_run0 := by decide +kernel

private theorem box10672_10_gram22_run : box10672_10_gram14_right.bind (run row10672Orientation.signs 2 0x51a4a041) = box10672_10_gram22_run0 :=
  box10672_10_gram22_run0_eq

private def box10672_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram22_run0 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10672_10_gram22_left : Option (Grid 12) := box10672_10_gram22_leftRows.map Grid.ofRows
private theorem box10672_10_gram22_left_eq : splitChild? row10672Orientation.signs box10672_10_gram22_run0 0 0 1 8 (179944284437561) false = box10672_10_gram22_left := by decide +kernel

private def box10672_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram22_run0 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10672_10_gram22_right : Option (Grid 12) := box10672_10_gram22_rightRows.map Grid.ofRows
private theorem box10672_10_gram22_right_eq : splitChild? row10672Orientation.signs box10672_10_gram22_run0 0 0 1 8 (179944284437561) true = box10672_10_gram22_right := by decide +kernel

private def box10672_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram22_left.bind (run row10672Orientation.signs 20 0x7052729192312130321032a9a9437591a391a34143109384403143104391a9814031519891844381))).map Grid.toRows)
private def box10672_10_gram23_run0 : Option (Grid 12) := box10672_10_gram23_run0Rows.map Grid.ofRows
private theorem box10672_10_gram23_run0_eq : (box10672_10_gram22_left.bind (run row10672Orientation.signs 20 0x7052729192312130321032a9a9437591a391a34143109384403143104391a9814031519891844381)) = box10672_10_gram23_run0 := by decide +kernel

private theorem box10672_10_gram23_run : box10672_10_gram22_left.bind (run row10672Orientation.signs 20 0x7052729192312130321032a9a9437591a391a34143109384403143104391a9814031519891844381) = box10672_10_gram23_run0 :=
  box10672_10_gram23_run0_eq

def box10672_10_gram23 : Tree 12 := .close 20 0x7052729192312130321032a9a9437591a391a34143109384403143104391a9814031519891844381
private theorem box10672_10_gram23_checked : box10672_10_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram23_run (by decide +kernel)

private def box10672_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram22_right.bind (run row10672Orientation.signs 7 0x7193759143919031519891844381))).map Grid.toRows)
private def box10672_10_gram24_run0 : Option (Grid 12) := box10672_10_gram24_run0Rows.map Grid.ofRows
private theorem box10672_10_gram24_run0_eq : (box10672_10_gram22_right.bind (run row10672Orientation.signs 7 0x7193759143919031519891844381)) = box10672_10_gram24_run0 := by decide +kernel

private theorem box10672_10_gram24_run : box10672_10_gram22_right.bind (run row10672Orientation.signs 7 0x7193759143919031519891844381) = box10672_10_gram24_run0 :=
  box10672_10_gram24_run0_eq

private def box10672_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram24_run0 0 0 1 10 (185444990900470) false).map Grid.toRows)
private def box10672_10_gram24_left : Option (Grid 12) := box10672_10_gram24_leftRows.map Grid.ofRows
private theorem box10672_10_gram24_left_eq : splitChild? row10672Orientation.signs box10672_10_gram24_run0 0 0 1 10 (185444990900470) false = box10672_10_gram24_left := by decide +kernel

private def box10672_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram24_run0 0 0 1 10 (185444990900470) true).map Grid.toRows)
private def box10672_10_gram24_right : Option (Grid 12) := box10672_10_gram24_rightRows.map Grid.ofRows
private theorem box10672_10_gram24_right_eq : splitChild? row10672Orientation.signs box10672_10_gram24_run0 0 0 1 10 (185444990900470) true = box10672_10_gram24_right := by decide +kernel

private def box10672_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram24_left.bind (run row10672Orientation.signs 4 0x321050a2a54121a0))).map Grid.toRows)
private def box10672_10_gram25_run0 : Option (Grid 12) := box10672_10_gram25_run0Rows.map Grid.ofRows
private theorem box10672_10_gram25_run0_eq : (box10672_10_gram24_left.bind (run row10672Orientation.signs 4 0x321050a2a54121a0)) = box10672_10_gram25_run0 := by decide +kernel

private theorem box10672_10_gram25_run : box10672_10_gram24_left.bind (run row10672Orientation.signs 4 0x321050a2a54121a0) = box10672_10_gram25_run0 :=
  box10672_10_gram25_run0_eq

private def box10672_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram25_run0 0 0 1 8 (193897981276167) false).map Grid.toRows)
private def box10672_10_gram25_left : Option (Grid 12) := box10672_10_gram25_leftRows.map Grid.ofRows
private theorem box10672_10_gram25_left_eq : splitChild? row10672Orientation.signs box10672_10_gram25_run0 0 0 1 8 (193897981276167) false = box10672_10_gram25_left := by decide +kernel

private def box10672_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_10_gram25_run0 0 0 1 8 (193897981276167) true).map Grid.toRows)
private def box10672_10_gram25_right : Option (Grid 12) := box10672_10_gram25_rightRows.map Grid.ofRows
private theorem box10672_10_gram25_right_eq : splitChild? row10672Orientation.signs box10672_10_gram25_run0 0 0 1 8 (193897981276167) true = box10672_10_gram25_right := by decide +kernel

private def box10672_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram25_left.bind (run row10672Orientation.signs 14 0x70527591729192717251213032a95198a943a391a98193814381a841))).map Grid.toRows)
private def box10672_10_gram26_run0 : Option (Grid 12) := box10672_10_gram26_run0Rows.map Grid.ofRows
private theorem box10672_10_gram26_run0_eq : (box10672_10_gram25_left.bind (run row10672Orientation.signs 14 0x70527591729192717251213032a95198a943a391a98193814381a841)) = box10672_10_gram26_run0 := by decide +kernel

private theorem box10672_10_gram26_run : box10672_10_gram25_left.bind (run row10672Orientation.signs 14 0x70527591729192717251213032a95198a943a391a98193814381a841) = box10672_10_gram26_run0 :=
  box10672_10_gram26_run0_eq

def box10672_10_gram26 : Tree 12 := .close 14 0x70527591729192717251213032a95198a943a391a98193814381a841
private theorem box10672_10_gram26_checked : box10672_10_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box10672_10_gram26_run (by decide +kernel)

private def box10672_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram25_right.bind (run row10672Orientation.signs 16 0x5291925195219580213032a951989384918492a3a943a391a9814381a8418031))).map Grid.toRows)
private def box10672_10_gram27_run0 : Option (Grid 12) := box10672_10_gram27_run0Rows.map Grid.ofRows
private theorem box10672_10_gram27_run0_eq : (box10672_10_gram25_right.bind (run row10672Orientation.signs 16 0x5291925195219580213032a951989384918492a3a943a391a9814381a8418031)) = box10672_10_gram27_run0 := by decide +kernel

private theorem box10672_10_gram27_run : box10672_10_gram25_right.bind (run row10672Orientation.signs 16 0x5291925195219580213032a951989384918492a3a943a391a9814381a8418031) = box10672_10_gram27_run0 :=
  box10672_10_gram27_run0_eq

def box10672_10_gram27 : Tree 12 := .close 16 0x5291925195219580213032a951989384918492a3a943a391a9814381a8418031
private theorem box10672_10_gram27_checked : box10672_10_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box10672_10_gram27_run (by decide +kernel)

def box10672_10_gram25 : Tree 12 := .split 4 0x321050a2a54121a0 1 8 (193897981276167) box10672_10_gram26 box10672_10_gram27
private theorem box10672_10_gram25_checked : box10672_10_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box10672_10_gram25_run box10672_10_gram25_left_eq box10672_10_gram25_right_eq box10672_10_gram26_checked box10672_10_gram27_checked

private def box10672_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_10_gram24_right.bind (run row10672Orientation.signs 15 0x705275917291927172512130321072a932a9a943a391a9819271a34121a0))).map Grid.toRows)
private def box10672_10_gram28_run0 : Option (Grid 12) := box10672_10_gram28_run0Rows.map Grid.ofRows
private theorem box10672_10_gram28_run0_eq : (box10672_10_gram24_right.bind (run row10672Orientation.signs 15 0x705275917291927172512130321072a932a9a943a391a9819271a34121a0)) = box10672_10_gram28_run0 := by decide +kernel

private theorem box10672_10_gram28_run : box10672_10_gram24_right.bind (run row10672Orientation.signs 15 0x705275917291927172512130321072a932a9a943a391a9819271a34121a0) = box10672_10_gram28_run0 :=
  box10672_10_gram28_run0_eq

def box10672_10_gram28 : Tree 12 := .close 15 0x705275917291927172512130321072a932a9a943a391a9819271a34121a0
private theorem box10672_10_gram28_checked : box10672_10_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box10672_10_gram28_run (by decide +kernel)

def box10672_10_gram24 : Tree 12 := .split 7 0x7193759143919031519891844381 1 10 (185444990900470) box10672_10_gram25 box10672_10_gram28
private theorem box10672_10_gram24_checked : box10672_10_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram24_run box10672_10_gram24_left_eq box10672_10_gram24_right_eq box10672_10_gram25_checked box10672_10_gram28_checked

def box10672_10_gram22 : Tree 12 := .split 2 0x51a4a041 1 8 (179944284437561) box10672_10_gram23 box10672_10_gram24
private theorem box10672_10_gram22_checked : box10672_10_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram22_run box10672_10_gram22_left_eq box10672_10_gram22_right_eq box10672_10_gram23_checked box10672_10_gram24_checked

def box10672_10_gram14 : Tree 12 := .split 2 0x43919184 1 10 (163038303686166) box10672_10_gram15 box10672_10_gram22
private theorem box10672_10_gram14_checked : box10672_10_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram14_run box10672_10_gram14_left_eq box10672_10_gram14_right_eq box10672_10_gram15_checked box10672_10_gram22_checked

def box10672_10_gram12 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (152036890760348) box10672_10_gram13 box10672_10_gram14
private theorem box10672_10_gram12_checked : box10672_10_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_10_gram12_run box10672_10_gram12_left_eq box10672_10_gram12_right_eq box10672_10_gram13_checked box10672_10_gram14_checked

def box10672_10_gram0 : Tree 12 := .split 8 0x2130321064a590834391213042103210 1 10 (118224929257558) box10672_10_gram1 box10672_10_gram12
private theorem box10672_10_gram0_checked : box10672_10_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_10_start = true :=
  Tree.checkToFrom_split_eq box10672_10_gram0_run box10672_10_gram0_left_eq box10672_10_gram0_right_eq box10672_10_gram1_checked box10672_10_gram12_checked

def box10672_10 : CoherenceTree 12 := .box box10672_10_gram0

theorem box10672_10_checked : box10672_10.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10672_10_gram0)
    box10672_10_start_eq box10672_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
