module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9611_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9611_10_start : Option (Grid 12) := box9611_10_startRows.map Grid.ofRows
private theorem box9611_10_start_eq : (some (angleStart row9611Pattern row9611Cuts (208959985835573, 209329421742506))) = box9611_10_start := by decide +kernel

private def box9611_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_start.bind (run row9611Orientation.signs 3 0x326096b84361))).map Grid.toRows)
private def box9611_10_gram0_run0 : Option (Grid 12) := box9611_10_gram0_run0Rows.map Grid.ofRows
private theorem box9611_10_gram0_run0_eq : (box9611_10_start.bind (run row9611Orientation.signs 3 0x326096b84361)) = box9611_10_gram0_run0 := by decide +kernel

private theorem box9611_10_gram0_run : box9611_10_start.bind (run row9611Orientation.signs 3 0x326096b84361) = box9611_10_gram0_run0 :=
  box9611_10_gram0_run0_eq

private def box9611_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram0_run0 0 0 1 9 (121023470286590) false).map Grid.toRows)
private def box9611_10_gram0_left : Option (Grid 12) := box9611_10_gram0_leftRows.map Grid.ofRows
private theorem box9611_10_gram0_left_eq : splitChild? row9611Orientation.signs box9611_10_gram0_run0 0 0 1 9 (121023470286590) false = box9611_10_gram0_left := by decide +kernel

private def box9611_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram0_run0 0 0 1 9 (121023470286590) true).map Grid.toRows)
private def box9611_10_gram0_right : Option (Grid 12) := box9611_10_gram0_rightRows.map Grid.ofRows
private theorem box9611_10_gram0_right_eq : splitChild? row9611Orientation.signs box9611_10_gram0_run0 0 0 1 9 (121023470286590) true = box9611_10_gram0_right := by decide +kernel

private def box9611_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box9611_10_gram1_run0 : Option (Grid 12) := box9611_10_gram1_run0Rows.map Grid.ofRows
private theorem box9611_10_gram1_run0_eq : (box9611_10_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031)) = box9611_10_gram1_run0 := by decide +kernel

private theorem box9611_10_gram1_run : box9611_10_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031) = box9611_10_gram1_run0 :=
  box9611_10_gram1_run0_eq

private def box9611_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram1_run0 0 0 1 8 (153861991192830) false).map Grid.toRows)
private def box9611_10_gram1_left : Option (Grid 12) := box9611_10_gram1_leftRows.map Grid.ofRows
private theorem box9611_10_gram1_left_eq : splitChild? row9611Orientation.signs box9611_10_gram1_run0 0 0 1 8 (153861991192830) false = box9611_10_gram1_left := by decide +kernel

private def box9611_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram1_run0 0 0 1 8 (153861991192830) true).map Grid.toRows)
private def box9611_10_gram1_right : Option (Grid 12) := box9611_10_gram1_rightRows.map Grid.ofRows
private theorem box9611_10_gram1_right_eq : splitChild? row9611Orientation.signs box9611_10_gram1_run0 0 0 1 8 (153861991192830) true = box9611_10_gram1_right := by decide +kernel

private def box9611_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram1_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381))).map Grid.toRows)
private def box9611_10_gram2_run0 : Option (Grid 12) := box9611_10_gram2_run0Rows.map Grid.ofRows
private theorem box9611_10_gram2_run0_eq : (box9611_10_gram1_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381)) = box9611_10_gram2_run0 := by decide +kernel

private theorem box9611_10_gram2_run : box9611_10_gram1_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381) = box9611_10_gram2_run0 :=
  box9611_10_gram2_run0_eq

def box9611_10_gram2 : Tree 12 := .close 11 0x43104086608460324361804140313240618481434381
private theorem box9611_10_gram2_checked : box9611_10_gram2.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram2_run (by decide +kernel)

private theorem box9611_10_gram3_run : box9611_10_gram1_right.bind (run row9611Orientation.signs 0 0x0) = box9611_10_gram1_right :=
  run_from_zero row9611Orientation.signs 0 box9611_10_gram1_right

private def box9611_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram1_right 0 0 1 9 (76870494558632) false).map Grid.toRows)
private def box9611_10_gram3_left : Option (Grid 12) := box9611_10_gram3_leftRows.map Grid.ofRows
private theorem box9611_10_gram3_left_eq : splitChild? row9611Orientation.signs box9611_10_gram1_right 0 0 1 9 (76870494558632) false = box9611_10_gram3_left := by decide +kernel

private def box9611_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram1_right 0 0 1 9 (76870494558632) true).map Grid.toRows)
private def box9611_10_gram3_right : Option (Grid 12) := box9611_10_gram3_rightRows.map Grid.ofRows
private theorem box9611_10_gram3_right_eq : splitChild? row9611Orientation.signs box9611_10_gram1_right 0 0 1 9 (76870494558632) true = box9611_10_gram3_right := by decide +kernel

private def box9611_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram3_left.bind (run row9611Orientation.signs 1 0x2140))).map Grid.toRows)
private def box9611_10_gram4_run0 : Option (Grid 12) := box9611_10_gram4_run0Rows.map Grid.ofRows
private theorem box9611_10_gram4_run0_eq : (box9611_10_gram3_left.bind (run row9611Orientation.signs 1 0x2140)) = box9611_10_gram4_run0 := by decide +kernel

private theorem box9611_10_gram4_run : box9611_10_gram3_left.bind (run row9611Orientation.signs 1 0x2140) = box9611_10_gram4_run0 :=
  box9611_10_gram4_run0_eq

private def box9611_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram4_run0 0 0 1 8 (181595706467668) false).map Grid.toRows)
private def box9611_10_gram4_left : Option (Grid 12) := box9611_10_gram4_leftRows.map Grid.ofRows
private theorem box9611_10_gram4_left_eq : splitChild? row9611Orientation.signs box9611_10_gram4_run0 0 0 1 8 (181595706467668) false = box9611_10_gram4_left := by decide +kernel

private def box9611_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram4_run0 0 0 1 8 (181595706467668) true).map Grid.toRows)
private def box9611_10_gram4_right : Option (Grid 12) := box9611_10_gram4_rightRows.map Grid.ofRows
private theorem box9611_10_gram4_right_eq : splitChild? row9611Orientation.signs box9611_10_gram4_run0 0 0 1 8 (181595706467668) true = box9611_10_gram4_right := by decide +kernel

private def box9611_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram4_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381))).map Grid.toRows)
private def box9611_10_gram5_run0 : Option (Grid 12) := box9611_10_gram5_run0Rows.map Grid.ofRows
private theorem box9611_10_gram5_run0_eq : (box9611_10_gram4_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381)) = box9611_10_gram5_run0 := by decide +kernel

private theorem box9611_10_gram5_run : box9611_10_gram4_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381) = box9611_10_gram5_run0 :=
  box9611_10_gram5_run0_eq

def box9611_10_gram5 : Tree 12 := .close 14 0x63212160213032102163603221306320321021636031324061844381
private theorem box9611_10_gram5_checked : box9611_10_gram5.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram5_run (by decide +kernel)

private def box9611_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram4_right.bind (run row9611Orientation.signs 13 0x32404031603287614361b06176316031b198b186618443818031))).map Grid.toRows)
private def box9611_10_gram6_run0 : Option (Grid 12) := box9611_10_gram6_run0Rows.map Grid.ofRows
private theorem box9611_10_gram6_run0_eq : (box9611_10_gram4_right.bind (run row9611Orientation.signs 13 0x32404031603287614361b06176316031b198b186618443818031)) = box9611_10_gram6_run0 := by decide +kernel

private theorem box9611_10_gram6_run : box9611_10_gram4_right.bind (run row9611Orientation.signs 13 0x32404031603287614361b06176316031b198b186618443818031) = box9611_10_gram6_run0 :=
  box9611_10_gram6_run0_eq

private def box9611_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram6_run0 0 0 1 9 (54794006694653) false).map Grid.toRows)
private def box9611_10_gram6_left : Option (Grid 12) := box9611_10_gram6_leftRows.map Grid.ofRows
private theorem box9611_10_gram6_left_eq : splitChild? row9611Orientation.signs box9611_10_gram6_run0 0 0 1 9 (54794006694653) false = box9611_10_gram6_left := by decide +kernel

private def box9611_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram6_run0 0 0 1 9 (54794006694653) true).map Grid.toRows)
private def box9611_10_gram6_right : Option (Grid 12) := box9611_10_gram6_rightRows.map Grid.ofRows
private theorem box9611_10_gram6_right_eq : splitChild? row9611Orientation.signs box9611_10_gram6_run0 0 0 1 9 (54794006694653) true = box9611_10_gram6_right := by decide +kernel

private def box9611_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram6_left.bind (run row9611Orientation.signs 30 0x93b7b39797b6b3767691b3719761b13076b993b7b376b3719761b13076b9b3719761931076b9b0989081976190b8b198b09890b69864978196419041))).map Grid.toRows)
private def box9611_10_gram7_run0 : Option (Grid 12) := box9611_10_gram7_run0Rows.map Grid.ofRows
private theorem box9611_10_gram7_run0_eq : (box9611_10_gram6_left.bind (run row9611Orientation.signs 30 0x93b7b39797b6b3767691b3719761b13076b993b7b376b3719761b13076b9b3719761931076b9b0989081976190b8b198b09890b69864978196419041)) = box9611_10_gram7_run0 := by decide +kernel

private theorem box9611_10_gram7_run : box9611_10_gram6_left.bind (run row9611Orientation.signs 30 0x93b7b39797b6b3767691b3719761b13076b993b7b376b3719761b13076b9b3719761931076b9b0989081976190b8b198b09890b69864978196419041) = box9611_10_gram7_run0 :=
  box9611_10_gram7_run0_eq

def box9611_10_gram7 : Tree 12 := .close 30 0x93b7b39797b6b3767691b3719761b13076b993b7b376b3719761b13076b9b3719761931076b9b0989081976190b8b198b09890b69864978196419041
private theorem box9611_10_gram7_checked : box9611_10_gram7.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram7_run (by decide +kernel)

private def box9611_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041))).map Grid.toRows)
private def box9611_10_gram8_run0 : Option (Grid 12) := box9611_10_gram8_run0Rows.map Grid.ofRows
private theorem box9611_10_gram8_run0_eq : (box9611_10_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041)) = box9611_10_gram8_run0 := by decide +kernel

private theorem box9611_10_gram8_run : box9611_10_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041) = box9611_10_gram8_run0 :=
  box9611_10_gram8_run0_eq

private def box9611_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram8_run0 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram8_left : Option (Grid 12) := box9611_10_gram8_leftRows.map Grid.ofRows
private theorem box9611_10_gram8_left_eq : splitChild? row9611Orientation.signs box9611_10_gram8_run0 0 0 1 8 (195462564105087) false = box9611_10_gram8_left := by decide +kernel

private def box9611_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram8_run0 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram8_right : Option (Grid 12) := box9611_10_gram8_rightRows.map Grid.ofRows
private theorem box9611_10_gram8_right_eq : splitChild? row9611Orientation.signs box9611_10_gram8_run0 0 0 1 8 (195462564105087) true = box9611_10_gram8_right := by decide +kernel

private def box9611_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram8_left.bind (run row9611Orientation.signs 32 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b260973021309310321090b8b198b09898647183216370636032879163819761876193619641603132402130321090b8b0986184718321638791638143819081408187618031))).map Grid.toRows)
private def box9611_10_gram9_run0 : Option (Grid 12) := box9611_10_gram9_run0Rows.map Grid.ofRows
private theorem box9611_10_gram9_run0_eq : (box9611_10_gram8_left.bind (run row9611Orientation.signs 32 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b260973021309310321090b8b198b09898647183216370636032879163819761876193619641603132402130321090b8b0986184718321638791638143819081408187618031)) = box9611_10_gram9_run0 := by decide +kernel

private def box9611_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram9_run0.bind (run row9611Orientation.signs 25 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b26097302130))).map Grid.toRows)
private def box9611_10_gram9_run32 : Option (Grid 12) := box9611_10_gram9_run32Rows.map Grid.ofRows
private theorem box9611_10_gram9_run32_eq : (box9611_10_gram9_run0.bind (run row9611Orientation.signs 25 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b26097302130)) = box9611_10_gram9_run32 := by decide +kernel

private theorem box9611_10_gram9_run : box9611_10_gram8_left.bind (run row9611Orientation.signs 57 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b260973021309310321090b8b198b09898647183216370636032879163819761876193619641603132402130321090b8b0986184718321638791638143819081408187618031) = box9611_10_gram9_run32 :=
  run_from_eq row9611Orientation.signs 32 25 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b260973021309310321090b8b198b09898647183216370636032879163819761876193619641603132402130321090b8b0986184718321638791638143819081408187618031 box9611_10_gram9_run0_eq (box9611_10_gram9_run32_eq)

def box9611_10_gram9 : Tree 12 := .close 57 0x97327291326192319321216021309210321093b7b376718392637263216360328791768132616031b3216321b260973021309310321090b8b198b09898647183216370636032879163819761876193619641603132402130321090b8b0986184718321638791638143819081408187618031
private theorem box9611_10_gram9_checked : box9611_10_gram9.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram9_run (by decide +kernel)

private def box9611_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram8_right.bind (run row9611Orientation.signs 15 0x619797b676919671976176b9718387919761876176b99864976196416184))).map Grid.toRows)
private def box9611_10_gram10_run0 : Option (Grid 12) := box9611_10_gram10_run0Rows.map Grid.ofRows
private theorem box9611_10_gram10_run0_eq : (box9611_10_gram8_right.bind (run row9611Orientation.signs 15 0x619797b676919671976176b9718387919761876176b99864976196416184)) = box9611_10_gram10_run0 := by decide +kernel

private theorem box9611_10_gram10_run : box9611_10_gram8_right.bind (run row9611Orientation.signs 15 0x619797b676919671976176b9718387919761876176b99864976196416184) = box9611_10_gram10_run0 :=
  box9611_10_gram10_run0_eq

def box9611_10_gram10 : Tree 12 := .close 15 0x619797b676919671976176b9718387919761876176b99864976196416184
private theorem box9611_10_gram10_checked : box9611_10_gram10.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram10_run (by decide +kernel)

def box9611_10_gram8 : Tree 12 := .split 3 0x986496419041 1 8 (195462564105087) box9611_10_gram9 box9611_10_gram10
private theorem box9611_10_gram8_checked : box9611_10_gram8.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram8_run box9611_10_gram8_left_eq box9611_10_gram8_right_eq box9611_10_gram9_checked box9611_10_gram10_checked

def box9611_10_gram6 : Tree 12 := .split 13 0x32404031603287614361b06176316031b198b186618443818031 1 9 (54794006694653) box9611_10_gram7 box9611_10_gram8
private theorem box9611_10_gram6_checked : box9611_10_gram6.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram6_run box9611_10_gram6_left_eq box9611_10_gram6_right_eq box9611_10_gram7_checked box9611_10_gram8_checked

def box9611_10_gram4 : Tree 12 := .split 1 0x2140 1 8 (181595706467668) box9611_10_gram5 box9611_10_gram6
private theorem box9611_10_gram4_checked : box9611_10_gram4.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram4_run box9611_10_gram4_left_eq box9611_10_gram4_right_eq box9611_10_gram5_checked box9611_10_gram6_checked

private def box9611_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram3_right.bind (run row9611Orientation.signs 2 0x2140b194))).map Grid.toRows)
private def box9611_10_gram11_run0 : Option (Grid 12) := box9611_10_gram11_run0Rows.map Grid.ofRows
private theorem box9611_10_gram11_run0_eq : (box9611_10_gram3_right.bind (run row9611Orientation.signs 2 0x2140b194)) = box9611_10_gram11_run0 := by decide +kernel

private theorem box9611_10_gram11_run : box9611_10_gram3_right.bind (run row9611Orientation.signs 2 0x2140b194) = box9611_10_gram11_run0 :=
  box9611_10_gram11_run0_eq

private def box9611_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram11_run0 0 0 1 8 (181595706467668) false).map Grid.toRows)
private def box9611_10_gram11_left : Option (Grid 12) := box9611_10_gram11_leftRows.map Grid.ofRows
private theorem box9611_10_gram11_left_eq : splitChild? row9611Orientation.signs box9611_10_gram11_run0 0 0 1 8 (181595706467668) false = box9611_10_gram11_left := by decide +kernel

private def box9611_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram11_run0 0 0 1 8 (181595706467668) true).map Grid.toRows)
private def box9611_10_gram11_right : Option (Grid 12) := box9611_10_gram11_rightRows.map Grid.ofRows
private theorem box9611_10_gram11_right_eq : splitChild? row9611Orientation.signs box9611_10_gram11_run0 0 0 1 8 (181595706467668) true = box9611_10_gram11_right := by decide +kernel

private def box9611_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram11_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381))).map Grid.toRows)
private def box9611_10_gram12_run0 : Option (Grid 12) := box9611_10_gram12_run0Rows.map Grid.ofRows
private theorem box9611_10_gram12_run0_eq : (box9611_10_gram11_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381)) = box9611_10_gram12_run0 := by decide +kernel

private theorem box9611_10_gram12_run : box9611_10_gram11_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381) = box9611_10_gram12_run0 :=
  box9611_10_gram12_run0_eq

def box9611_10_gram12 : Tree 12 := .close 14 0x63212160213032102163603221306320321021636031324061844381
private theorem box9611_10_gram12_checked : box9611_10_gram12.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram12_run (by decide +kernel)

private def box9611_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381))).map Grid.toRows)
private def box9611_10_gram13_run0 : Option (Grid 12) := box9611_10_gram13_run0Rows.map Grid.ofRows
private theorem box9611_10_gram13_run0_eq : (box9611_10_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381)) = box9611_10_gram13_run0 := by decide +kernel

private theorem box9611_10_gram13_run : box9611_10_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381) = box9611_10_gram13_run0 :=
  box9611_10_gram13_run0_eq

private def box9611_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram13_run0 0 0 1 9 (98946982422611) false).map Grid.toRows)
private def box9611_10_gram13_left : Option (Grid 12) := box9611_10_gram13_leftRows.map Grid.ofRows
private theorem box9611_10_gram13_left_eq : splitChild? row9611Orientation.signs box9611_10_gram13_run0 0 0 1 9 (98946982422611) false = box9611_10_gram13_left := by decide +kernel

private def box9611_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram13_run0 0 0 1 9 (98946982422611) true).map Grid.toRows)
private def box9611_10_gram13_right : Option (Grid 12) := box9611_10_gram13_rightRows.map Grid.ofRows
private theorem box9611_10_gram13_right_eq : splitChild? row9611Orientation.signs box9611_10_gram13_run0 0 0 1 9 (98946982422611) true = box9611_10_gram13_right := by decide +kernel

private def box9611_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram13_left.bind (run row9611Orientation.signs 3 0x87b997619641))).map Grid.toRows)
private def box9611_10_gram14_run0 : Option (Grid 12) := box9611_10_gram14_run0Rows.map Grid.ofRows
private theorem box9611_10_gram14_run0_eq : (box9611_10_gram13_left.bind (run row9611Orientation.signs 3 0x87b997619641)) = box9611_10_gram14_run0 := by decide +kernel

private theorem box9611_10_gram14_run : box9611_10_gram13_left.bind (run row9611Orientation.signs 3 0x87b997619641) = box9611_10_gram14_run0 :=
  box9611_10_gram14_run0_eq

private def box9611_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram14_run0 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram14_left : Option (Grid 12) := box9611_10_gram14_leftRows.map Grid.ofRows
private theorem box9611_10_gram14_left_eq : splitChild? row9611Orientation.signs box9611_10_gram14_run0 0 0 1 8 (195462564105087) false = box9611_10_gram14_left := by decide +kernel

private def box9611_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram14_run0 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram14_right : Option (Grid 12) := box9611_10_gram14_rightRows.map Grid.ofRows
private theorem box9611_10_gram14_right_eq : splitChild? row9611Orientation.signs box9611_10_gram14_run0 0 0 1 8 (195462564105087) true = box9611_10_gram14_right := by decide +kernel

private def box9611_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram14_left.bind (run row9611Orientation.signs 32 0x614343929372934261327291927143619261726132619241723163212160213032107183726342632163603276b1879187613261603163212130321098647183216387916381876143619641763132402130b19861844381408198418031))).map Grid.toRows)
private def box9611_10_gram15_run0 : Option (Grid 12) := box9611_10_gram15_run0Rows.map Grid.ofRows
private theorem box9611_10_gram15_run0_eq : (box9611_10_gram14_left.bind (run row9611Orientation.signs 32 0x614343929372934261327291927143619261726132619241723163212160213032107183726342632163603276b1879187613261603163212130321098647183216387916381876143619641763132402130b19861844381408198418031)) = box9611_10_gram15_run0 := by decide +kernel

private def box9611_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram15_run0.bind (run row9611Orientation.signs 15 0x614343929372934261327291927143619261726132619241723163212160))).map Grid.toRows)
private def box9611_10_gram15_run32 : Option (Grid 12) := box9611_10_gram15_run32Rows.map Grid.ofRows
private theorem box9611_10_gram15_run32_eq : (box9611_10_gram15_run0.bind (run row9611Orientation.signs 15 0x614343929372934261327291927143619261726132619241723163212160)) = box9611_10_gram15_run32 := by decide +kernel

private theorem box9611_10_gram15_run : box9611_10_gram14_left.bind (run row9611Orientation.signs 47 0x614343929372934261327291927143619261726132619241723163212160213032107183726342632163603276b1879187613261603163212130321098647183216387916381876143619641763132402130b19861844381408198418031) = box9611_10_gram15_run32 :=
  run_from_eq row9611Orientation.signs 32 15 0x614343929372934261327291927143619261726132619241723163212160213032107183726342632163603276b1879187613261603163212130321098647183216387916381876143619641763132402130b19861844381408198418031 box9611_10_gram15_run0_eq (box9611_10_gram15_run32_eq)

def box9611_10_gram15 : Tree 12 := .close 47 0x614343929372934261327291927143619261726132619241723163212160213032107183726342632163603276b1879187613261603163212130321098647183216387916381876143619641763132402130b19861844381408198418031
private theorem box9611_10_gram15_checked : box9611_10_gram15.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram15_run (by decide +kernel)

private def box9611_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram14_right.bind (run row9611Orientation.signs 30 0x96747463769196719761632076b974b9b4966084718387919671976187614031718376b187917681876143619641b198618471838791438187619841))).map Grid.toRows)
private def box9611_10_gram16_run0 : Option (Grid 12) := box9611_10_gram16_run0Rows.map Grid.ofRows
private theorem box9611_10_gram16_run0_eq : (box9611_10_gram14_right.bind (run row9611Orientation.signs 30 0x96747463769196719761632076b974b9b4966084718387919671976187614031718376b187917681876143619641b198618471838791438187619841)) = box9611_10_gram16_run0 := by decide +kernel

private theorem box9611_10_gram16_run : box9611_10_gram14_right.bind (run row9611Orientation.signs 30 0x96747463769196719761632076b974b9b4966084718387919671976187614031718376b187917681876143619641b198618471838791438187619841) = box9611_10_gram16_run0 :=
  box9611_10_gram16_run0_eq

def box9611_10_gram16 : Tree 12 := .close 30 0x96747463769196719761632076b974b9b4966084718387919671976187614031718376b187917681876143619641b198618471838791438187619841
private theorem box9611_10_gram16_checked : box9611_10_gram16.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram16_run (by decide +kernel)

def box9611_10_gram14 : Tree 12 := .split 3 0x87b997619641 1 8 (195462564105087) box9611_10_gram15 box9611_10_gram16
private theorem box9611_10_gram14_checked : box9611_10_gram14.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram14_run box9611_10_gram14_left_eq box9611_10_gram14_right_eq box9611_10_gram15_checked box9611_10_gram16_checked

private theorem box9611_10_gram17_run : box9611_10_gram13_right.bind (run row9611Orientation.signs 0 0x0) = box9611_10_gram13_right :=
  run_from_zero row9611Orientation.signs 0 box9611_10_gram13_right

private def box9611_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram13_right 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram17_left : Option (Grid 12) := box9611_10_gram17_leftRows.map Grid.ofRows
private theorem box9611_10_gram17_left_eq : splitChild? row9611Orientation.signs box9611_10_gram13_right 0 0 1 8 (195462564105087) false = box9611_10_gram17_left := by decide +kernel

private def box9611_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram13_right 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram17_right : Option (Grid 12) := box9611_10_gram17_rightRows.map Grid.ofRows
private theorem box9611_10_gram17_right_eq : splitChild? row9611Orientation.signs box9611_10_gram13_right 0 0 1 8 (195462564105087) true = box9611_10_gram17_right := by decide +kernel

private def box9611_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram17_left.bind (run row9611Orientation.signs 32 0x93b6b376769396439361436163212130321093b7b376b364216397613261632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031))).map Grid.toRows)
private def box9611_10_gram18_run0 : Option (Grid 12) := box9611_10_gram18_run0Rows.map Grid.ofRows
private theorem box9611_10_gram18_run0_eq : (box9611_10_gram17_left.bind (run row9611Orientation.signs 32 0x93b6b376769396439361436163212130321093b7b376b364216397613261632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031)) = box9611_10_gram18_run0 := by decide +kernel

private def box9611_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram18_run0.bind (run row9611Orientation.signs 3 0x93b6b3767693))).map Grid.toRows)
private def box9611_10_gram18_run32 : Option (Grid 12) := box9611_10_gram18_run32Rows.map Grid.ofRows
private theorem box9611_10_gram18_run32_eq : (box9611_10_gram18_run0.bind (run row9611Orientation.signs 3 0x93b6b3767693)) = box9611_10_gram18_run32 := by decide +kernel

private theorem box9611_10_gram18_run : box9611_10_gram17_left.bind (run row9611Orientation.signs 35 0x93b6b376769396439361436163212130321093b7b376b364216397613261632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031) = box9611_10_gram18_run32 :=
  run_from_eq row9611Orientation.signs 32 3 0x93b6b376769396439361436163212130321093b7b376b364216397613261632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031 box9611_10_gram18_run0_eq (box9611_10_gram18_run32_eq)

def box9611_10_gram18 : Tree 12 := .close 35 0x93b6b376769396439361436163212130321093b7b376b364216397613261632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031
private theorem box9611_10_gram18_checked : box9611_10_gram18.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram18_run (by decide +kernel)

private def box9611_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram17_right.bind (run row9611Orientation.signs 32 0x819393b7b376764174b9b39893b771839761876174617430b39893b771837083706387b974b9b39893b76084b36497619361b496b376638476b14361964193414031b19861844381876198418031))).map Grid.toRows)
private def box9611_10_gram19_run0 : Option (Grid 12) := box9611_10_gram19_run0Rows.map Grid.ofRows
private theorem box9611_10_gram19_run0_eq : (box9611_10_gram17_right.bind (run row9611Orientation.signs 32 0x819393b7b376764174b9b39893b771839761876174617430b39893b771837083706387b974b9b39893b76084b36497619361b496b376638476b14361964193414031b19861844381876198418031)) = box9611_10_gram19_run0 := by decide +kernel

private def box9611_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram19_run0.bind (run row9611Orientation.signs 7 0x819393b7b376764174b9b39893b7))).map Grid.toRows)
private def box9611_10_gram19_run32 : Option (Grid 12) := box9611_10_gram19_run32Rows.map Grid.ofRows
private theorem box9611_10_gram19_run32_eq : (box9611_10_gram19_run0.bind (run row9611Orientation.signs 7 0x819393b7b376764174b9b39893b7)) = box9611_10_gram19_run32 := by decide +kernel

private theorem box9611_10_gram19_run : box9611_10_gram17_right.bind (run row9611Orientation.signs 39 0x819393b7b376764174b9b39893b771839761876174617430b39893b771837083706387b974b9b39893b76084b36497619361b496b376638476b14361964193414031b19861844381876198418031) = box9611_10_gram19_run32 :=
  run_from_eq row9611Orientation.signs 32 7 0x819393b7b376764174b9b39893b771839761876174617430b39893b771837083706387b974b9b39893b76084b36497619361b496b376638476b14361964193414031b19861844381876198418031 box9611_10_gram19_run0_eq (box9611_10_gram19_run32_eq)

def box9611_10_gram19 : Tree 12 := .close 39 0x819393b7b376764174b9b39893b771839761876174617430b39893b771837083706387b974b9b39893b76084b36497619361b496b376638476b14361964193414031b19861844381876198418031
private theorem box9611_10_gram19_checked : box9611_10_gram19.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram19_run (by decide +kernel)

def box9611_10_gram17 : Tree 12 := .split 0 0x0 1 8 (195462564105087) box9611_10_gram18 box9611_10_gram19
private theorem box9611_10_gram17_checked : box9611_10_gram17.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram17_run box9611_10_gram17_left_eq box9611_10_gram17_right_eq box9611_10_gram18_checked box9611_10_gram19_checked

def box9611_10_gram13 : Tree 12 := .split 6 0x324040314361763161844381 1 9 (98946982422611) box9611_10_gram14 box9611_10_gram17
private theorem box9611_10_gram13_checked : box9611_10_gram13.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram13_run box9611_10_gram13_left_eq box9611_10_gram13_right_eq box9611_10_gram14_checked box9611_10_gram17_checked

def box9611_10_gram11 : Tree 12 := .split 2 0x2140b194 1 8 (181595706467668) box9611_10_gram12 box9611_10_gram13
private theorem box9611_10_gram11_checked : box9611_10_gram11.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram11_run box9611_10_gram11_left_eq box9611_10_gram11_right_eq box9611_10_gram12_checked box9611_10_gram13_checked

def box9611_10_gram3 : Tree 12 := .split 0 0x0 1 9 (76870494558632) box9611_10_gram4 box9611_10_gram11
private theorem box9611_10_gram3_checked : box9611_10_gram3.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram3_run box9611_10_gram3_left_eq box9611_10_gram3_right_eq box9611_10_gram4_checked box9611_10_gram11_checked

def box9611_10_gram1 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (153861991192830) box9611_10_gram2 box9611_10_gram3
private theorem box9611_10_gram1_checked : box9611_10_gram1.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram1_run box9611_10_gram1_left_eq box9611_10_gram1_right_eq box9611_10_gram2_checked box9611_10_gram3_checked

private def box9611_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box9611_10_gram20_run0 : Option (Grid 12) := box9611_10_gram20_run0Rows.map Grid.ofRows
private theorem box9611_10_gram20_run0_eq : (box9611_10_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031)) = box9611_10_gram20_run0 := by decide +kernel

private theorem box9611_10_gram20_run : box9611_10_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031) = box9611_10_gram20_run0 :=
  box9611_10_gram20_run0_eq

private def box9611_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram20_run0 0 0 1 8 (153861991192830) false).map Grid.toRows)
private def box9611_10_gram20_left : Option (Grid 12) := box9611_10_gram20_leftRows.map Grid.ofRows
private theorem box9611_10_gram20_left_eq : splitChild? row9611Orientation.signs box9611_10_gram20_run0 0 0 1 8 (153861991192830) false = box9611_10_gram20_left := by decide +kernel

private def box9611_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram20_run0 0 0 1 8 (153861991192830) true).map Grid.toRows)
private def box9611_10_gram20_right : Option (Grid 12) := box9611_10_gram20_rightRows.map Grid.ofRows
private theorem box9611_10_gram20_right_eq : splitChild? row9611Orientation.signs box9611_10_gram20_run0 0 0 1 8 (153861991192830) true = box9611_10_gram20_right := by decide +kernel

private def box9611_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram20_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381))).map Grid.toRows)
private def box9611_10_gram21_run0 : Option (Grid 12) := box9611_10_gram21_run0Rows.map Grid.ofRows
private theorem box9611_10_gram21_run0_eq : (box9611_10_gram20_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381)) = box9611_10_gram21_run0 := by decide +kernel

private theorem box9611_10_gram21_run : box9611_10_gram20_left.bind (run row9611Orientation.signs 11 0x43104086608460324361804140313240618481434381) = box9611_10_gram21_run0 :=
  box9611_10_gram21_run0_eq

def box9611_10_gram21 : Tree 12 := .close 11 0x43104086608460324361804140313240618481434381
private theorem box9611_10_gram21_checked : box9611_10_gram21.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram21_run (by decide +kernel)

private theorem box9611_10_gram22_run : box9611_10_gram20_right.bind (run row9611Orientation.signs 0 0x0) = box9611_10_gram20_right :=
  run_from_zero row9611Orientation.signs 0 box9611_10_gram20_right

private def box9611_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram20_right 0 0 1 9 (165176446014548) false).map Grid.toRows)
private def box9611_10_gram22_left : Option (Grid 12) := box9611_10_gram22_leftRows.map Grid.ofRows
private theorem box9611_10_gram22_left_eq : splitChild? row9611Orientation.signs box9611_10_gram20_right 0 0 1 9 (165176446014548) false = box9611_10_gram22_left := by decide +kernel

private def box9611_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram20_right 0 0 1 9 (165176446014548) true).map Grid.toRows)
private def box9611_10_gram22_right : Option (Grid 12) := box9611_10_gram22_rightRows.map Grid.ofRows
private theorem box9611_10_gram22_right_eq : splitChild? row9611Orientation.signs box9611_10_gram20_right 0 0 1 9 (165176446014548) true = box9611_10_gram22_right := by decide +kernel

private def box9611_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram22_left.bind (run row9611Orientation.signs 1 0x2140))).map Grid.toRows)
private def box9611_10_gram23_run0 : Option (Grid 12) := box9611_10_gram23_run0Rows.map Grid.ofRows
private theorem box9611_10_gram23_run0_eq : (box9611_10_gram22_left.bind (run row9611Orientation.signs 1 0x2140)) = box9611_10_gram23_run0 := by decide +kernel

private theorem box9611_10_gram23_run : box9611_10_gram22_left.bind (run row9611Orientation.signs 1 0x2140) = box9611_10_gram23_run0 :=
  box9611_10_gram23_run0_eq

private def box9611_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram23_run0 0 0 1 8 (181595706467668) false).map Grid.toRows)
private def box9611_10_gram23_left : Option (Grid 12) := box9611_10_gram23_leftRows.map Grid.ofRows
private theorem box9611_10_gram23_left_eq : splitChild? row9611Orientation.signs box9611_10_gram23_run0 0 0 1 8 (181595706467668) false = box9611_10_gram23_left := by decide +kernel

private def box9611_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram23_run0 0 0 1 8 (181595706467668) true).map Grid.toRows)
private def box9611_10_gram23_right : Option (Grid 12) := box9611_10_gram23_rightRows.map Grid.ofRows
private theorem box9611_10_gram23_right_eq : splitChild? row9611Orientation.signs box9611_10_gram23_run0 0 0 1 8 (181595706467668) true = box9611_10_gram23_right := by decide +kernel

private def box9611_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram23_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381))).map Grid.toRows)
private def box9611_10_gram24_run0 : Option (Grid 12) := box9611_10_gram24_run0Rows.map Grid.ofRows
private theorem box9611_10_gram24_run0_eq : (box9611_10_gram23_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381)) = box9611_10_gram24_run0 := by decide +kernel

private theorem box9611_10_gram24_run : box9611_10_gram23_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381) = box9611_10_gram24_run0 :=
  box9611_10_gram24_run0_eq

def box9611_10_gram24 : Tree 12 := .close 14 0x63212160213032102163603221306320321021636031324061844381
private theorem box9611_10_gram24_checked : box9611_10_gram24.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram24_run (by decide +kernel)

private def box9611_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram23_right.bind (run row9611Orientation.signs 4 0x3240436161844381))).map Grid.toRows)
private def box9611_10_gram25_run0 : Option (Grid 12) := box9611_10_gram25_run0Rows.map Grid.ofRows
private theorem box9611_10_gram25_run0_eq : (box9611_10_gram23_right.bind (run row9611Orientation.signs 4 0x3240436161844381)) = box9611_10_gram25_run0 := by decide +kernel

private theorem box9611_10_gram25_run : box9611_10_gram23_right.bind (run row9611Orientation.signs 4 0x3240436161844381) = box9611_10_gram25_run0 :=
  box9611_10_gram25_run0_eq

private def box9611_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram25_run0 0 0 1 9 (143099958150569) false).map Grid.toRows)
private def box9611_10_gram25_left : Option (Grid 12) := box9611_10_gram25_leftRows.map Grid.ofRows
private theorem box9611_10_gram25_left_eq : splitChild? row9611Orientation.signs box9611_10_gram25_run0 0 0 1 9 (143099958150569) false = box9611_10_gram25_left := by decide +kernel

private def box9611_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram25_run0 0 0 1 9 (143099958150569) true).map Grid.toRows)
private def box9611_10_gram25_right : Option (Grid 12) := box9611_10_gram25_rightRows.map Grid.ofRows
private theorem box9611_10_gram25_right_eq : splitChild? row9611Orientation.signs box9611_10_gram25_run0 0 0 1 9 (143099958150569) true = box9611_10_gram25_right := by decide +kernel

private def box9611_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram25_left.bind (run row9611Orientation.signs 4 0xb194b49696419041))).map Grid.toRows)
private def box9611_10_gram26_run0 : Option (Grid 12) := box9611_10_gram26_run0Rows.map Grid.ofRows
private theorem box9611_10_gram26_run0_eq : (box9611_10_gram25_left.bind (run row9611Orientation.signs 4 0xb194b49696419041)) = box9611_10_gram26_run0 := by decide +kernel

private theorem box9611_10_gram26_run : box9611_10_gram25_left.bind (run row9611Orientation.signs 4 0xb194b49696419041) = box9611_10_gram26_run0 :=
  box9611_10_gram26_run0_eq

private def box9611_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram26_run0 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram26_left : Option (Grid 12) := box9611_10_gram26_leftRows.map Grid.ofRows
private theorem box9611_10_gram26_left_eq : splitChild? row9611Orientation.signs box9611_10_gram26_run0 0 0 1 8 (195462564105087) false = box9611_10_gram26_left := by decide +kernel

private def box9611_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram26_run0 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram26_right : Option (Grid 12) := box9611_10_gram26_rightRows.map Grid.ofRows
private theorem box9611_10_gram26_right_eq : splitChild? row9611Orientation.signs box9611_10_gram26_run0 0 0 1 8 (195462564105087) true = box9611_10_gram26_right := by decide +kernel

private def box9611_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram26_left.bind (run row9611Orientation.signs 32 0x97a575839763534276b1936143613261632195402130321087b975a993b7b376b364426371632163504297613261403163219540213032102163504276b1638143619641763140313240b198618443819081408198418031))).map Grid.toRows)
private def box9611_10_gram27_run0 : Option (Grid 12) := box9611_10_gram27_run0Rows.map Grid.ofRows
private theorem box9611_10_gram27_run0_eq : (box9611_10_gram26_left.bind (run row9611Orientation.signs 32 0x97a575839763534276b1936143613261632195402130321087b975a993b7b376b364426371632163504297613261403163219540213032102163504276b1638143619641763140313240b198618443819081408198418031)) = box9611_10_gram27_run0 := by decide +kernel

private def box9611_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram27_run0.bind (run row9611Orientation.signs 12 0x97a575839763534276b19361436132616321954021303210))).map Grid.toRows)
private def box9611_10_gram27_run32 : Option (Grid 12) := box9611_10_gram27_run32Rows.map Grid.ofRows
private theorem box9611_10_gram27_run32_eq : (box9611_10_gram27_run0.bind (run row9611Orientation.signs 12 0x97a575839763534276b19361436132616321954021303210)) = box9611_10_gram27_run32 := by decide +kernel

private theorem box9611_10_gram27_run : box9611_10_gram26_left.bind (run row9611Orientation.signs 44 0x97a575839763534276b1936143613261632195402130321087b975a993b7b376b364426371632163504297613261403163219540213032102163504276b1638143619641763140313240b198618443819081408198418031) = box9611_10_gram27_run32 :=
  run_from_eq row9611Orientation.signs 32 12 0x97a575839763534276b1936143613261632195402130321087b975a993b7b376b364426371632163504297613261403163219540213032102163504276b1638143619641763140313240b198618443819081408198418031 box9611_10_gram27_run0_eq (box9611_10_gram27_run32_eq)

def box9611_10_gram27 : Tree 12 := .close 44 0x97a575839763534276b1936143613261632195402130321087b975a993b7b376b364426371632163504297613261403163219540213032102163504276b1638143619641763140313240b198618443819081408198418031
private theorem box9611_10_gram27_checked : box9611_10_gram27.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram27_run (by decide +kernel)

private def box9611_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram26_right.bind (run row9611Orientation.signs 32 0x619797a5718376b1976187619540754074b975a995a77583718370835062658053809540534087b975a9608450629761603140316580954063846084504276b18761436196417631403196b8b19861844381908198418031))).map Grid.toRows)
private def box9611_10_gram28_run0 : Option (Grid 12) := box9611_10_gram28_run0Rows.map Grid.ofRows
private theorem box9611_10_gram28_run0_eq : (box9611_10_gram26_right.bind (run row9611Orientation.signs 32 0x619797a5718376b1976187619540754074b975a995a77583718370835062658053809540534087b975a9608450629761603140316580954063846084504276b18761436196417631403196b8b19861844381908198418031)) = box9611_10_gram28_run0 := by decide +kernel

private def box9611_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram28_run0.bind (run row9611Orientation.signs 12 0x619797a5718376b1976187619540754074b975a995a77583))).map Grid.toRows)
private def box9611_10_gram28_run32 : Option (Grid 12) := box9611_10_gram28_run32Rows.map Grid.ofRows
private theorem box9611_10_gram28_run32_eq : (box9611_10_gram28_run0.bind (run row9611Orientation.signs 12 0x619797a5718376b1976187619540754074b975a995a77583)) = box9611_10_gram28_run32 := by decide +kernel

private theorem box9611_10_gram28_run : box9611_10_gram26_right.bind (run row9611Orientation.signs 44 0x619797a5718376b1976187619540754074b975a995a77583718370835062658053809540534087b975a9608450629761603140316580954063846084504276b18761436196417631403196b8b19861844381908198418031) = box9611_10_gram28_run32 :=
  run_from_eq row9611Orientation.signs 32 12 0x619797a5718376b1976187619540754074b975a995a77583718370835062658053809540534087b975a9608450629761603140316580954063846084504276b18761436196417631403196b8b19861844381908198418031 box9611_10_gram28_run0_eq (box9611_10_gram28_run32_eq)

def box9611_10_gram28 : Tree 12 := .close 44 0x619797a5718376b1976187619540754074b975a995a77583718370835062658053809540534087b975a9608450629761603140316580954063846084504276b18761436196417631403196b8b19861844381908198418031
private theorem box9611_10_gram28_checked : box9611_10_gram28.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram28_run (by decide +kernel)

def box9611_10_gram26 : Tree 12 := .split 4 0xb194b49696419041 1 8 (195462564105087) box9611_10_gram27 box9611_10_gram28
private theorem box9611_10_gram26_checked : box9611_10_gram26.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram26_run box9611_10_gram26_left_eq box9611_10_gram26_right_eq box9611_10_gram27_checked box9611_10_gram28_checked

private def box9611_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram25_right.bind (run row9611Orientation.signs 3 0xa19451949041))).map Grid.toRows)
private def box9611_10_gram29_run0 : Option (Grid 12) := box9611_10_gram29_run0Rows.map Grid.ofRows
private theorem box9611_10_gram29_run0_eq : (box9611_10_gram25_right.bind (run row9611Orientation.signs 3 0xa19451949041)) = box9611_10_gram29_run0 := by decide +kernel

private theorem box9611_10_gram29_run : box9611_10_gram25_right.bind (run row9611Orientation.signs 3 0xa19451949041) = box9611_10_gram29_run0 :=
  box9611_10_gram29_run0_eq

private def box9611_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram29_run0 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram29_left : Option (Grid 12) := box9611_10_gram29_leftRows.map Grid.ofRows
private theorem box9611_10_gram29_left_eq : splitChild? row9611Orientation.signs box9611_10_gram29_run0 0 0 1 8 (195462564105087) false = box9611_10_gram29_left := by decide +kernel

private def box9611_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram29_run0 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram29_right : Option (Grid 12) := box9611_10_gram29_rightRows.map Grid.ofRows
private theorem box9611_10_gram29_right_eq : splitChild? row9611Orientation.signs box9611_10_gram29_run0 0 0 1 8 (195462564105087) true = box9611_10_gram29_right := by decide +kernel

private def box9611_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram29_left.bind (run row9611Orientation.signs 32 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580954021303210a4b9b496b1962163506276b1638143619641763160314031658032402130321096b8b198b1866184608421639681638143819081408198418031))).map Grid.toRows)
private def box9611_10_gram30_run0 : Option (Grid 12) := box9611_10_gram30_run0Rows.map Grid.ofRows
private theorem box9611_10_gram30_run0_eq : (box9611_10_gram29_left.bind (run row9611Orientation.signs 32 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580954021303210a4b9b496b1962163506276b1638143619641763160314031658032402130321096b8b198b1866184608421639681638143819081408198418031)) = box9611_10_gram30_run0 := by decide +kernel

private def box9611_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram30_run0.bind (run row9611Orientation.signs 32 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580))).map Grid.toRows)
private def box9611_10_gram30_run32 : Option (Grid 12) := box9611_10_gram30_run32Rows.map Grid.ofRows
private theorem box9611_10_gram30_run32_eq : (box9611_10_gram30_run0.bind (run row9611Orientation.signs 32 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580)) = box9611_10_gram30_run32 := by decide +kernel

private def box9611_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram30_run32.bind (run row9611Orientation.signs 9 0x90a5a075a074756370635362506276327432))).map Grid.toRows)
private def box9611_10_gram30_run64 : Option (Grid 12) := box9611_10_gram30_run64Rows.map Grid.ofRows
private theorem box9611_10_gram30_run64_eq : (box9611_10_gram30_run32.bind (run row9611Orientation.signs 9 0x90a5a075a074756370635362506276327432)) = box9611_10_gram30_run64 := by decide +kernel

private theorem box9611_10_gram30_run : box9611_10_gram29_left.bind (run row9611Orientation.signs 73 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580954021303210a4b9b496b1962163506276b1638143619641763160314031658032402130321096b8b198b1866184608421639681638143819081408198418031) = box9611_10_gram30_run64 :=
  run_from_eq row9611Orientation.signs 32 41 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580954021303210a4b9b496b1962163506276b1638143619641763160314031658032402130321096b8b198b1866184608421639681638143819081408198418031 box9611_10_gram30_run0_eq (run_from_eq row9611Orientation.signs 32 9 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580 box9611_10_gram30_run32_eq (box9611_10_gram30_run64_eq))

def box9611_10_gram30 : Tree 12 := .close 73 0x90a5a075a074756370635362506276327432603276b195614361326190617251603165216321518065402130321074b975a951a9b194a09472634263716321635062603276b1976132616031403163216580954021303210a4b9b496b1962163506276b1638143619641763160314031658032402130321096b8b198b1866184608421639681638143819081408198418031
private theorem box9611_10_gram30_checked : box9611_10_gram30.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram30_run (by decide +kernel)

private def box9611_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram29_right.bind (run row9611Orientation.signs 32 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b16490837163506276b19761b5619361603140316580954096b8b896b496b196638460849083504276b19361436196417631403196b8b598b198b186638461845184438198418031))).map Grid.toRows)
private def box9611_10_gram31_run0 : Option (Grid 12) := box9611_10_gram31_run0Rows.map Grid.ofRows
private theorem box9611_10_gram31_run0_eq : (box9611_10_gram29_right.bind (run row9611Orientation.signs 32 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b16490837163506276b19761b5619361603140316580954096b8b896b496b196638460849083504276b19361436196417631403196b8b598b198b186638461845184438198418031)) = box9611_10_gram31_run0 := by decide +kernel

private def box9611_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram31_run0.bind (run row9611Orientation.signs 31 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b164908371635062))).map Grid.toRows)
private def box9611_10_gram31_run32 : Option (Grid 12) := box9611_10_gram31_run32Rows.map Grid.ofRows
private theorem box9611_10_gram31_run32_eq : (box9611_10_gram31_run0.bind (run row9611Orientation.signs 31 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b164908371635062)) = box9611_10_gram31_run32 := by decide +kernel

private theorem box9611_10_gram31_run : box9611_10_gram29_right.bind (run row9611Orientation.signs 63 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b16490837163506276b19761b5619361603140316580954096b8b896b496b196638460849083504276b19361436196417631403196b8b598b198b186638461845184438198418031) = box9611_10_gram31_run32 :=
  run_from_eq row9611Orientation.signs 32 31 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b16490837163506276b19761b5619361603140316580954096b8b896b496b196638460849083504276b19361436196417631403196b8b598b198b186638461845184438198418031 box9611_10_gram31_run0_eq (box9611_10_gram31_run32_eq)

def box9611_10_gram31 : Tree 12 := .close 63 0x97a575b1b5719761b561954175a951a951b895a7b896b196716396b176b175b1b5719761b5619540632075a951a951b8b896b1966084b16490837163506276b19761b5619361603140316580954096b8b896b496b196638460849083504276b19361436196417631403196b8b598b198b186638461845184438198418031
private theorem box9611_10_gram31_checked : box9611_10_gram31.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram31_run (by decide +kernel)

def box9611_10_gram29 : Tree 12 := .split 3 0xa19451949041 1 8 (195462564105087) box9611_10_gram30 box9611_10_gram31
private theorem box9611_10_gram29_checked : box9611_10_gram29.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram29_run box9611_10_gram29_left_eq box9611_10_gram29_right_eq box9611_10_gram30_checked box9611_10_gram31_checked

def box9611_10_gram25 : Tree 12 := .split 4 0x3240436161844381 1 9 (143099958150569) box9611_10_gram26 box9611_10_gram29
private theorem box9611_10_gram25_checked : box9611_10_gram25.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram25_run box9611_10_gram25_left_eq box9611_10_gram25_right_eq box9611_10_gram26_checked box9611_10_gram29_checked

def box9611_10_gram23 : Tree 12 := .split 1 0x2140 1 8 (181595706467668) box9611_10_gram24 box9611_10_gram25
private theorem box9611_10_gram23_checked : box9611_10_gram23.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram23_run box9611_10_gram23_left_eq box9611_10_gram23_right_eq box9611_10_gram24_checked box9611_10_gram25_checked

private def box9611_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram22_right.bind (run row9611Orientation.signs 1 0x2140))).map Grid.toRows)
private def box9611_10_gram32_run0 : Option (Grid 12) := box9611_10_gram32_run0Rows.map Grid.ofRows
private theorem box9611_10_gram32_run0_eq : (box9611_10_gram22_right.bind (run row9611Orientation.signs 1 0x2140)) = box9611_10_gram32_run0 := by decide +kernel

private theorem box9611_10_gram32_run : box9611_10_gram22_right.bind (run row9611Orientation.signs 1 0x2140) = box9611_10_gram32_run0 :=
  box9611_10_gram32_run0_eq

private def box9611_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram32_run0 0 0 1 8 (181595706467668) false).map Grid.toRows)
private def box9611_10_gram32_left : Option (Grid 12) := box9611_10_gram32_leftRows.map Grid.ofRows
private theorem box9611_10_gram32_left_eq : splitChild? row9611Orientation.signs box9611_10_gram32_run0 0 0 1 8 (181595706467668) false = box9611_10_gram32_left := by decide +kernel

private def box9611_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram32_run0 0 0 1 8 (181595706467668) true).map Grid.toRows)
private def box9611_10_gram32_right : Option (Grid 12) := box9611_10_gram32_rightRows.map Grid.ofRows
private theorem box9611_10_gram32_right_eq : splitChild? row9611Orientation.signs box9611_10_gram32_run0 0 0 1 8 (181595706467668) true = box9611_10_gram32_right := by decide +kernel

private def box9611_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram32_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381))).map Grid.toRows)
private def box9611_10_gram33_run0 : Option (Grid 12) := box9611_10_gram33_run0Rows.map Grid.ofRows
private theorem box9611_10_gram33_run0_eq : (box9611_10_gram32_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381)) = box9611_10_gram33_run0 := by decide +kernel

private theorem box9611_10_gram33_run : box9611_10_gram32_left.bind (run row9611Orientation.signs 14 0x63212160213032102163603221306320321021636031324061844381) = box9611_10_gram33_run0 :=
  box9611_10_gram33_run0_eq

def box9611_10_gram33 : Tree 12 := .close 14 0x63212160213032102163603221306320321021636031324061844381
private theorem box9611_10_gram33_checked : box9611_10_gram33.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram33_run (by decide +kernel)

private def box9611_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram32_right.bind (run row9611Orientation.signs 2 0x60316184))).map Grid.toRows)
private def box9611_10_gram34_run0 : Option (Grid 12) := box9611_10_gram34_run0Rows.map Grid.ofRows
private theorem box9611_10_gram34_run0_eq : (box9611_10_gram32_right.bind (run row9611Orientation.signs 2 0x60316184)) = box9611_10_gram34_run0 := by decide +kernel

private theorem box9611_10_gram34_run : box9611_10_gram32_right.bind (run row9611Orientation.signs 2 0x60316184) = box9611_10_gram34_run0 :=
  box9611_10_gram34_run0_eq

private def box9611_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram34_run0 0 0 1 9 (187252933878527) false).map Grid.toRows)
private def box9611_10_gram34_left : Option (Grid 12) := box9611_10_gram34_leftRows.map Grid.ofRows
private theorem box9611_10_gram34_left_eq : splitChild? row9611Orientation.signs box9611_10_gram34_run0 0 0 1 9 (187252933878527) false = box9611_10_gram34_left := by decide +kernel

private def box9611_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram34_run0 0 0 1 9 (187252933878527) true).map Grid.toRows)
private def box9611_10_gram34_right : Option (Grid 12) := box9611_10_gram34_rightRows.map Grid.ofRows
private theorem box9611_10_gram34_right_eq : splitChild? row9611Orientation.signs box9611_10_gram34_run0 0 0 1 9 (187252933878527) true = box9611_10_gram34_right := by decide +kernel

private def box9611_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram34_left.bind (run row9611Orientation.signs 1 0x9041))).map Grid.toRows)
private def box9611_10_gram35_run0 : Option (Grid 12) := box9611_10_gram35_run0Rows.map Grid.ofRows
private theorem box9611_10_gram35_run0_eq : (box9611_10_gram34_left.bind (run row9611Orientation.signs 1 0x9041)) = box9611_10_gram35_run0 := by decide +kernel

private theorem box9611_10_gram35_run : box9611_10_gram34_left.bind (run row9611Orientation.signs 1 0x9041) = box9611_10_gram35_run0 :=
  box9611_10_gram35_run0_eq

private def box9611_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram35_run0 0 0 1 8 (195462564105087) false).map Grid.toRows)
private def box9611_10_gram35_left : Option (Grid 12) := box9611_10_gram35_leftRows.map Grid.ofRows
private theorem box9611_10_gram35_left_eq : splitChild? row9611Orientation.signs box9611_10_gram35_run0 0 0 1 8 (195462564105087) false = box9611_10_gram35_left := by decide +kernel

private def box9611_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_10_gram35_run0 0 0 1 8 (195462564105087) true).map Grid.toRows)
private def box9611_10_gram35_right : Option (Grid 12) := box9611_10_gram35_rightRows.map Grid.ofRows
private theorem box9611_10_gram35_right_eq : splitChild? row9611Orientation.signs box9611_10_gram35_run0 0 0 1 8 (195462564105087) true = box9611_10_gram35_right := by decide +kernel

private def box9611_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram35_left.bind (run row9611Orientation.signs 32 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a254976392637163216390635042603276b1ba71936192613261603140316321658021303210a4b996b898b6b896b496b196a19421636381436196413240b18661849681438140818031))).map Grid.toRows)
private def box9611_10_gram36_run0 : Option (Grid 12) := box9611_10_gram36_run0Rows.map Grid.ofRows
private theorem box9611_10_gram36_run0_eq : (box9611_10_gram35_left.bind (run row9611Orientation.signs 32 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a254976392637163216390635042603276b1ba71936192613261603140316321658021303210a4b996b898b6b896b496b196a19421636381436196413240b18661849681438140818031)) = box9611_10_gram36_run0 := by decide +kernel

private def box9611_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram36_run0.bind (run row9611Orientation.signs 32 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a2549763926371632163))).map Grid.toRows)
private def box9611_10_gram36_run32 : Option (Grid 12) := box9611_10_gram36_run32Rows.map Grid.ofRows
private theorem box9611_10_gram36_run32_eq : (box9611_10_gram36_run0.bind (run row9611Orientation.signs 32 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a2549763926371632163)) = box9611_10_gram36_run32 := by decide +kernel

private def box9611_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram36_run32.bind (run row9611Orientation.signs 5 0x90a5a07474637063a092))).map Grid.toRows)
private def box9611_10_gram36_run64 : Option (Grid 12) := box9611_10_gram36_run64Rows.map Grid.ofRows
private theorem box9611_10_gram36_run64_eq : (box9611_10_gram36_run32.bind (run row9611Orientation.signs 5 0x90a5a07474637063a092)) = box9611_10_gram36_run64 := by decide +kernel

private theorem box9611_10_gram36_run : box9611_10_gram35_left.bind (run row9611Orientation.signs 69 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a254976392637163216390635042603276b1ba71936192613261603140316321658021303210a4b996b898b6b896b496b196a19421636381436196413240b18661849681438140818031) = box9611_10_gram36_run64 :=
  run_from_eq row9611Orientation.signs 32 37 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a254976392637163216390635042603276b1ba71936192613261603140316321658021303210a4b996b898b6b896b496b196a19421636381436196413240b18661849681438140818031 box9611_10_gram36_run0_eq (run_from_eq row9611Orientation.signs 32 5 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a2549763926371632163 box9611_10_gram36_run32_eq (box9611_10_gram36_run64_eq))

def box9611_10_gram36 : Tree 12 := .close 69 0x90a5a07474637063a0925062603276b1436192613261906160316521632121609540654021303210a4b974b951a996b851b8b896b1969586a0949864b1649064a254976392637163216390635042603276b1ba71936192613261603140316321658021303210a4b996b898b6b896b496b196a19421636381436196413240b18661849681438140818031
private theorem box9611_10_gram36_checked : box9611_10_gram36.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box9611_10_gram36_run (by decide +kernel)

private def box9611_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram35_right.bind (run row9611Orientation.signs 17 0x51a951b8b896b1969586a1949864916496b1b56196416580b1865194618496818031))).map Grid.toRows)
private def box9611_10_gram37_run0 : Option (Grid 12) := box9611_10_gram37_run0Rows.map Grid.ofRows
private theorem box9611_10_gram37_run0_eq : (box9611_10_gram35_right.bind (run row9611Orientation.signs 17 0x51a951b8b896b1969586a1949864916496b1b56196416580b1865194618496818031)) = box9611_10_gram37_run0 := by decide +kernel

private theorem box9611_10_gram37_run : box9611_10_gram35_right.bind (run row9611Orientation.signs 17 0x51a951b8b896b1969586a1949864916496b1b56196416580b1865194618496818031) = box9611_10_gram37_run0 :=
  box9611_10_gram37_run0_eq

def box9611_10_gram37 : Tree 12 := .close 17 0x51a951b8b896b1969586a1949864916496b1b56196416580b1865194618496818031
private theorem box9611_10_gram37_checked : box9611_10_gram37.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram37_run (by decide +kernel)

def box9611_10_gram35 : Tree 12 := .split 1 0x9041 1 8 (195462564105087) box9611_10_gram36 box9611_10_gram37
private theorem box9611_10_gram35_checked : box9611_10_gram35.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box9611_10_gram35_run box9611_10_gram35_left_eq box9611_10_gram35_right_eq box9611_10_gram36_checked box9611_10_gram37_checked

private def box9611_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_10_gram34_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681))).map Grid.toRows)
private def box9611_10_gram38_run0 : Option (Grid 12) := box9611_10_gram38_run0Rows.map Grid.ofRows
private theorem box9611_10_gram38_run0_eq : (box9611_10_gram34_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681)) = box9611_10_gram38_run0 := by decide +kernel

private theorem box9611_10_gram38_run : box9611_10_gram34_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681) = box9611_10_gram38_run0 :=
  box9611_10_gram38_run0_eq

def box9611_10_gram38 : Tree 12 := .close 12 0xb196b18661949164964196b898b6b8966194916496419681
private theorem box9611_10_gram38_checked : box9611_10_gram38.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box9611_10_gram38_run (by decide +kernel)

def box9611_10_gram34 : Tree 12 := .split 2 0x60316184 1 9 (187252933878527) box9611_10_gram35 box9611_10_gram38
private theorem box9611_10_gram34_checked : box9611_10_gram34.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram34_run box9611_10_gram34_left_eq box9611_10_gram34_right_eq box9611_10_gram35_checked box9611_10_gram38_checked

def box9611_10_gram32 : Tree 12 := .split 1 0x2140 1 8 (181595706467668) box9611_10_gram33 box9611_10_gram34
private theorem box9611_10_gram32_checked : box9611_10_gram32.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram32_run box9611_10_gram32_left_eq box9611_10_gram32_right_eq box9611_10_gram33_checked box9611_10_gram34_checked

def box9611_10_gram22 : Tree 12 := .split 0 0x0 1 9 (165176446014548) box9611_10_gram23 box9611_10_gram32
private theorem box9611_10_gram22_checked : box9611_10_gram22.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram22_run box9611_10_gram22_left_eq box9611_10_gram22_right_eq box9611_10_gram23_checked box9611_10_gram32_checked

def box9611_10_gram20 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (153861991192830) box9611_10_gram21 box9611_10_gram22
private theorem box9611_10_gram20_checked : box9611_10_gram20.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box9611_10_gram20_run box9611_10_gram20_left_eq box9611_10_gram20_right_eq box9611_10_gram21_checked box9611_10_gram22_checked

def box9611_10_gram0 : Tree 12 := .split 3 0x326096b84361 1 9 (121023470286590) box9611_10_gram1 box9611_10_gram20
private theorem box9611_10_gram0_checked : box9611_10_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_10_start = true :=
  Tree.checkToFrom_split_eq box9611_10_gram0_run box9611_10_gram0_left_eq box9611_10_gram0_right_eq box9611_10_gram1_checked box9611_10_gram20_checked

def box9611_10 : CoherenceTree 12 := .box box9611_10_gram0

theorem box9611_10_checked : box9611_10.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9611_10_gram0)
    box9611_10_start_eq box9611_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
