module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27087_1_start : Option (Grid 12) := box27087_1_startRows.map Grid.ofRows
private theorem box27087_1_start_eq : (some (angleStart row27087Pattern row27087Cuts (204157319045446, 204526754952379))) = box27087_1_start := by decide +kernel

private def box27087_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150))).map Grid.toRows)
private def box27087_1_gram0_run0 : Option (Grid 12) := box27087_1_gram0_run0Rows.map Grid.ofRows
private theorem box27087_1_gram0_run0_eq : (box27087_1_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150)) = box27087_1_gram0_run0 := by decide +kernel

private theorem box27087_1_gram0_run : box27087_1_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150) = box27087_1_gram0_run0 :=
  box27087_1_gram0_run0_eq

private def box27087_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_run0 0 0 3 7 (109603744591009) false).map Grid.toRows)
private def box27087_1_gram0_left : Option (Grid 12) := box27087_1_gram0_leftRows.map Grid.ofRows
private theorem box27087_1_gram0_left_eq : splitChild? row27087Orientation.signs box27087_1_gram0_run0 0 0 3 7 (109603744591009) false = box27087_1_gram0_left := by decide +kernel

private def box27087_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_run0 0 0 3 7 (109603744591009) true).map Grid.toRows)
private def box27087_1_gram0_right : Option (Grid 12) := box27087_1_gram0_rightRows.map Grid.ofRows
private theorem box27087_1_gram0_right_eq : splitChild? row27087Orientation.signs box27087_1_gram0_run0 0 0 3 7 (109603744591009) true = box27087_1_gram0_right := by decide +kernel

private theorem box27087_1_gram1_run : box27087_1_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_1_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_1_gram0_left

private def box27087_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_left 0 0 0 7 (109081031571898) false).map Grid.toRows)
private def box27087_1_gram1_left : Option (Grid 12) := box27087_1_gram1_leftRows.map Grid.ofRows
private theorem box27087_1_gram1_left_eq : splitChild? row27087Orientation.signs box27087_1_gram0_left 0 0 0 7 (109081031571898) false = box27087_1_gram1_left := by decide +kernel

private def box27087_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_left 0 0 0 7 (109081031571898) true).map Grid.toRows)
private def box27087_1_gram1_right : Option (Grid 12) := box27087_1_gram1_rightRows.map Grid.ofRows
private theorem box27087_1_gram1_right_eq : splitChild? row27087Orientation.signs box27087_1_gram0_left 0 0 0 7 (109081031571898) true = box27087_1_gram1_right := by decide +kernel

private theorem box27087_1_gram2_run : box27087_1_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_1_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_1_gram1_left

private def box27087_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram1_left 0 0 3 7 (62142239410324) false).map Grid.toRows)
private def box27087_1_gram2_left : Option (Grid 12) := box27087_1_gram2_leftRows.map Grid.ofRows
private theorem box27087_1_gram2_left_eq : splitChild? row27087Orientation.signs box27087_1_gram1_left 0 0 3 7 (62142239410324) false = box27087_1_gram2_left := by decide +kernel

private def box27087_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram1_left 0 0 3 7 (62142239410324) true).map Grid.toRows)
private def box27087_1_gram2_right : Option (Grid 12) := box27087_1_gram2_rightRows.map Grid.ofRows
private theorem box27087_1_gram2_right_eq : splitChild? row27087Orientation.signs box27087_1_gram1_left 0 0 3 7 (62142239410324) true = box27087_1_gram2_right := by decide +kernel

private def box27087_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27087_1_gram3_run0 : Option (Grid 12) := box27087_1_gram3_run0Rows.map Grid.ofRows
private theorem box27087_1_gram3_run0_eq : (box27087_1_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7)) = box27087_1_gram3_run0 := by decide +kernel

private theorem box27087_1_gram3_run : box27087_1_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7) = box27087_1_gram3_run0 :=
  box27087_1_gram3_run0_eq

def box27087_1_gram3 : Tree 12 := .close 2 0x312032a7
private theorem box27087_1_gram3_checked : box27087_1_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_1_gram3_run (by decide +kernel)

private theorem box27087_1_gram4_run : box27087_1_gram2_right.bind (run row27087Orientation.signs 0 0x0) = box27087_1_gram2_right :=
  run_from_zero row27087Orientation.signs 0 box27087_1_gram2_right

private def box27087_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram2_right 0 0 0 7 (61880882900769) false).map Grid.toRows)
private def box27087_1_gram4_left : Option (Grid 12) := box27087_1_gram4_leftRows.map Grid.ofRows
private theorem box27087_1_gram4_left_eq : splitChild? row27087Orientation.signs box27087_1_gram2_right 0 0 0 7 (61880882900769) false = box27087_1_gram4_left := by decide +kernel

private def box27087_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram2_right 0 0 0 7 (61880882900769) true).map Grid.toRows)
private def box27087_1_gram4_right : Option (Grid 12) := box27087_1_gram4_rightRows.map Grid.ofRows
private theorem box27087_1_gram4_right_eq : splitChild? row27087Orientation.signs box27087_1_gram2_right 0 0 0 7 (61880882900769) true = box27087_1_gram4_right := by decide +kernel

private def box27087_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_1_gram5_run0 : Option (Grid 12) := box27087_1_gram5_run0Rows.map Grid.ofRows
private theorem box27087_1_gram5_run0_eq : (box27087_1_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_1_gram5_run0 := by decide +kernel

private theorem box27087_1_gram5_run : box27087_1_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_1_gram5_run0 :=
  box27087_1_gram5_run0_eq

def box27087_1_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_1_gram5_checked : box27087_1_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_1_gram5_run (by decide +kernel)

private def box27087_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram4_right.bind (run row27087Orientation.signs 6 0x70a4a073704374a0a0727430))).map Grid.toRows)
private def box27087_1_gram6_run0 : Option (Grid 12) := box27087_1_gram6_run0Rows.map Grid.ofRows
private theorem box27087_1_gram6_run0_eq : (box27087_1_gram4_right.bind (run row27087Orientation.signs 6 0x70a4a073704374a0a0727430)) = box27087_1_gram6_run0 := by decide +kernel

private theorem box27087_1_gram6_run : box27087_1_gram4_right.bind (run row27087Orientation.signs 6 0x70a4a073704374a0a0727430) = box27087_1_gram6_run0 :=
  box27087_1_gram6_run0_eq

def box27087_1_gram6 : Tree 12 := .close 6 0x70a4a073704374a0a0727430
private theorem box27087_1_gram6_checked : box27087_1_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram6_run (by decide +kernel)

def box27087_1_gram4 : Tree 12 := .split 0 0x0 0 7 (61880882900769) box27087_1_gram5 box27087_1_gram6
private theorem box27087_1_gram4_checked : box27087_1_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_1_gram4_run box27087_1_gram4_left_eq box27087_1_gram4_right_eq box27087_1_gram5_checked box27087_1_gram6_checked

def box27087_1_gram2 : Tree 12 := .split 0 0x0 3 7 (62142239410324) box27087_1_gram3 box27087_1_gram4
private theorem box27087_1_gram2_checked : box27087_1_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_1_gram2_run box27087_1_gram2_left_eq box27087_1_gram2_right_eq box27087_1_gram3_checked box27087_1_gram4_checked

private def box27087_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram1_right.bind (run row27087Orientation.signs 24 0xa083a0738073a07270323270732032a7a253738032707083804384a0738080a3a072708380a38073a072709197407130))).map Grid.toRows)
private def box27087_1_gram7_run0 : Option (Grid 12) := box27087_1_gram7_run0Rows.map Grid.ofRows
private theorem box27087_1_gram7_run0_eq : (box27087_1_gram1_right.bind (run row27087Orientation.signs 24 0xa083a0738073a07270323270732032a7a253738032707083804384a0738080a3a072708380a38073a072709197407130)) = box27087_1_gram7_run0 := by decide +kernel

private theorem box27087_1_gram7_run : box27087_1_gram1_right.bind (run row27087Orientation.signs 24 0xa083a0738073a07270323270732032a7a253738032707083804384a0738080a3a072708380a38073a072709197407130) = box27087_1_gram7_run0 :=
  box27087_1_gram7_run0_eq

def box27087_1_gram7 : Tree 12 := .close 24 0xa083a0738073a07270323270732032a7a253738032707083804384a0738080a3a072708380a38073a072709197407130
private theorem box27087_1_gram7_checked : box27087_1_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram7_run (by decide +kernel)

def box27087_1_gram1 : Tree 12 := .split 0 0x0 0 7 (109081031571898) box27087_1_gram2 box27087_1_gram7
private theorem box27087_1_gram1_checked : box27087_1_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_1_gram1_run box27087_1_gram1_left_eq box27087_1_gram1_right_eq box27087_1_gram2_checked box27087_1_gram7_checked

private theorem box27087_1_gram8_run : box27087_1_gram0_right.bind (run row27087Orientation.signs 0 0x0) = box27087_1_gram0_right :=
  run_from_zero row27087Orientation.signs 0 box27087_1_gram0_right

private def box27087_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_right 0 0 0 7 (112843249626619) false).map Grid.toRows)
private def box27087_1_gram8_left : Option (Grid 12) := box27087_1_gram8_leftRows.map Grid.ofRows
private theorem box27087_1_gram8_left_eq : splitChild? row27087Orientation.signs box27087_1_gram0_right 0 0 0 7 (112843249626619) false = box27087_1_gram8_left := by decide +kernel

private def box27087_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram0_right 0 0 0 7 (112843249626619) true).map Grid.toRows)
private def box27087_1_gram8_right : Option (Grid 12) := box27087_1_gram8_rightRows.map Grid.ofRows
private theorem box27087_1_gram8_right_eq : splitChild? row27087Orientation.signs box27087_1_gram0_right 0 0 0 7 (112843249626619) true = box27087_1_gram8_right := by decide +kernel

private def box27087_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram8_left.bind (run row27087Orientation.signs 14 0x32709740a13021303210a07270329240213042103210213032707430))).map Grid.toRows)
private def box27087_1_gram9_run0 : Option (Grid 12) := box27087_1_gram9_run0Rows.map Grid.ofRows
private theorem box27087_1_gram9_run0_eq : (box27087_1_gram8_left.bind (run row27087Orientation.signs 14 0x32709740a13021303210a07270329240213042103210213032707430)) = box27087_1_gram9_run0 := by decide +kernel

private theorem box27087_1_gram9_run : box27087_1_gram8_left.bind (run row27087Orientation.signs 14 0x32709740a13021303210a07270329240213042103210213032707430) = box27087_1_gram9_run0 :=
  box27087_1_gram9_run0_eq

private def box27087_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram9_run0 0 0 0 7 (79544055024995) false).map Grid.toRows)
private def box27087_1_gram9_left : Option (Grid 12) := box27087_1_gram9_leftRows.map Grid.ofRows
private theorem box27087_1_gram9_left_eq : splitChild? row27087Orientation.signs box27087_1_gram9_run0 0 0 0 7 (79544055024995) false = box27087_1_gram9_left := by decide +kernel

private def box27087_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram9_run0 0 0 0 7 (79544055024995) true).map Grid.toRows)
private def box27087_1_gram9_right : Option (Grid 12) := box27087_1_gram9_rightRows.map Grid.ofRows
private theorem box27087_1_gram9_right_eq : splitChild? row27087Orientation.signs box27087_1_gram9_run0 0 0 0 7 (79544055024995) true = box27087_1_gram9_right := by decide +kernel

private def box27087_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram9_left.bind (run row27087Orientation.signs 7 0x7320321021303210327021303210))).map Grid.toRows)
private def box27087_1_gram10_run0 : Option (Grid 12) := box27087_1_gram10_run0Rows.map Grid.ofRows
private theorem box27087_1_gram10_run0_eq : (box27087_1_gram9_left.bind (run row27087Orientation.signs 7 0x7320321021303210327021303210)) = box27087_1_gram10_run0 := by decide +kernel

private theorem box27087_1_gram10_run : box27087_1_gram9_left.bind (run row27087Orientation.signs 7 0x7320321021303210327021303210) = box27087_1_gram10_run0 :=
  box27087_1_gram10_run0_eq

def box27087_1_gram10 : Tree 12 := .close 7 0x7320321021303210327021303210
private theorem box27087_1_gram10_checked : box27087_1_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_1_gram10_run (by decide +kernel)

private def box27087_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram9_right.bind (run row27087Orientation.signs 32 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130862063205410321042a750a3a253814380436052827142315321502184a074a054a084708270a540a340a140714021305410321080a350a3a072a53250213270))).map Grid.toRows)
private def box27087_1_gram11_run0 : Option (Grid 12) := box27087_1_gram11_run0Rows.map Grid.ofRows
private theorem box27087_1_gram11_run0_eq : (box27087_1_gram9_right.bind (run row27087Orientation.signs 32 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130862063205410321042a750a3a253814380436052827142315321502184a074a054a084708270a540a340a140714021305410321080a350a3a072a53250213270)) = box27087_1_gram11_run0 := by decide +kernel

private def box27087_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram11_run0.bind (run row27087Orientation.signs 28 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130))).map Grid.toRows)
private def box27087_1_gram11_run32 : Option (Grid 12) := box27087_1_gram11_run32Rows.map Grid.ofRows
private theorem box27087_1_gram11_run32_eq : (box27087_1_gram11_run0.bind (run row27087Orientation.signs 28 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130)) = box27087_1_gram11_run32 := by decide +kernel

private theorem box27087_1_gram11_run : box27087_1_gram9_right.bind (run row27087Orientation.signs 60 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130862063205410321042a750a3a253814380436052827142315321502184a074a054a084708270a540a340a140714021305410321080a350a3a072a53250213270) = box27087_1_gram11_run32 :=
  run_from_eq row27087Orientation.signs 32 28 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130862063205410321042a750a3a253814380436052827142315321502184a074a054a084708270a540a340a140714021305410321080a350a3a072a53250213270 box27087_1_gram11_run0_eq (box27087_1_gram11_run32_eq)

def box27087_1_gram11 : Tree 12 := .close 60 0x9261962161a7619761746452764297819281967164714231762154212130321061a865a3814376a26352978153218470a540324071402130862063205410321042a750a3a253814380436052827142315321502184a074a054a084708270a540a340a140714021305410321080a350a3a072a53250213270
private theorem box27087_1_gram11_checked : box27087_1_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram11_run (by decide +kernel)

def box27087_1_gram9 : Tree 12 := .split 14 0x32709740a13021303210a07270329240213042103210213032707430 0 7 (79544055024995) box27087_1_gram10 box27087_1_gram11
private theorem box27087_1_gram9_checked : box27087_1_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27087_1_gram9_run box27087_1_gram9_left_eq box27087_1_gram9_right_eq box27087_1_gram10_checked box27087_1_gram11_checked

private def box27087_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130))).map Grid.toRows)
private def box27087_1_gram12_run0 : Option (Grid 12) := box27087_1_gram12_run0Rows.map Grid.ofRows
private theorem box27087_1_gram12_run0_eq : (box27087_1_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130)) = box27087_1_gram12_run0 := by decide +kernel

private theorem box27087_1_gram12_run : box27087_1_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130) = box27087_1_gram12_run0 :=
  box27087_1_gram12_run0_eq

private def box27087_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram12_run0 0 0 0 7 (155002907290597) false).map Grid.toRows)
private def box27087_1_gram12_left : Option (Grid 12) := box27087_1_gram12_leftRows.map Grid.ofRows
private theorem box27087_1_gram12_left_eq : splitChild? row27087Orientation.signs box27087_1_gram12_run0 0 0 0 7 (155002907290597) false = box27087_1_gram12_left := by decide +kernel

private def box27087_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram12_run0 0 0 0 7 (155002907290597) true).map Grid.toRows)
private def box27087_1_gram12_right : Option (Grid 12) := box27087_1_gram12_rightRows.map Grid.ofRows
private theorem box27087_1_gram12_right_eq : splitChild? row27087Orientation.signs box27087_1_gram12_run0 0 0 0 7 (155002907290597) true = box27087_1_gram12_right := by decide +kernel

private def box27087_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram12_left.bind (run row27087Orientation.signs 13 0x61a88620605221808270a140a130928780a350a3a07274307130))).map Grid.toRows)
private def box27087_1_gram13_run0 : Option (Grid 12) := box27087_1_gram13_run0Rows.map Grid.ofRows
private theorem box27087_1_gram13_run0_eq : (box27087_1_gram12_left.bind (run row27087Orientation.signs 13 0x61a88620605221808270a140a130928780a350a3a07274307130)) = box27087_1_gram13_run0 := by decide +kernel

private theorem box27087_1_gram13_run : box27087_1_gram12_left.bind (run row27087Orientation.signs 13 0x61a88620605221808270a140a130928780a350a3a07274307130) = box27087_1_gram13_run0 :=
  box27087_1_gram13_run0_eq

private def box27087_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram13_run0 0 0 3 7 (147060744163265) false).map Grid.toRows)
private def box27087_1_gram13_left : Option (Grid 12) := box27087_1_gram13_leftRows.map Grid.ofRows
private theorem box27087_1_gram13_left_eq : splitChild? row27087Orientation.signs box27087_1_gram13_run0 0 0 3 7 (147060744163265) false = box27087_1_gram13_left := by decide +kernel

private def box27087_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram13_run0 0 0 3 7 (147060744163265) true).map Grid.toRows)
private def box27087_1_gram13_right : Option (Grid 12) := box27087_1_gram13_rightRows.map Grid.ofRows
private theorem box27087_1_gram13_right_eq : splitChild? row27087Orientation.signs box27087_1_gram13_run0 0 0 3 7 (147060744163265) true = box27087_1_gram13_right := by decide +kernel

private def box27087_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram13_left.bind (run row27087Orientation.signs 22 0xa1748043a0726052a04184a074a050a3a2538043a072a540a3405410a1748073a253a041502184a074a03210))).map Grid.toRows)
private def box27087_1_gram14_run0 : Option (Grid 12) := box27087_1_gram14_run0Rows.map Grid.ofRows
private theorem box27087_1_gram14_run0_eq : (box27087_1_gram13_left.bind (run row27087Orientation.signs 22 0xa1748043a0726052a04184a074a050a3a2538043a072a540a3405410a1748073a253a041502184a074a03210)) = box27087_1_gram14_run0 := by decide +kernel

private theorem box27087_1_gram14_run : box27087_1_gram13_left.bind (run row27087Orientation.signs 22 0xa1748043a0726052a04184a074a050a3a2538043a072a540a3405410a1748073a253a041502184a074a03210) = box27087_1_gram14_run0 :=
  box27087_1_gram14_run0_eq

private def box27087_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram14_run0 0 0 0 7 (133923078458608) false).map Grid.toRows)
private def box27087_1_gram14_left : Option (Grid 12) := box27087_1_gram14_leftRows.map Grid.ofRows
private theorem box27087_1_gram14_left_eq : splitChild? row27087Orientation.signs box27087_1_gram14_run0 0 0 0 7 (133923078458608) false = box27087_1_gram14_left := by decide +kernel

private def box27087_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_1_gram14_run0 0 0 0 7 (133923078458608) true).map Grid.toRows)
private def box27087_1_gram14_right : Option (Grid 12) := box27087_1_gram14_rightRows.map Grid.ofRows
private theorem box27087_1_gram14_right_eq : splitChild? row27087Orientation.signs box27087_1_gram14_run0 0 0 0 7 (133923078458608) true = box27087_1_gram14_right := by decide +kernel

private def box27087_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram14_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a0647042707140762061a842a771a49174a25381436072605276919781a041862184a074a0218084708270a1407140862061a8a17480a350a38143a0728271a04174a0847082703270a14071308620))).map Grid.toRows)
private def box27087_1_gram15_run0 : Option (Grid 12) := box27087_1_gram15_run0Rows.map Grid.ofRows
private theorem box27087_1_gram15_run0_eq : (box27087_1_gram14_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a0647042707140762061a842a771a49174a25381436072605276919781a041862184a074a0218084708270a1407140862061a8a17480a350a38143a0728271a04174a0847082703270a14071308620)) = box27087_1_gram15_run0 := by decide +kernel

private def box27087_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram15_run0.bind (run row27087Orientation.signs 14 0x7642769197819671762174a064a0647042707140762061a842a771a4))).map Grid.toRows)
private def box27087_1_gram15_run32 : Option (Grid 12) := box27087_1_gram15_run32Rows.map Grid.ofRows
private theorem box27087_1_gram15_run32_eq : (box27087_1_gram15_run0.bind (run row27087Orientation.signs 14 0x7642769197819671762174a064a0647042707140762061a842a771a4)) = box27087_1_gram15_run32 := by decide +kernel

private theorem box27087_1_gram15_run : box27087_1_gram14_left.bind (run row27087Orientation.signs 46 0x7642769197819671762174a064a0647042707140762061a842a771a49174a25381436072605276919781a041862184a074a0218084708270a1407140862061a8a17480a350a38143a0728271a04174a0847082703270a14071308620) = box27087_1_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 14 0x7642769197819671762174a064a0647042707140762061a842a771a49174a25381436072605276919781a041862184a074a0218084708270a1407140862061a8a17480a350a38143a0728271a04174a0847082703270a14071308620 box27087_1_gram15_run0_eq (box27087_1_gram15_run32_eq)

def box27087_1_gram15 : Tree 12 := .close 46 0x7642769197819671762174a064a0647042707140762061a842a771a49174a25381436072605276919781a041862184a074a0218084708270a1407140862061a8a17480a350a38143a0728271a04174a0847082703270a14071308620
private theorem box27087_1_gram15_checked : box27087_1_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_1_gram15_run (by decide +kernel)

private def box27087_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430))).map Grid.toRows)
private def box27087_1_gram16_run0 : Option (Grid 12) := box27087_1_gram16_run0Rows.map Grid.ofRows
private theorem box27087_1_gram16_run0_eq : (box27087_1_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430)) = box27087_1_gram16_run0 := by decide +kernel

private theorem box27087_1_gram16_run : box27087_1_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430) = box27087_1_gram16_run0 :=
  box27087_1_gram16_run0_eq

def box27087_1_gram16 : Tree 12 := .close 4 0x108771a4a1407430
private theorem box27087_1_gram16_checked : box27087_1_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram16_run (by decide +kernel)

def box27087_1_gram14 : Tree 12 := .split 22 0xa1748043a0726052a04184a074a050a3a2538043a072a540a3405410a1748073a253a041502184a074a03210 0 7 (133923078458608) box27087_1_gram15 box27087_1_gram16
private theorem box27087_1_gram14_checked : box27087_1_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_1_gram14_run box27087_1_gram14_left_eq box27087_1_gram14_right_eq box27087_1_gram15_checked box27087_1_gram16_checked

private def box27087_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram13_right.bind (run row27087Orientation.signs 32 0x9271926196219650213061a792b632756175b26595749174907465a37483a5735473527376536372537260726352769197819281827132715071734184a0a34071303210))).map Grid.toRows)
private def box27087_1_gram17_run0 : Option (Grid 12) := box27087_1_gram17_run0Rows.map Grid.ofRows
private theorem box27087_1_gram17_run0_eq : (box27087_1_gram13_right.bind (run row27087Orientation.signs 32 0x9271926196219650213061a792b632756175b26595749174907465a37483a5735473527376536372537260726352769197819281827132715071734184a0a34071303210)) = box27087_1_gram17_run0 := by decide +kernel

private def box27087_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram17_run0.bind (run row27087Orientation.signs 2 0x92719261))).map Grid.toRows)
private def box27087_1_gram17_run32 : Option (Grid 12) := box27087_1_gram17_run32Rows.map Grid.ofRows
private theorem box27087_1_gram17_run32_eq : (box27087_1_gram17_run0.bind (run row27087Orientation.signs 2 0x92719261)) = box27087_1_gram17_run32 := by decide +kernel

private theorem box27087_1_gram17_run : box27087_1_gram13_right.bind (run row27087Orientation.signs 34 0x9271926196219650213061a792b632756175b26595749174907465a37483a5735473527376536372537260726352769197819281827132715071734184a0a34071303210) = box27087_1_gram17_run32 :=
  run_from_eq row27087Orientation.signs 32 2 0x9271926196219650213061a792b632756175b26595749174907465a37483a5735473527376536372537260726352769197819281827132715071734184a0a34071303210 box27087_1_gram17_run0_eq (box27087_1_gram17_run32_eq)

def box27087_1_gram17 : Tree 12 := .close 34 0x9271926196219650213061a792b632756175b26595749174907465a37483a5735473527376536372537260726352769197819281827132715071734184a0a34071303210
private theorem box27087_1_gram17_checked : box27087_1_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram17_run (by decide +kernel)

def box27087_1_gram13 : Tree 12 := .split 13 0x61a88620605221808270a140a130928780a350a3a07274307130 3 7 (147060744163265) box27087_1_gram14 box27087_1_gram17
private theorem box27087_1_gram13_checked : box27087_1_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27087_1_gram13_run box27087_1_gram13_left_eq box27087_1_gram13_right_eq box27087_1_gram14_checked box27087_1_gram17_checked

private def box27087_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_1_gram12_right.bind (run row27087Orientation.signs 28 0x705270425042423154214280218082703250824084305420541042a7508780a34283a0727091978184718071743182703270713074107310))).map Grid.toRows)
private def box27087_1_gram18_run0 : Option (Grid 12) := box27087_1_gram18_run0Rows.map Grid.ofRows
private theorem box27087_1_gram18_run0_eq : (box27087_1_gram12_right.bind (run row27087Orientation.signs 28 0x705270425042423154214280218082703250824084305420541042a7508780a34283a0727091978184718071743182703270713074107310)) = box27087_1_gram18_run0 := by decide +kernel

private theorem box27087_1_gram18_run : box27087_1_gram12_right.bind (run row27087Orientation.signs 28 0x705270425042423154214280218082703250824084305420541042a7508780a34283a0727091978184718071743182703270713074107310) = box27087_1_gram18_run0 :=
  box27087_1_gram18_run0_eq

def box27087_1_gram18 : Tree 12 := .close 28 0x705270425042423154214280218082703250824084305420541042a7508780a34283a0727091978184718071743182703270713074107310
private theorem box27087_1_gram18_checked : box27087_1_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27087_1_gram18_run (by decide +kernel)

def box27087_1_gram12 : Tree 12 := .split 8 0x84a080a3a07260727091978197407130 0 7 (155002907290597) box27087_1_gram13 box27087_1_gram18
private theorem box27087_1_gram12_checked : box27087_1_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27087_1_gram12_run box27087_1_gram12_left_eq box27087_1_gram12_right_eq box27087_1_gram13_checked box27087_1_gram18_checked

def box27087_1_gram8 : Tree 12 := .split 0 0x0 0 7 (112843249626619) box27087_1_gram9 box27087_1_gram12
private theorem box27087_1_gram8_checked : box27087_1_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_1_gram8_run box27087_1_gram8_left_eq box27087_1_gram8_right_eq box27087_1_gram9_checked box27087_1_gram12_checked

def box27087_1_gram0 : Tree 12 := .split 6 0xa2533210a043615290412150 3 7 (109603744591009) box27087_1_gram1 box27087_1_gram8
private theorem box27087_1_gram0_checked : box27087_1_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_1_start = true :=
  Tree.checkToFrom_split_eq box27087_1_gram0_run box27087_1_gram0_left_eq box27087_1_gram0_right_eq box27087_1_gram1_checked box27087_1_gram8_checked

def box27087_1 : CoherenceTree 12 := .box box27087_1_gram0

theorem box27087_1_checked : box27087_1.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27087_1_gram0)
    box27087_1_start_eq box27087_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
