module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box34500_5_start : Option (Grid 11) := box34500_5_startRows.map Grid.ofRows
private theorem box34500_5_start_eq : (some (angleStart row34500Pattern row34500Cuts (196367059260328, 196796924326324))) = box34500_5_start := by decide +kernel

private def box34500_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_start.bind (run row34500Orientation.signs 8 0x3210213032102130a1655493915390436041))).map Grid.toRows)
private def box34500_5_gram0_run0 : Option (Grid 11) := box34500_5_gram0_run0Rows.map Grid.ofRows
private theorem box34500_5_gram0_run0_eq : (box34500_5_start.bind (run row34500Orientation.signs 8 0x3210213032102130a1655493915390436041)) = box34500_5_gram0_run0 := by decide +kernel

private def box34500_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram0_run0.bind (run row34500Orientation.signs 1 0x3210))).map Grid.toRows)
private def box34500_5_gram0_run8 : Option (Grid 11) := box34500_5_gram0_run8Rows.map Grid.ofRows
private theorem box34500_5_gram0_run8_eq : (box34500_5_gram0_run0.bind (run row34500Orientation.signs 1 0x3210)) = box34500_5_gram0_run8 := by decide +kernel

private theorem box34500_5_gram0_run : box34500_5_start.bind (run row34500Orientation.signs 9 0x3210213032102130a1655493915390436041) = box34500_5_gram0_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x3210213032102130a1655493915390436041 box34500_5_gram0_run0_eq (box34500_5_gram0_run8_eq)

private def box34500_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram0_run8 0 0 0 7 (94653691289030) false).map Grid.toRows)
private def box34500_5_gram0_left : Option (Grid 11) := box34500_5_gram0_leftRows.map Grid.ofRows
private theorem box34500_5_gram0_left_eq : splitChild? row34500Orientation.signs box34500_5_gram0_run8 0 0 0 7 (94653691289030) false = box34500_5_gram0_left := by decide +kernel

private def box34500_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram0_run8 0 0 0 7 (94653691289030) true).map Grid.toRows)
private def box34500_5_gram0_right : Option (Grid 11) := box34500_5_gram0_rightRows.map Grid.ofRows
private theorem box34500_5_gram0_right_eq : splitChild? row34500Orientation.signs box34500_5_gram0_run8 0 0 0 7 (94653691289030) true = box34500_5_gram0_right := by decide +kernel

private def box34500_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_5_gram1_run0 : Option (Grid 11) := box34500_5_gram1_run0Rows.map Grid.ofRows
private theorem box34500_5_gram1_run0_eq : (box34500_5_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_5_gram1_run0 := by decide +kernel

private theorem box34500_5_gram1_run : box34500_5_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_5_gram1_run0 :=
  box34500_5_gram1_run0_eq

private def box34500_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram1_run0 0 0 4 7 (-94653691289030) false).map Grid.toRows)
private def box34500_5_gram1_left : Option (Grid 11) := box34500_5_gram1_leftRows.map Grid.ofRows
private theorem box34500_5_gram1_left_eq : splitChild? row34500Orientation.signs box34500_5_gram1_run0 0 0 4 7 (-94653691289030) false = box34500_5_gram1_left := by decide +kernel

private def box34500_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram1_run0 0 0 4 7 (-94653691289030) true).map Grid.toRows)
private def box34500_5_gram1_right : Option (Grid 11) := box34500_5_gram1_rightRows.map Grid.ofRows
private theorem box34500_5_gram1_right_eq : splitChild? row34500Orientation.signs box34500_5_gram1_run0 0 0 4 7 (-94653691289030) true = box34500_5_gram1_right := by decide +kernel

private def box34500_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094))).map Grid.toRows)
private def box34500_5_gram2_run0 : Option (Grid 11) := box34500_5_gram2_run0Rows.map Grid.ofRows
private theorem box34500_5_gram2_run0_eq : (box34500_5_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094)) = box34500_5_gram2_run0 := by decide +kernel

private theorem box34500_5_gram2_run : box34500_5_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094) = box34500_5_gram2_run0 :=
  box34500_5_gram2_run0_eq

def box34500_5_gram2 : Tree 11 := .close 3 0x409790877094
private theorem box34500_5_gram2_checked : box34500_5_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram2_run (by decide +kernel)

private def box34500_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram1_right.bind (run row34500Orientation.signs 1 0x7194))).map Grid.toRows)
private def box34500_5_gram3_run0 : Option (Grid 11) := box34500_5_gram3_run0Rows.map Grid.ofRows
private theorem box34500_5_gram3_run0_eq : (box34500_5_gram1_right.bind (run row34500Orientation.signs 1 0x7194)) = box34500_5_gram3_run0 := by decide +kernel

private theorem box34500_5_gram3_run : box34500_5_gram1_right.bind (run row34500Orientation.signs 1 0x7194) = box34500_5_gram3_run0 :=
  box34500_5_gram3_run0_eq

private def box34500_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram3_run0 0 0 0 7 (43582074770383) false).map Grid.toRows)
private def box34500_5_gram3_left : Option (Grid 11) := box34500_5_gram3_leftRows.map Grid.ofRows
private theorem box34500_5_gram3_left_eq : splitChild? row34500Orientation.signs box34500_5_gram3_run0 0 0 0 7 (43582074770383) false = box34500_5_gram3_left := by decide +kernel

private def box34500_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram3_run0 0 0 0 7 (43582074770383) true).map Grid.toRows)
private def box34500_5_gram3_right : Option (Grid 11) := box34500_5_gram3_rightRows.map Grid.ofRows
private theorem box34500_5_gram3_right_eq : splitChild? row34500Orientation.signs box34500_5_gram3_run0 0 0 0 7 (43582074770383) true = box34500_5_gram3_right := by decide +kernel

private def box34500_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram3_left.bind (run row34500Orientation.signs 8 0x973292414231427032707340213073203210917274909230913021309087807392703270734071307320))).map Grid.toRows)
private def box34500_5_gram4_run0 : Option (Grid 11) := box34500_5_gram4_run0Rows.map Grid.ofRows
private theorem box34500_5_gram4_run0_eq : (box34500_5_gram3_left.bind (run row34500Orientation.signs 8 0x973292414231427032707340213073203210917274909230913021309087807392703270734071307320)) = box34500_5_gram4_run0 := by decide +kernel

private def box34500_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram4_run0.bind (run row34500Orientation.signs 8 0x9732924142314270327073402130732032109172749092309130))).map Grid.toRows)
private def box34500_5_gram4_run8 : Option (Grid 11) := box34500_5_gram4_run8Rows.map Grid.ofRows
private theorem box34500_5_gram4_run8_eq : (box34500_5_gram4_run0.bind (run row34500Orientation.signs 8 0x9732924142314270327073402130732032109172749092309130)) = box34500_5_gram4_run8 := by decide +kernel

private def box34500_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram4_run8.bind (run row34500Orientation.signs 5 0x97329241423142703270))).map Grid.toRows)
private def box34500_5_gram4_run16 : Option (Grid 11) := box34500_5_gram4_run16Rows.map Grid.ofRows
private theorem box34500_5_gram4_run16_eq : (box34500_5_gram4_run8.bind (run row34500Orientation.signs 5 0x97329241423142703270)) = box34500_5_gram4_run16 := by decide +kernel

private theorem box34500_5_gram4_run : box34500_5_gram3_left.bind (run row34500Orientation.signs 21 0x973292414231427032707340213073203210917274909230913021309087807392703270734071307320) = box34500_5_gram4_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x973292414231427032707340213073203210917274909230913021309087807392703270734071307320 box34500_5_gram4_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x9732924142314270327073402130732032109172749092309130 box34500_5_gram4_run8_eq (box34500_5_gram4_run16_eq))

def box34500_5_gram4 : Tree 11 := .close 21 0x973292414231427032707340213073203210917274909230913021309087807392703270734071307320
private theorem box34500_5_gram4_checked : box34500_5_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram4_run (by decide +kernel)

private def box34500_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram3_right.bind (run row34500Orientation.signs 8 0x31203298829398708270934032108093907292819870804384708270213032108043847021308073327073407490))).map Grid.toRows)
private def box34500_5_gram5_run0 : Option (Grid 11) := box34500_5_gram5_run0Rows.map Grid.ofRows
private theorem box34500_5_gram5_run0_eq : (box34500_5_gram3_right.bind (run row34500Orientation.signs 8 0x31203298829398708270934032108093907292819870804384708270213032108043847021308073327073407490)) = box34500_5_gram5_run0 := by decide +kernel

private def box34500_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram5_run0.bind (run row34500Orientation.signs 8 0x312032988293987082709340321080939072928198708043847082702130))).map Grid.toRows)
private def box34500_5_gram5_run8 : Option (Grid 11) := box34500_5_gram5_run8Rows.map Grid.ofRows
private theorem box34500_5_gram5_run8_eq : (box34500_5_gram5_run0.bind (run row34500Orientation.signs 8 0x312032988293987082709340321080939072928198708043847082702130)) = box34500_5_gram5_run8 := by decide +kernel

private def box34500_5_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram5_run8.bind (run row34500Orientation.signs 7 0x3120329882939870827093403210))).map Grid.toRows)
private def box34500_5_gram5_run16 : Option (Grid 11) := box34500_5_gram5_run16Rows.map Grid.ofRows
private theorem box34500_5_gram5_run16_eq : (box34500_5_gram5_run8.bind (run row34500Orientation.signs 7 0x3120329882939870827093403210)) = box34500_5_gram5_run16 := by decide +kernel

private theorem box34500_5_gram5_run : box34500_5_gram3_right.bind (run row34500Orientation.signs 23 0x31203298829398708270934032108093907292819870804384708270213032108043847021308073327073407490) = box34500_5_gram5_run16 :=
  run_from_eq row34500Orientation.signs 8 15 0x31203298829398708270934032108093907292819870804384708270213032108043847021308073327073407490 box34500_5_gram5_run0_eq (run_from_eq row34500Orientation.signs 8 7 0x312032988293987082709340321080939072928198708043847082702130 box34500_5_gram5_run8_eq (box34500_5_gram5_run16_eq))

def box34500_5_gram5 : Tree 11 := .close 23 0x31203298829398708270934032108093907292819870804384708270213032108043847021308073327073407490
private theorem box34500_5_gram5_checked : box34500_5_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram5_run (by decide +kernel)

def box34500_5_gram3 : Tree 11 := .split 1 0x7194 0 7 (43582074770383) box34500_5_gram4 box34500_5_gram5
private theorem box34500_5_gram3_checked : box34500_5_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram3_run box34500_5_gram3_left_eq box34500_5_gram3_right_eq box34500_5_gram4_checked box34500_5_gram5_checked

def box34500_5_gram1 : Tree 11 := .split 1 0x9072 4 7 (-94653691289030) box34500_5_gram2 box34500_5_gram3
private theorem box34500_5_gram1_checked : box34500_5_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_5_gram1_run box34500_5_gram1_left_eq box34500_5_gram1_right_eq box34500_5_gram2_checked box34500_5_gram3_checked

private theorem box34500_5_gram6_run : box34500_5_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_5_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_5_gram0_right

private def box34500_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram0_right 0 0 4 7 (-94653691289030) false).map Grid.toRows)
private def box34500_5_gram6_left : Option (Grid 11) := box34500_5_gram6_leftRows.map Grid.ofRows
private theorem box34500_5_gram6_left_eq : splitChild? row34500Orientation.signs box34500_5_gram0_right 0 0 4 7 (-94653691289030) false = box34500_5_gram6_left := by decide +kernel

private def box34500_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram0_right 0 0 4 7 (-94653691289030) true).map Grid.toRows)
private def box34500_5_gram6_right : Option (Grid 11) := box34500_5_gram6_rightRows.map Grid.ofRows
private theorem box34500_5_gram6_right_eq : splitChild? row34500Orientation.signs box34500_5_gram0_right 0 0 4 7 (-94653691289030) true = box34500_5_gram6_right := by decide +kernel

private theorem box34500_5_gram7_run : box34500_5_gram6_left.bind (run row34500Orientation.signs 0 0x0) = box34500_5_gram6_left :=
  run_from_zero row34500Orientation.signs 0 box34500_5_gram6_left

private def box34500_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram6_left 0 0 0 7 (145725307807677) false).map Grid.toRows)
private def box34500_5_gram7_left : Option (Grid 11) := box34500_5_gram7_leftRows.map Grid.ofRows
private theorem box34500_5_gram7_left_eq : splitChild? row34500Orientation.signs box34500_5_gram6_left 0 0 0 7 (145725307807677) false = box34500_5_gram7_left := by decide +kernel

private def box34500_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram6_left 0 0 0 7 (145725307807677) true).map Grid.toRows)
private def box34500_5_gram7_right : Option (Grid 11) := box34500_5_gram7_rightRows.map Grid.ofRows
private theorem box34500_5_gram7_right_eq : splitChild? row34500Orientation.signs box34500_5_gram6_left 0 0 0 7 (145725307807677) true = box34500_5_gram7_right := by decide +kernel

private def box34500_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram7_left.bind (run row34500Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box34500_5_gram8_run0 : Option (Grid 11) := box34500_5_gram8_run0Rows.map Grid.ofRows
private theorem box34500_5_gram8_run0_eq : (box34500_5_gram7_left.bind (run row34500Orientation.signs 2 0x71309072)) = box34500_5_gram8_run0 := by decide +kernel

private theorem box34500_5_gram8_run : box34500_5_gram7_left.bind (run row34500Orientation.signs 2 0x71309072) = box34500_5_gram8_run0 :=
  box34500_5_gram8_run0_eq

private def box34500_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram8_run0 0 0 4 7 (-145725307807677) false).map Grid.toRows)
private def box34500_5_gram8_left : Option (Grid 11) := box34500_5_gram8_leftRows.map Grid.ofRows
private theorem box34500_5_gram8_left_eq : splitChild? row34500Orientation.signs box34500_5_gram8_run0 0 0 4 7 (-145725307807677) false = box34500_5_gram8_left := by decide +kernel

private def box34500_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram8_run0 0 0 4 7 (-145725307807677) true).map Grid.toRows)
private def box34500_5_gram8_right : Option (Grid 11) := box34500_5_gram8_rightRows.map Grid.ofRows
private theorem box34500_5_gram8_right_eq : splitChild? row34500Orientation.signs box34500_5_gram8_run0 0 0 4 7 (-145725307807677) true = box34500_5_gram8_right := by decide +kernel

private def box34500_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram8_left.bind (run row34500Orientation.signs 8 0x4097908770949072983282717130213071a57593927332707340))).map Grid.toRows)
private def box34500_5_gram9_run0 : Option (Grid 11) := box34500_5_gram9_run0Rows.map Grid.ofRows
private theorem box34500_5_gram9_run0_eq : (box34500_5_gram8_left.bind (run row34500Orientation.signs 8 0x4097908770949072983282717130213071a57593927332707340)) = box34500_5_gram9_run0 := by decide +kernel

private def box34500_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram9_run0.bind (run row34500Orientation.signs 5 0x40979087709490729832))).map Grid.toRows)
private def box34500_5_gram9_run8 : Option (Grid 11) := box34500_5_gram9_run8Rows.map Grid.ofRows
private theorem box34500_5_gram9_run8_eq : (box34500_5_gram9_run0.bind (run row34500Orientation.signs 5 0x40979087709490729832)) = box34500_5_gram9_run8 := by decide +kernel

private theorem box34500_5_gram9_run : box34500_5_gram8_left.bind (run row34500Orientation.signs 13 0x4097908770949072983282717130213071a57593927332707340) = box34500_5_gram9_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x4097908770949072983282717130213071a57593927332707340 box34500_5_gram9_run0_eq (box34500_5_gram9_run8_eq)

def box34500_5_gram9 : Tree 11 := .close 13 0x4097908770949072983282717130213071a57593927332707340
private theorem box34500_5_gram9_checked : box34500_5_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram9_run (by decide +kernel)

private def box34500_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram8_right.bind (run row34500Orientation.signs 8 0x9781987198219270827091407140719470949074))).map Grid.toRows)
private def box34500_5_gram10_run0 : Option (Grid 11) := box34500_5_gram10_run0Rows.map Grid.ofRows
private theorem box34500_5_gram10_run0_eq : (box34500_5_gram8_right.bind (run row34500Orientation.signs 8 0x9781987198219270827091407140719470949074)) = box34500_5_gram10_run0 := by decide +kernel

private def box34500_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram10_run0.bind (run row34500Orientation.signs 2 0x97819871))).map Grid.toRows)
private def box34500_5_gram10_run8 : Option (Grid 11) := box34500_5_gram10_run8Rows.map Grid.ofRows
private theorem box34500_5_gram10_run8_eq : (box34500_5_gram10_run0.bind (run row34500Orientation.signs 2 0x97819871)) = box34500_5_gram10_run8 := by decide +kernel

private theorem box34500_5_gram10_run : box34500_5_gram8_right.bind (run row34500Orientation.signs 10 0x9781987198219270827091407140719470949074) = box34500_5_gram10_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9781987198219270827091407140719470949074 box34500_5_gram10_run0_eq (box34500_5_gram10_run8_eq)

def box34500_5_gram10 : Tree 11 := .close 10 0x9781987198219270827091407140719470949074
private theorem box34500_5_gram10_checked : box34500_5_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram10_run (by decide +kernel)

def box34500_5_gram8 : Tree 11 := .split 2 0x71309072 4 7 (-145725307807677) box34500_5_gram9 box34500_5_gram10
private theorem box34500_5_gram8_checked : box34500_5_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box34500_5_gram8_run box34500_5_gram8_left_eq box34500_5_gram8_right_eq box34500_5_gram9_checked box34500_5_gram10_checked

private def box34500_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram7_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_5_gram11_run0 : Option (Grid 11) := box34500_5_gram11_run0Rows.map Grid.ofRows
private theorem box34500_5_gram11_run0_eq : (box34500_5_gram7_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_5_gram11_run0 := by decide +kernel

private theorem box34500_5_gram11_run : box34500_5_gram7_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_5_gram11_run0 :=
  box34500_5_gram11_run0_eq

private def box34500_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram11_run0 0 0 4 7 (-145725307807677) false).map Grid.toRows)
private def box34500_5_gram11_left : Option (Grid 11) := box34500_5_gram11_leftRows.map Grid.ofRows
private theorem box34500_5_gram11_left_eq : splitChild? row34500Orientation.signs box34500_5_gram11_run0 0 0 4 7 (-145725307807677) false = box34500_5_gram11_left := by decide +kernel

private def box34500_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram11_run0 0 0 4 7 (-145725307807677) true).map Grid.toRows)
private def box34500_5_gram11_right : Option (Grid 11) := box34500_5_gram11_rightRows.map Grid.ofRows
private theorem box34500_5_gram11_right_eq : splitChild? row34500Orientation.signs box34500_5_gram11_run0 0 0 4 7 (-145725307807677) true = box34500_5_gram11_right := by decide +kernel

private def box34500_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram11_left.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a97560728471827071a57694718475938073847173407140))).map Grid.toRows)
private def box34500_5_gram12_run0 : Option (Grid 11) := box34500_5_gram12_run0Rows.map Grid.ofRows
private theorem box34500_5_gram12_run0_eq : (box34500_5_gram11_left.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a97560728471827071a57694718475938073847173407140)) = box34500_5_gram12_run0 := by decide +kernel

private def box34500_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run0.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a975607284718270))).map Grid.toRows)
private def box34500_5_gram12_run8 : Option (Grid 11) := box34500_5_gram12_run8Rows.map Grid.ofRows
private theorem box34500_5_gram12_run8_eq : (box34500_5_gram12_run0.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a975607284718270)) = box34500_5_gram12_run8 := by decide +kernel

private def box34500_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run8.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620))).map Grid.toRows)
private def box34500_5_gram12_run16 : Option (Grid 11) := box34500_5_gram12_run16Rows.map Grid.ofRows
private theorem box34500_5_gram12_run16_eq : (box34500_5_gram12_run8.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620)) = box34500_5_gram12_run16 := by decide +kernel

private def box34500_5_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run16.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a165))).map Grid.toRows)
private def box34500_5_gram12_run24 : Option (Grid 11) := box34500_5_gram12_run24Rows.map Grid.ofRows
private theorem box34500_5_gram12_run24_eq : (box34500_5_gram12_run16.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a165)) = box34500_5_gram12_run24 := by decide +kernel

private def box34500_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run24.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a0618061326091607160))).map Grid.toRows)
private def box34500_5_gram12_run32 : Option (Grid 11) := box34500_5_gram12_run32Rows.map Grid.ofRows
private theorem box34500_5_gram12_run32_eq : (box34500_5_gram12_run24.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a0618061326091607160)) = box34500_5_gram12_run32 := by decide +kernel

private def box34500_5_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run32.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253))).map Grid.toRows)
private def box34500_5_gram12_run40 : Option (Grid 11) := box34500_5_gram12_run40Rows.map Grid.ofRows
private theorem box34500_5_gram12_run40_eq : (box34500_5_gram12_run32.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253)) = box34500_5_gram12_run40 := by decide +kernel

private def box34500_5_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run40.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460))).map Grid.toRows)
private def box34500_5_gram12_run48 : Option (Grid 11) := box34500_5_gram12_run48Rows.map Grid.ofRows
private theorem box34500_5_gram12_run48_eq : (box34500_5_gram12_run40.bind (run row34500Orientation.signs 8 0x21a5a18452939273846386a1a28186718271a261a460)) = box34500_5_gram12_run48 := by decide +kernel

private def box34500_5_gram12_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram12_run48.bind (run row34500Orientation.signs 3 0x21a5a1845293))).map Grid.toRows)
private def box34500_5_gram12_run56 : Option (Grid 11) := box34500_5_gram12_run56Rows.map Grid.ofRows
private theorem box34500_5_gram12_run56_eq : (box34500_5_gram12_run48.bind (run row34500Orientation.signs 3 0x21a5a1845293)) = box34500_5_gram12_run56 := by decide +kernel

private theorem box34500_5_gram12_run : box34500_5_gram11_left.bind (run row34500Orientation.signs 59 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a97560728471827071a57694718475938073847173407140) = box34500_5_gram12_run56 :=
  run_from_eq row34500Orientation.signs 8 51 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a97560728471827071a57694718475938073847173407140 box34500_5_gram12_run0_eq (run_from_eq row34500Orientation.signs 8 43 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a975607284718270 box34500_5_gram12_run8_eq (run_from_eq row34500Orientation.signs 8 35 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620 box34500_5_gram12_run16_eq (run_from_eq row34500Orientation.signs 8 27 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a165 box34500_5_gram12_run24_eq (run_from_eq row34500Orientation.signs 8 19 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a0618061326091607160 box34500_5_gram12_run32_eq (run_from_eq row34500Orientation.signs 8 11 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253 box34500_5_gram12_run40_eq (run_from_eq row34500Orientation.signs 8 3 0x21a5a18452939273846386a1a28186718271a261a460 box34500_5_gram12_run48_eq (box34500_5_gram12_run56_eq)))))))

def box34500_5_gram12 : Tree 11 := .close 59 0x21a5a18452939273846386a1a28186718271a261a460213032102196a1657194a08392739253607265a16571a06180613260916071602160964063406140762090879875a16552736043607265718541716061407620631054975287a395a97560728471827071a57694718475938073847173407140
private theorem box34500_5_gram12_checked : box34500_5_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram12_run (by decide +kernel)

private def box34500_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram11_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_5_gram13_run0 : Option (Grid 11) := box34500_5_gram13_run0Rows.map Grid.ofRows
private theorem box34500_5_gram13_run0_eq : (box34500_5_gram11_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_5_gram13_run0 := by decide +kernel

private theorem box34500_5_gram13_run : box34500_5_gram11_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_5_gram13_run0 :=
  box34500_5_gram13_run0_eq

private def box34500_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram13_run0 0 0 0 7 (171261116067000) false).map Grid.toRows)
private def box34500_5_gram13_left : Option (Grid 11) := box34500_5_gram13_leftRows.map Grid.ofRows
private theorem box34500_5_gram13_left_eq : splitChild? row34500Orientation.signs box34500_5_gram13_run0 0 0 0 7 (171261116067000) false = box34500_5_gram13_left := by decide +kernel

private def box34500_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram13_run0 0 0 0 7 (171261116067000) true).map Grid.toRows)
private def box34500_5_gram13_right : Option (Grid 11) := box34500_5_gram13_rightRows.map Grid.ofRows
private theorem box34500_5_gram13_right_eq : splitChild? row34500Orientation.signs box34500_5_gram13_run0 0 0 0 7 (171261116067000) true = box34500_5_gram13_right := by decide +kernel

private def box34500_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram13_left.bind (run row34500Orientation.signs 8 0x90747490908798328271213092748273804384714270327073407130))).map Grid.toRows)
private def box34500_5_gram14_run0 : Option (Grid 11) := box34500_5_gram14_run0Rows.map Grid.ofRows
private theorem box34500_5_gram14_run0_eq : (box34500_5_gram13_left.bind (run row34500Orientation.signs 8 0x90747490908798328271213092748273804384714270327073407130)) = box34500_5_gram14_run0 := by decide +kernel

private def box34500_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram14_run0.bind (run row34500Orientation.signs 6 0x907474909087983282712130))).map Grid.toRows)
private def box34500_5_gram14_run8 : Option (Grid 11) := box34500_5_gram14_run8Rows.map Grid.ofRows
private theorem box34500_5_gram14_run8_eq : (box34500_5_gram14_run0.bind (run row34500Orientation.signs 6 0x907474909087983282712130)) = box34500_5_gram14_run8 := by decide +kernel

private theorem box34500_5_gram14_run : box34500_5_gram13_left.bind (run row34500Orientation.signs 14 0x90747490908798328271213092748273804384714270327073407130) = box34500_5_gram14_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x90747490908798328271213092748273804384714270327073407130 box34500_5_gram14_run0_eq (box34500_5_gram14_run8_eq)

def box34500_5_gram14 : Tree 11 := .close 14 0x90747490908798328271213092748273804384714270327073407130
private theorem box34500_5_gram14_checked : box34500_5_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram14_run (by decide +kernel)

private def box34500_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram13_right.bind (run row34500Orientation.signs 8 0x65818561865165a885a686a586718571657176217194918798328271714071302130927475934270327073407320))).map Grid.toRows)
private def box34500_5_gram15_run0 : Option (Grid 11) := box34500_5_gram15_run0Rows.map Grid.ofRows
private theorem box34500_5_gram15_run0_eq : (box34500_5_gram13_right.bind (run row34500Orientation.signs 8 0x65818561865165a885a686a586718571657176217194918798328271714071302130927475934270327073407320)) = box34500_5_gram15_run0 := by decide +kernel

private def box34500_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram15_run0.bind (run row34500Orientation.signs 8 0x65818561865165a885a686a5867185716571762171949187983282717140))).map Grid.toRows)
private def box34500_5_gram15_run8 : Option (Grid 11) := box34500_5_gram15_run8Rows.map Grid.ofRows
private theorem box34500_5_gram15_run8_eq : (box34500_5_gram15_run0.bind (run row34500Orientation.signs 8 0x65818561865165a885a686a5867185716571762171949187983282717140)) = box34500_5_gram15_run8 := by decide +kernel

private def box34500_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram15_run8.bind (run row34500Orientation.signs 7 0x65818561865165a885a686a58671))).map Grid.toRows)
private def box34500_5_gram15_run16 : Option (Grid 11) := box34500_5_gram15_run16Rows.map Grid.ofRows
private theorem box34500_5_gram15_run16_eq : (box34500_5_gram15_run8.bind (run row34500Orientation.signs 7 0x65818561865165a885a686a58671)) = box34500_5_gram15_run16 := by decide +kernel

private theorem box34500_5_gram15_run : box34500_5_gram13_right.bind (run row34500Orientation.signs 23 0x65818561865165a885a686a586718571657176217194918798328271714071302130927475934270327073407320) = box34500_5_gram15_run16 :=
  run_from_eq row34500Orientation.signs 8 15 0x65818561865165a885a686a586718571657176217194918798328271714071302130927475934270327073407320 box34500_5_gram15_run0_eq (run_from_eq row34500Orientation.signs 8 7 0x65818561865165a885a686a5867185716571762171949187983282717140 box34500_5_gram15_run8_eq (box34500_5_gram15_run16_eq))

def box34500_5_gram15 : Tree 11 := .close 23 0x65818561865165a885a686a586718571657176217194918798328271714071302130927475934270327073407320
private theorem box34500_5_gram15_checked : box34500_5_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram15_run (by decide +kernel)

def box34500_5_gram13 : Tree 11 := .split 2 0x75947194 0 7 (171261116067000) box34500_5_gram14 box34500_5_gram15
private theorem box34500_5_gram13_checked : box34500_5_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram13_run box34500_5_gram13_left_eq box34500_5_gram13_right_eq box34500_5_gram14_checked box34500_5_gram15_checked

def box34500_5_gram11 : Tree 11 := .split 1 0x7320 4 7 (-145725307807677) box34500_5_gram12 box34500_5_gram13
private theorem box34500_5_gram11_checked : box34500_5_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram11_run box34500_5_gram11_left_eq box34500_5_gram11_right_eq box34500_5_gram12_checked box34500_5_gram13_checked

def box34500_5_gram7 : Tree 11 := .split 0 0x0 0 7 (145725307807677) box34500_5_gram8 box34500_5_gram11
private theorem box34500_5_gram7_checked : box34500_5_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box34500_5_gram7_run box34500_5_gram7_left_eq box34500_5_gram7_right_eq box34500_5_gram8_checked box34500_5_gram11_checked

private theorem box34500_5_gram16_run : box34500_5_gram6_right.bind (run row34500Orientation.signs 0 0x0) = box34500_5_gram6_right :=
  run_from_zero row34500Orientation.signs 0 box34500_5_gram6_right

private def box34500_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram6_right 0 0 0 7 (145725307807677) false).map Grid.toRows)
private def box34500_5_gram16_left : Option (Grid 11) := box34500_5_gram16_leftRows.map Grid.ofRows
private theorem box34500_5_gram16_left_eq : splitChild? row34500Orientation.signs box34500_5_gram6_right 0 0 0 7 (145725307807677) false = box34500_5_gram16_left := by decide +kernel

private def box34500_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram6_right 0 0 0 7 (145725307807677) true).map Grid.toRows)
private def box34500_5_gram16_right : Option (Grid 11) := box34500_5_gram16_rightRows.map Grid.ofRows
private theorem box34500_5_gram16_right_eq : splitChild? row34500Orientation.signs box34500_5_gram6_right 0 0 0 7 (145725307807677) true = box34500_5_gram16_right := by decide +kernel

private def box34500_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram16_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_5_gram17_run0 : Option (Grid 11) := box34500_5_gram17_run0Rows.map Grid.ofRows
private theorem box34500_5_gram17_run0_eq : (box34500_5_gram16_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_5_gram17_run0 := by decide +kernel

private theorem box34500_5_gram17_run : box34500_5_gram16_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_5_gram17_run0 :=
  box34500_5_gram17_run0_eq

private def box34500_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram17_run0 0 0 4 7 (-43582074770383) false).map Grid.toRows)
private def box34500_5_gram17_left : Option (Grid 11) := box34500_5_gram17_leftRows.map Grid.ofRows
private theorem box34500_5_gram17_left_eq : splitChild? row34500Orientation.signs box34500_5_gram17_run0 0 0 4 7 (-43582074770383) false = box34500_5_gram17_left := by decide +kernel

private def box34500_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram17_run0 0 0 4 7 (-43582074770383) true).map Grid.toRows)
private def box34500_5_gram17_right : Option (Grid 11) := box34500_5_gram17_rightRows.map Grid.ofRows
private theorem box34500_5_gram17_right_eq : splitChild? row34500Orientation.signs box34500_5_gram17_run0 0 0 4 7 (-43582074770383) true = box34500_5_gram17_right := by decide +kernel

private def box34500_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram17_left.bind (run row34500Orientation.signs 5 0x40977094907292744270))).map Grid.toRows)
private def box34500_5_gram18_run0 : Option (Grid 11) := box34500_5_gram18_run0Rows.map Grid.ofRows
private theorem box34500_5_gram18_run0_eq : (box34500_5_gram17_left.bind (run row34500Orientation.signs 5 0x40977094907292744270)) = box34500_5_gram18_run0 := by decide +kernel

private theorem box34500_5_gram18_run : box34500_5_gram17_left.bind (run row34500Orientation.signs 5 0x40977094907292744270) = box34500_5_gram18_run0 :=
  box34500_5_gram18_run0_eq

def box34500_5_gram18 : Tree 11 := .close 5 0x40977094907292744270
private theorem box34500_5_gram18_checked : box34500_5_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram18_run (by decide +kernel)

private def box34500_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram17_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621762174902180987098409340543085105210321050938043907282712180847082709274804384718041847042707140))).map Grid.toRows)
private def box34500_5_gram19_run0 : Option (Grid 11) := box34500_5_gram19_run0Rows.map Grid.ofRows
private theorem box34500_5_gram19_run0_eq : (box34500_5_gram17_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621762174902180987098409340543085105210321050938043907282712180847082709274804384718041847042707140)) = box34500_5_gram19_run0 := by decide +kernel

private def box34500_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram19_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a1656574617454935293809386217621749021809870984093405430851052103210509380439072827121808470))).map Grid.toRows)
private def box34500_5_gram19_run8 : Option (Grid 11) := box34500_5_gram19_run8Rows.map Grid.ofRows
private theorem box34500_5_gram19_run8_eq : (box34500_5_gram19_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a1656574617454935293809386217621749021809870984093405430851052103210509380439072827121808470)) = box34500_5_gram19_run8 := by decide +kernel

private def box34500_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram19_run8.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a16565746174549352938093862176217490218098709840934054308510))).map Grid.toRows)
private def box34500_5_gram19_run16 : Option (Grid 11) := box34500_5_gram19_run16Rows.map Grid.ofRows
private theorem box34500_5_gram19_run16_eq : (box34500_5_gram19_run8.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a16565746174549352938093862176217490218098709840934054308510)) = box34500_5_gram19_run16 := by decide +kernel

private def box34500_5_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram19_run16.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621))).map Grid.toRows)
private def box34500_5_gram19_run24 : Option (Grid 11) := box34500_5_gram19_run24Rows.map Grid.ofRows
private theorem box34500_5_gram19_run24_eq : (box34500_5_gram19_run16.bind (run row34500Orientation.signs 8 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621)) = box34500_5_gram19_run24 := by decide +kernel

private def box34500_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram19_run24.bind (run row34500Orientation.signs 8 0xa162a152a2818271a261526121807140))).map Grid.toRows)
private def box34500_5_gram19_run32 : Option (Grid 11) := box34500_5_gram19_run32Rows.map Grid.ofRows
private theorem box34500_5_gram19_run32_eq : (box34500_5_gram19_run24.bind (run row34500Orientation.signs 8 0xa162a152a2818271a261526121807140)) = box34500_5_gram19_run32 := by decide +kernel

private theorem box34500_5_gram19_run : box34500_5_gram17_right.bind (run row34500Orientation.signs 40 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621762174902180987098409340543085105210321050938043907282712180847082709274804384718041847042707140) = box34500_5_gram19_run32 :=
  run_from_eq row34500Orientation.signs 8 32 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621762174902180987098409340543085105210321050938043907282712180847082709274804384718041847042707140 box34500_5_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 24 0xa162a152a2818271a26152612180714065a8a1656574617454935293809386217621749021809870984093405430851052103210509380439072827121808470 box34500_5_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 16 0xa162a152a2818271a26152612180714065a8a16565746174549352938093862176217490218098709840934054308510 box34500_5_gram19_run16_eq (run_from_eq row34500Orientation.signs 8 8 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621 box34500_5_gram19_run24_eq (box34500_5_gram19_run32_eq))))

def box34500_5_gram19 : Tree 11 := .close 40 0xa162a152a2818271a26152612180714065a8a165657461745493529380938621762174902180987098409340543085105210321050938043907282712180847082709274804384718041847042707140
private theorem box34500_5_gram19_checked : box34500_5_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram19_run (by decide +kernel)

def box34500_5_gram17 : Tree 11 := .split 1 0x7130 4 7 (-43582074770383) box34500_5_gram18 box34500_5_gram19
private theorem box34500_5_gram17_checked : box34500_5_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box34500_5_gram17_run box34500_5_gram17_left_eq box34500_5_gram17_right_eq box34500_5_gram18_checked box34500_5_gram19_checked

private def box34500_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram16_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_5_gram20_run0 : Option (Grid 11) := box34500_5_gram20_run0Rows.map Grid.ofRows
private theorem box34500_5_gram20_run0_eq : (box34500_5_gram16_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_5_gram20_run0 := by decide +kernel

private theorem box34500_5_gram20_run : box34500_5_gram16_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_5_gram20_run0 :=
  box34500_5_gram20_run0_eq

private def box34500_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram20_run0 0 0 4 7 (-43582074770383) false).map Grid.toRows)
private def box34500_5_gram20_left : Option (Grid 11) := box34500_5_gram20_leftRows.map Grid.ofRows
private theorem box34500_5_gram20_left_eq : splitChild? row34500Orientation.signs box34500_5_gram20_run0 0 0 4 7 (-43582074770383) false = box34500_5_gram20_left := by decide +kernel

private def box34500_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram20_run0 0 0 4 7 (-43582074770383) true).map Grid.toRows)
private def box34500_5_gram20_right : Option (Grid 11) := box34500_5_gram20_rightRows.map Grid.ofRows
private theorem box34500_5_gram20_right_eq : splitChild? row34500Orientation.signs box34500_5_gram20_run0 0 0 4 7 (-43582074770383) true = box34500_5_gram20_right := by decide +kernel

private theorem box34500_5_gram21_run : box34500_5_gram20_left.bind (run row34500Orientation.signs 0 0x0) = box34500_5_gram20_left :=
  run_from_zero row34500Orientation.signs 0 box34500_5_gram20_left

private def box34500_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram20_left 0 0 0 7 (171261116067000) false).map Grid.toRows)
private def box34500_5_gram21_left : Option (Grid 11) := box34500_5_gram21_leftRows.map Grid.ofRows
private theorem box34500_5_gram21_left_eq : splitChild? row34500Orientation.signs box34500_5_gram20_left 0 0 0 7 (171261116067000) false = box34500_5_gram21_left := by decide +kernel

private def box34500_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram20_left 0 0 0 7 (171261116067000) true).map Grid.toRows)
private def box34500_5_gram21_right : Option (Grid 11) := box34500_5_gram21_rightRows.map Grid.ofRows
private theorem box34500_5_gram21_right_eq : splitChild? row34500Orientation.signs box34500_5_gram20_left 0 0 0 7 (171261116067000) true = box34500_5_gram21_right := by decide +kernel

private def box34500_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram21_left.bind (run row34500Orientation.signs 8 0x40979074907290419176967492747642427071407130))).map Grid.toRows)
private def box34500_5_gram22_run0 : Option (Grid 11) := box34500_5_gram22_run0Rows.map Grid.ofRows
private theorem box34500_5_gram22_run0_eq : (box34500_5_gram21_left.bind (run row34500Orientation.signs 8 0x40979074907290419176967492747642427071407130)) = box34500_5_gram22_run0 := by decide +kernel

private def box34500_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram22_run0.bind (run row34500Orientation.signs 3 0x409790749072))).map Grid.toRows)
private def box34500_5_gram22_run8 : Option (Grid 11) := box34500_5_gram22_run8Rows.map Grid.ofRows
private theorem box34500_5_gram22_run8_eq : (box34500_5_gram22_run0.bind (run row34500Orientation.signs 3 0x409790749072)) = box34500_5_gram22_run8 := by decide +kernel

private theorem box34500_5_gram22_run : box34500_5_gram21_left.bind (run row34500Orientation.signs 11 0x40979074907290419176967492747642427071407130) = box34500_5_gram22_run8 :=
  run_from_eq row34500Orientation.signs 8 3 0x40979074907290419176967492747642427071407130 box34500_5_gram22_run0_eq (box34500_5_gram22_run8_eq)

def box34500_5_gram22 : Tree 11 := .close 11 0x40979074907290419176967492747642427071407130
private theorem box34500_5_gram22_checked : box34500_5_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram22_run (by decide +kernel)

private def box34500_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram21_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320))).map Grid.toRows)
private def box34500_5_gram23_run0 : Option (Grid 11) := box34500_5_gram23_run0Rows.map Grid.ofRows
private theorem box34500_5_gram23_run0_eq : (box34500_5_gram21_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320)) = box34500_5_gram23_run0 := by decide +kernel

private def box34500_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram23_run0.bind (run row34500Orientation.signs 1 0x9187))).map Grid.toRows)
private def box34500_5_gram23_run8 : Option (Grid 11) := box34500_5_gram23_run8Rows.map Grid.ofRows
private theorem box34500_5_gram23_run8_eq : (box34500_5_gram23_run0.bind (run row34500Orientation.signs 1 0x9187)) = box34500_5_gram23_run8 := by decide +kernel

private theorem box34500_5_gram23_run : box34500_5_gram21_right.bind (run row34500Orientation.signs 9 0x918798328271213032707340714071307320) = box34500_5_gram23_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x918798328271213032707340714071307320 box34500_5_gram23_run0_eq (box34500_5_gram23_run8_eq)

private def box34500_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram23_run8 0 0 4 7 (-69117883029707) false).map Grid.toRows)
private def box34500_5_gram23_left : Option (Grid 11) := box34500_5_gram23_leftRows.map Grid.ofRows
private theorem box34500_5_gram23_left_eq : splitChild? row34500Orientation.signs box34500_5_gram23_run8 0 0 4 7 (-69117883029707) false = box34500_5_gram23_left := by decide +kernel

private def box34500_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_5_gram23_run8 0 0 4 7 (-69117883029707) true).map Grid.toRows)
private def box34500_5_gram23_right : Option (Grid 11) := box34500_5_gram23_rightRows.map Grid.ofRows
private theorem box34500_5_gram23_right_eq : splitChild? row34500Orientation.signs box34500_5_gram23_run8 0 0 4 7 (-69117883029707) true = box34500_5_gram23_right := by decide +kernel

private def box34500_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram23_left.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6a165907485436591549186718471903176217194967491746074764242707140))).map Grid.toRows)
private def box34500_5_gram24_run0 : Option (Grid 11) := box34500_5_gram24_run0Rows.map Grid.ofRows
private theorem box34500_5_gram24_run0_eq : (box34500_5_gram23_left.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6a165907485436591549186718471903176217194967491746074764242707140)) = box34500_5_gram24_run0 := by decide +kernel

private def box34500_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram24_run0.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6a1659074854365915491867184719031))).map Grid.toRows)
private def box34500_5_gram24_run8 : Option (Grid 11) := box34500_5_gram24_run8Rows.map Grid.ofRows
private theorem box34500_5_gram24_run8_eq : (box34500_5_gram24_run0.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6a1659074854365915491867184719031)) = box34500_5_gram24_run8 := by decide +kernel

private def box34500_5_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram24_run8.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6))).map Grid.toRows)
private def box34500_5_gram24_run16 : Option (Grid 11) := box34500_5_gram24_run16Rows.map Grid.ofRows
private theorem box34500_5_gram24_run16_eq : (box34500_5_gram24_run8.bind (run row34500Orientation.signs 8 0x60545093607276a165915491a7819340914065a885a6)) = box34500_5_gram24_run16 := by decide +kernel

private def box34500_5_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram24_run16.bind (run row34500Orientation.signs 3 0x605450936072))).map Grid.toRows)
private def box34500_5_gram24_run24 : Option (Grid 11) := box34500_5_gram24_run24Rows.map Grid.ofRows
private theorem box34500_5_gram24_run24_eq : (box34500_5_gram24_run16.bind (run row34500Orientation.signs 3 0x605450936072)) = box34500_5_gram24_run24 := by decide +kernel

private theorem box34500_5_gram24_run : box34500_5_gram23_left.bind (run row34500Orientation.signs 27 0x60545093607276a165915491a7819340914065a885a6a165907485436591549186718471903176217194967491746074764242707140) = box34500_5_gram24_run24 :=
  run_from_eq row34500Orientation.signs 8 19 0x60545093607276a165915491a7819340914065a885a6a165907485436591549186718471903176217194967491746074764242707140 box34500_5_gram24_run0_eq (run_from_eq row34500Orientation.signs 8 11 0x60545093607276a165915491a7819340914065a885a6a1659074854365915491867184719031 box34500_5_gram24_run8_eq (run_from_eq row34500Orientation.signs 8 3 0x60545093607276a165915491a7819340914065a885a6 box34500_5_gram24_run16_eq (box34500_5_gram24_run24_eq)))

def box34500_5_gram24 : Tree 11 := .close 27 0x60545093607276a165915491a7819340914065a885a6a165907485436591549186718471903176217194967491746074764242707140
private theorem box34500_5_gram24_checked : box34500_5_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box34500_5_gram24_run (by decide +kernel)

private def box34500_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram23_right.bind (run row34500Orientation.signs 8 0x61a56574a182813254918271a2617621218091748043807284717140))).map Grid.toRows)
private def box34500_5_gram25_run0 : Option (Grid 11) := box34500_5_gram25_run0Rows.map Grid.ofRows
private theorem box34500_5_gram25_run0_eq : (box34500_5_gram23_right.bind (run row34500Orientation.signs 8 0x61a56574a182813254918271a2617621218091748043807284717140)) = box34500_5_gram25_run0 := by decide +kernel

private def box34500_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram25_run0.bind (run row34500Orientation.signs 6 0x61a56574a182813254918271))).map Grid.toRows)
private def box34500_5_gram25_run8 : Option (Grid 11) := box34500_5_gram25_run8Rows.map Grid.ofRows
private theorem box34500_5_gram25_run8_eq : (box34500_5_gram25_run0.bind (run row34500Orientation.signs 6 0x61a56574a182813254918271)) = box34500_5_gram25_run8 := by decide +kernel

private theorem box34500_5_gram25_run : box34500_5_gram23_right.bind (run row34500Orientation.signs 14 0x61a56574a182813254918271a2617621218091748043807284717140) = box34500_5_gram25_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x61a56574a182813254918271a2617621218091748043807284717140 box34500_5_gram25_run0_eq (box34500_5_gram25_run8_eq)

def box34500_5_gram25 : Tree 11 := .close 14 0x61a56574a182813254918271a2617621218091748043807284717140
private theorem box34500_5_gram25_checked : box34500_5_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram25_run (by decide +kernel)

def box34500_5_gram23 : Tree 11 := .split 9 0x918798328271213032707340714071307320 4 7 (-69117883029707) box34500_5_gram24 box34500_5_gram25
private theorem box34500_5_gram23_checked : box34500_5_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram23_run box34500_5_gram23_left_eq box34500_5_gram23_right_eq box34500_5_gram24_checked box34500_5_gram25_checked

def box34500_5_gram21 : Tree 11 := .split 0 0x0 0 7 (171261116067000) box34500_5_gram22 box34500_5_gram23
private theorem box34500_5_gram21_checked : box34500_5_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_5_gram21_run box34500_5_gram21_left_eq box34500_5_gram21_right_eq box34500_5_gram22_checked box34500_5_gram23_checked

private def box34500_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram20_right.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a18692746174607490726072867176212180427692748043807282718041216076204276607460727642847142707140))).map Grid.toRows)
private def box34500_5_gram26_run0 : Option (Grid 11) := box34500_5_gram26_run0Rows.map Grid.ofRows
private theorem box34500_5_gram26_run0_eq : (box34500_5_gram20_right.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a18692746174607490726072867176212180427692748043807282718041216076204276607460727642847142707140)) = box34500_5_gram26_run0 := by decide +kernel

private def box34500_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run0.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a186927461746074907260728671762121804276927480438072827180412160))).map Grid.toRows)
private def box34500_5_gram26_run8 : Option (Grid 11) := box34500_5_gram26_run8Rows.map Grid.ofRows
private theorem box34500_5_gram26_run8_eq : (box34500_5_gram26_run0.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a186927461746074907260728671762121804276927480438072827180412160)) = box34500_5_gram26_run8 := by decide +kernel

private def box34500_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run8.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a1869274617460749072607286717621))).map Grid.toRows)
private def box34500_5_gram26_run16 : Option (Grid 11) := box34500_5_gram26_run16Rows.map Grid.ofRows
private theorem box34500_5_gram26_run16_eq : (box34500_5_gram26_run8.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a1869274617460749072607286717621)) = box34500_5_gram26_run16 := by decide +kernel

private def box34500_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run16.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210))).map Grid.toRows)
private def box34500_5_gram26_run24 : Option (Grid 11) := box34500_5_gram26_run24Rows.map Grid.ofRows
private theorem box34500_5_gram26_run24_eq : (box34500_5_gram26_run16.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210)) = box34500_5_gram26_run24 := by decide +kernel

private def box34500_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run24.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072))).map Grid.toRows)
private def box34500_5_gram26_run32 : Option (Grid 11) := box34500_5_gram26_run32Rows.map Grid.ofRows
private theorem box34500_5_gram26_run32_eq : (box34500_5_gram26_run24.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072)) = box34500_5_gram26_run32 := by decide +kernel

private def box34500_5_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run32.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a2612180))).map Grid.toRows)
private def box34500_5_gram26_run40 : Option (Grid 11) := box34500_5_gram26_run40Rows.map Grid.ofRows
private theorem box34500_5_gram26_run40_eq : (box34500_5_gram26_run32.bind (run row34500Orientation.signs 8 0x21a661a5a16565a36593a293a953a382a18265a18271a2612180)) = box34500_5_gram26_run40 := by decide +kernel

private def box34500_5_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_5_gram26_run40.bind (run row34500Orientation.signs 5 0x21a661a5a16565a36593))).map Grid.toRows)
private def box34500_5_gram26_run48 : Option (Grid 11) := box34500_5_gram26_run48Rows.map Grid.ofRows
private theorem box34500_5_gram26_run48_eq : (box34500_5_gram26_run40.bind (run row34500Orientation.signs 5 0x21a661a5a16565a36593)) = box34500_5_gram26_run48 := by decide +kernel

private theorem box34500_5_gram26_run : box34500_5_gram20_right.bind (run row34500Orientation.signs 53 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a18692746174607490726072867176212180427692748043807282718041216076204276607460727642847142707140) = box34500_5_gram26_run48 :=
  run_from_eq row34500Orientation.signs 8 45 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a18692746174607490726072867176212180427692748043807282718041216076204276607460727642847142707140 box34500_5_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 37 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a186927461746074907260728671762121804276927480438072827180412160 box34500_5_gram26_run8_eq (run_from_eq row34500Orientation.signs 8 29 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a1869274617460749072607286717621 box34500_5_gram26_run16_eq (run_from_eq row34500Orientation.signs 8 21 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210 box34500_5_gram26_run24_eq (run_from_eq row34500Orientation.signs 8 13 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072 box34500_5_gram26_run32_eq (run_from_eq row34500Orientation.signs 8 5 0x21a661a5a16565a36593a293a953a382a18265a18271a2612180 box34500_5_gram26_run40_eq (box34500_5_gram26_run48_eq))))))

def box34500_5_gram26 : Tree 11 := .close 53 0x21a661a5a16565a36593a293a953a382a18265a18271a261218096406340a386a1656174607465939072607265a1827176219640634063103210a18692746174607490726072867176212180427692748043807282718041216076204276607460727642847142707140
private theorem box34500_5_gram26_checked : box34500_5_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_5_gram26_run (by decide +kernel)

def box34500_5_gram20 : Tree 11 := .split 2 0x71307320 4 7 (-43582074770383) box34500_5_gram21 box34500_5_gram26
private theorem box34500_5_gram20_checked : box34500_5_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram20_run box34500_5_gram20_left_eq box34500_5_gram20_right_eq box34500_5_gram21_checked box34500_5_gram26_checked

def box34500_5_gram16 : Tree 11 := .split 0 0x0 0 7 (145725307807677) box34500_5_gram17 box34500_5_gram20
private theorem box34500_5_gram16_checked : box34500_5_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram16_run box34500_5_gram16_left_eq box34500_5_gram16_right_eq box34500_5_gram17_checked box34500_5_gram20_checked

def box34500_5_gram6 : Tree 11 := .split 0 0x0 4 7 (-94653691289030) box34500_5_gram7 box34500_5_gram16
private theorem box34500_5_gram6_checked : box34500_5_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_5_gram6_run box34500_5_gram6_left_eq box34500_5_gram6_right_eq box34500_5_gram7_checked box34500_5_gram16_checked

def box34500_5_gram0 : Tree 11 := .split 9 0x3210213032102130a1655493915390436041 0 7 (94653691289030) box34500_5_gram1 box34500_5_gram6
private theorem box34500_5_gram0_checked : box34500_5_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_5_start = true :=
  Tree.checkToFrom_split_eq box34500_5_gram0_run box34500_5_gram0_left_eq box34500_5_gram0_right_eq box34500_5_gram1_checked box34500_5_gram6_checked

def box34500_5 : CoherenceTree 11 := .box box34500_5_gram0

theorem box34500_5_checked : box34500_5.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box34500_5_gram0)
    box34500_5_start_eq box34500_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
