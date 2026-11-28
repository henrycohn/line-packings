module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10562_14_start : Option (Grid 12) := box10562_14_startRows.map Grid.ofRows
private theorem box10562_14_start_eq : (some (angleStart row10562Pattern row10562Cuts (208959985835573, 209329421742506))) = box10562_14_start := by decide +kernel

private def box10562_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_start.bind (run row10562Orientation.signs 7 0x2130a38787a36582a38260323260))).map Grid.toRows)
private def box10562_14_gram0_run0 : Option (Grid 12) := box10562_14_gram0_run0Rows.map Grid.ofRows
private theorem box10562_14_gram0_run0_eq : (box10562_14_start.bind (run row10562Orientation.signs 7 0x2130a38787a36582a38260323260)) = box10562_14_gram0_run0 := by decide +kernel

private theorem box10562_14_gram0_run : box10562_14_start.bind (run row10562Orientation.signs 7 0x2130a38787a36582a38260323260) = box10562_14_gram0_run0 :=
  box10562_14_gram0_run0_eq

private def box10562_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram0_run0 0 0 4 7 (-117579207024963) false).map Grid.toRows)
private def box10562_14_gram0_left : Option (Grid 12) := box10562_14_gram0_leftRows.map Grid.ofRows
private theorem box10562_14_gram0_left_eq : splitChild? row10562Orientation.signs box10562_14_gram0_run0 0 0 4 7 (-117579207024963) false = box10562_14_gram0_left := by decide +kernel

private def box10562_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram0_run0 0 0 4 7 (-117579207024963) true).map Grid.toRows)
private def box10562_14_gram0_right : Option (Grid 12) := box10562_14_gram0_rightRows.map Grid.ofRows
private theorem box10562_14_gram0_right_eq : splitChild? row10562Orientation.signs box10562_14_gram0_run0 0 0 4 7 (-117579207024963) true = box10562_14_gram0_right := by decide +kernel

private def box10562_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram0_left.bind (run row10562Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10562_14_gram1_run0 : Option (Grid 12) := box10562_14_gram1_run0Rows.map Grid.ofRows
private theorem box10562_14_gram1_run0_eq : (box10562_14_gram0_left.bind (run row10562Orientation.signs 1 0x6487)) = box10562_14_gram1_run0 := by decide +kernel

private theorem box10562_14_gram1_run : box10562_14_gram0_left.bind (run row10562Orientation.signs 1 0x6487) = box10562_14_gram1_run0 :=
  box10562_14_gram1_run0_eq

private def box10562_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram1_run0 0 0 3 4 (89574658547143) false).map Grid.toRows)
private def box10562_14_gram1_left : Option (Grid 12) := box10562_14_gram1_leftRows.map Grid.ofRows
private theorem box10562_14_gram1_left_eq : splitChild? row10562Orientation.signs box10562_14_gram1_run0 0 0 3 4 (89574658547143) false = box10562_14_gram1_left := by decide +kernel

private def box10562_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram1_run0 0 0 3 4 (89574658547143) true).map Grid.toRows)
private def box10562_14_gram1_right : Option (Grid 12) := box10562_14_gram1_rightRows.map Grid.ofRows
private theorem box10562_14_gram1_right_eq : splitChild? row10562Orientation.signs box10562_14_gram1_run0 0 0 3 4 (89574658547143) true = box10562_14_gram1_right := by decide +kernel

private def box10562_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram1_left.bind (run row10562Orientation.signs 7 0x4380403143808043403143804031))).map Grid.toRows)
private def box10562_14_gram2_run0 : Option (Grid 12) := box10562_14_gram2_run0Rows.map Grid.ofRows
private theorem box10562_14_gram2_run0_eq : (box10562_14_gram1_left.bind (run row10562Orientation.signs 7 0x4380403143808043403143804031)) = box10562_14_gram2_run0 := by decide +kernel

private theorem box10562_14_gram2_run : box10562_14_gram1_left.bind (run row10562Orientation.signs 7 0x4380403143808043403143804031) = box10562_14_gram2_run0 :=
  box10562_14_gram2_run0_eq

private def box10562_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram2_run0 0 0 4 7 (-144244007003087) false).map Grid.toRows)
private def box10562_14_gram2_left : Option (Grid 12) := box10562_14_gram2_leftRows.map Grid.ofRows
private theorem box10562_14_gram2_left_eq : splitChild? row10562Orientation.signs box10562_14_gram2_run0 0 0 4 7 (-144244007003087) false = box10562_14_gram2_left := by decide +kernel

private def box10562_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram2_run0 0 0 4 7 (-144244007003087) true).map Grid.toRows)
private def box10562_14_gram2_right : Option (Grid 12) := box10562_14_gram2_rightRows.map Grid.ofRows
private theorem box10562_14_gram2_right_eq : splitChild? row10562Orientation.signs box10562_14_gram2_run0 0 0 4 7 (-144244007003087) true = box10562_14_gram2_right := by decide +kernel

private def box10562_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram2_left.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_14_gram3_run0 : Option (Grid 12) := box10562_14_gram3_run0Rows.map Grid.ofRows
private theorem box10562_14_gram3_run0_eq : (box10562_14_gram2_left.bind (run row10562Orientation.signs 1 0x7043)) = box10562_14_gram3_run0 := by decide +kernel

private theorem box10562_14_gram3_run : box10562_14_gram2_left.bind (run row10562Orientation.signs 1 0x7043) = box10562_14_gram3_run0 :=
  box10562_14_gram3_run0_eq

def box10562_14_gram3 : Tree 12 := .close 1 0x7043
private theorem box10562_14_gram3_checked : box10562_14_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram3_run (by decide +kernel)

private def box10562_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram2_right.bind (run row10562Orientation.signs 9 0x85baba8585baba8585baba85a8b5ba94a974))).map Grid.toRows)
private def box10562_14_gram4_run0 : Option (Grid 12) := box10562_14_gram4_run0Rows.map Grid.ofRows
private theorem box10562_14_gram4_run0_eq : (box10562_14_gram2_right.bind (run row10562Orientation.signs 9 0x85baba8585baba8585baba85a8b5ba94a974)) = box10562_14_gram4_run0 := by decide +kernel

private theorem box10562_14_gram4_run : box10562_14_gram2_right.bind (run row10562Orientation.signs 9 0x85baba8585baba8585baba85a8b5ba94a974) = box10562_14_gram4_run0 :=
  box10562_14_gram4_run0_eq

private def box10562_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram4_run0 0 0 3 4 (73034036764161) false).map Grid.toRows)
private def box10562_14_gram4_left : Option (Grid 12) := box10562_14_gram4_leftRows.map Grid.ofRows
private theorem box10562_14_gram4_left_eq : splitChild? row10562Orientation.signs box10562_14_gram4_run0 0 0 3 4 (73034036764161) false = box10562_14_gram4_left := by decide +kernel

private def box10562_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram4_run0 0 0 3 4 (73034036764161) true).map Grid.toRows)
private def box10562_14_gram4_right : Option (Grid 12) := box10562_14_gram4_rightRows.map Grid.ofRows
private theorem box10562_14_gram4_right_eq : splitChild? row10562Orientation.signs box10562_14_gram4_run0 0 0 3 4 (73034036764161) true = box10562_14_gram4_right := by decide +kernel

private def box10562_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram4_left.bind (run row10562Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10562_14_gram5_run0 : Option (Grid 12) := box10562_14_gram5_run0Rows.map Grid.ofRows
private theorem box10562_14_gram5_run0_eq : (box10562_14_gram4_left.bind (run row10562Orientation.signs 2 0x43104083)) = box10562_14_gram5_run0 := by decide +kernel

private theorem box10562_14_gram5_run : box10562_14_gram4_left.bind (run row10562Orientation.signs 2 0x43104083) = box10562_14_gram5_run0 :=
  box10562_14_gram5_run0_eq

def box10562_14_gram5 : Tree 12 := .close 2 0x43104083
private theorem box10562_14_gram5_checked : box10562_14_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram5_run (by decide +kernel)

private def box10562_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram4_right.bind (run row10562Orientation.signs 32 0x4231428021303210428321838231213032102183213032102183324021303210218342313240213021834231324042313240213042103240213042103260425021305082506260323260608481434031))).map Grid.toRows)
private def box10562_14_gram6_run0 : Option (Grid 12) := box10562_14_gram6_run0Rows.map Grid.ofRows
private theorem box10562_14_gram6_run0_eq : (box10562_14_gram4_right.bind (run row10562Orientation.signs 32 0x4231428021303210428321838231213032102183213032102183324021303210218342313240213021834231324042313240213042103240213042103260425021305082506260323260608481434031)) = box10562_14_gram6_run0 := by decide +kernel

private def box10562_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram6_run0.bind (run row10562Orientation.signs 8 0x42314280213032104283218382312130))).map Grid.toRows)
private def box10562_14_gram6_run32 : Option (Grid 12) := box10562_14_gram6_run32Rows.map Grid.ofRows
private theorem box10562_14_gram6_run32_eq : (box10562_14_gram6_run0.bind (run row10562Orientation.signs 8 0x42314280213032104283218382312130)) = box10562_14_gram6_run32 := by decide +kernel

private theorem box10562_14_gram6_run : box10562_14_gram4_right.bind (run row10562Orientation.signs 40 0x4231428021303210428321838231213032102183213032102183324021303210218342313240213021834231324042313240213042103240213042103260425021305082506260323260608481434031) = box10562_14_gram6_run32 :=
  run_from_eq row10562Orientation.signs 32 8 0x4231428021303210428321838231213032102183213032102183324021303210218342313240213021834231324042313240213042103240213042103260425021305082506260323260608481434031 box10562_14_gram6_run0_eq (box10562_14_gram6_run32_eq)

def box10562_14_gram6 : Tree 12 := .close 40 0x4231428021303210428321838231213032102183213032102183324021303210218342313240213021834231324042313240213042103240213042103260425021305082506260323260608481434031
private theorem box10562_14_gram6_checked : box10562_14_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram6_run (by decide +kernel)

def box10562_14_gram4 : Tree 12 := .split 9 0x85baba8585baba8585baba85a8b5ba94a974 3 4 (73034036764161) box10562_14_gram5 box10562_14_gram6
private theorem box10562_14_gram4_checked : box10562_14_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram4_run box10562_14_gram4_left_eq box10562_14_gram4_right_eq box10562_14_gram5_checked box10562_14_gram6_checked

def box10562_14_gram2 : Tree 12 := .split 7 0x4380403143808043403143804031 4 7 (-144244007003087) box10562_14_gram3 box10562_14_gram4
private theorem box10562_14_gram2_checked : box10562_14_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram2_run box10562_14_gram2_left_eq box10562_14_gram2_right_eq box10562_14_gram3_checked box10562_14_gram4_checked

private def box10562_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram1_right.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_14_gram7_run0 : Option (Grid 12) := box10562_14_gram7_run0Rows.map Grid.ofRows
private theorem box10562_14_gram7_run0_eq : (box10562_14_gram1_right.bind (run row10562Orientation.signs 1 0x7043)) = box10562_14_gram7_run0 := by decide +kernel

private theorem box10562_14_gram7_run : box10562_14_gram1_right.bind (run row10562Orientation.signs 1 0x7043) = box10562_14_gram7_run0 :=
  box10562_14_gram7_run0_eq

def box10562_14_gram7 : Tree 12 := .close 1 0x7043
private theorem box10562_14_gram7_checked : box10562_14_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram7_run (by decide +kernel)

def box10562_14_gram1 : Tree 12 := .split 1 0x6487 3 4 (89574658547143) box10562_14_gram2 box10562_14_gram7
private theorem box10562_14_gram1_checked : box10562_14_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram1_run box10562_14_gram1_left_eq box10562_14_gram1_right_eq box10562_14_gram2_checked box10562_14_gram7_checked

private def box10562_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram0_right.bind (run row10562Orientation.signs 25 0x65b840314380431085b640314380431065b885b640314380431065b885b6403143804031431065b8b7a885b6ba94a9744031))).map Grid.toRows)
private def box10562_14_gram8_run0 : Option (Grid 12) := box10562_14_gram8_run0Rows.map Grid.ofRows
private theorem box10562_14_gram8_run0_eq : (box10562_14_gram0_right.bind (run row10562Orientation.signs 25 0x65b840314380431085b640314380431065b885b640314380431065b885b6403143804031431065b8b7a885b6ba94a9744031)) = box10562_14_gram8_run0 := by decide +kernel

private theorem box10562_14_gram8_run : box10562_14_gram0_right.bind (run row10562Orientation.signs 25 0x65b840314380431085b640314380431065b885b640314380431065b885b6403143804031431065b8b7a885b6ba94a9744031) = box10562_14_gram8_run0 :=
  box10562_14_gram8_run0_eq

private def box10562_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram8_run0 0 0 3 4 (100065293295793) false).map Grid.toRows)
private def box10562_14_gram8_left : Option (Grid 12) := box10562_14_gram8_leftRows.map Grid.ofRows
private theorem box10562_14_gram8_left_eq : splitChild? row10562Orientation.signs box10562_14_gram8_run0 0 0 3 4 (100065293295793) false = box10562_14_gram8_left := by decide +kernel

private def box10562_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram8_run0 0 0 3 4 (100065293295793) true).map Grid.toRows)
private def box10562_14_gram8_right : Option (Grid 12) := box10562_14_gram8_rightRows.map Grid.ofRows
private theorem box10562_14_gram8_right_eq : splitChild? row10562Orientation.signs box10562_14_gram8_run0 0 0 3 4 (100065293295793) true = box10562_14_gram8_right := by decide +kernel

private def box10562_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram8_left.bind (run row10562Orientation.signs 4 0xba8585b665b885b6))).map Grid.toRows)
private def box10562_14_gram9_run0 : Option (Grid 12) := box10562_14_gram9_run0Rows.map Grid.ofRows
private theorem box10562_14_gram9_run0_eq : (box10562_14_gram8_left.bind (run row10562Orientation.signs 4 0xba8585b665b885b6)) = box10562_14_gram9_run0 := by decide +kernel

private theorem box10562_14_gram9_run : box10562_14_gram8_left.bind (run row10562Orientation.signs 4 0xba8585b665b885b6) = box10562_14_gram9_run0 :=
  box10562_14_gram9_run0_eq

private def box10562_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram9_run0 0 0 4 7 (-73178784641837) false).map Grid.toRows)
private def box10562_14_gram9_left : Option (Grid 12) := box10562_14_gram9_leftRows.map Grid.ofRows
private theorem box10562_14_gram9_left_eq : splitChild? row10562Orientation.signs box10562_14_gram9_run0 0 0 4 7 (-73178784641837) false = box10562_14_gram9_left := by decide +kernel

private def box10562_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram9_run0 0 0 4 7 (-73178784641837) true).map Grid.toRows)
private def box10562_14_gram9_right : Option (Grid 12) := box10562_14_gram9_rightRows.map Grid.ofRows
private theorem box10562_14_gram9_right_eq : splitChild? row10562Orientation.signs box10562_14_gram9_run0 0 0 4 7 (-73178784641837) true = box10562_14_gram9_right := by decide +kernel

private theorem box10562_14_gram10_run : box10562_14_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_14_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_14_gram9_left

private def box10562_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram9_left 0 0 3 4 (76313237813578) false).map Grid.toRows)
private def box10562_14_gram10_left : Option (Grid 12) := box10562_14_gram10_leftRows.map Grid.ofRows
private theorem box10562_14_gram10_left_eq : splitChild? row10562Orientation.signs box10562_14_gram9_left 0 0 3 4 (76313237813578) false = box10562_14_gram10_left := by decide +kernel

private def box10562_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram9_left 0 0 3 4 (76313237813578) true).map Grid.toRows)
private def box10562_14_gram10_right : Option (Grid 12) := box10562_14_gram10_rightRows.map Grid.ofRows
private theorem box10562_14_gram10_right_eq : splitChild? row10562Orientation.signs box10562_14_gram9_left 0 0 3 4 (76313237813578) true = box10562_14_gram10_right := by decide +kernel

private def box10562_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram10_left.bind (run row10562Orientation.signs 24 0x218021303210218380313280324021304210814380434380326042508043508250626032438032606084648340838043))).map Grid.toRows)
private def box10562_14_gram11_run0 : Option (Grid 12) := box10562_14_gram11_run0Rows.map Grid.ofRows
private theorem box10562_14_gram11_run0_eq : (box10562_14_gram10_left.bind (run row10562Orientation.signs 24 0x218021303210218380313280324021304210814380434380326042508043508250626032438032606084648340838043)) = box10562_14_gram11_run0 := by decide +kernel

private theorem box10562_14_gram11_run : box10562_14_gram10_left.bind (run row10562Orientation.signs 24 0x218021303210218380313280324021304210814380434380326042508043508250626032438032606084648340838043) = box10562_14_gram11_run0 :=
  box10562_14_gram11_run0_eq

def box10562_14_gram11 : Tree 12 := .close 24 0x218021303210218380313280324021304210814380434380326042508043508250626032438032606084648340838043
private theorem box10562_14_gram11_checked : box10562_14_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram11_run (by decide +kernel)

private theorem box10562_14_gram12_run : box10562_14_gram10_right.bind (run row10562Orientation.signs 0 0x0) = box10562_14_gram10_right :=
  run_from_zero row10562Orientation.signs 0 box10562_14_gram10_right

private def box10562_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram10_right 0 0 4 7 (-95378995833400) false).map Grid.toRows)
private def box10562_14_gram12_left : Option (Grid 12) := box10562_14_gram12_leftRows.map Grid.ofRows
private theorem box10562_14_gram12_left_eq : splitChild? row10562Orientation.signs box10562_14_gram10_right 0 0 4 7 (-95378995833400) false = box10562_14_gram12_left := by decide +kernel

private def box10562_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram10_right 0 0 4 7 (-95378995833400) true).map Grid.toRows)
private def box10562_14_gram12_right : Option (Grid 12) := box10562_14_gram12_rightRows.map Grid.ofRows
private theorem box10562_14_gram12_right_eq : splitChild? row10562Orientation.signs box10562_14_gram10_right 0 0 4 7 (-95378995833400) true = box10562_14_gram12_right := by decide +kernel

private def box10562_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram12_left.bind (run row10562Orientation.signs 3 0xa041a197a974))).map Grid.toRows)
private def box10562_14_gram13_run0 : Option (Grid 12) := box10562_14_gram13_run0Rows.map Grid.ofRows
private theorem box10562_14_gram13_run0_eq : (box10562_14_gram12_left.bind (run row10562Orientation.signs 3 0xa041a197a974)) = box10562_14_gram13_run0 := by decide +kernel

private theorem box10562_14_gram13_run : box10562_14_gram12_left.bind (run row10562Orientation.signs 3 0xa041a197a974) = box10562_14_gram13_run0 :=
  box10562_14_gram13_run0_eq

private def box10562_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram13_run0 0 0 3 4 (88189265554685) false).map Grid.toRows)
private def box10562_14_gram13_left : Option (Grid 12) := box10562_14_gram13_leftRows.map Grid.ofRows
private theorem box10562_14_gram13_left_eq : splitChild? row10562Orientation.signs box10562_14_gram13_run0 0 0 3 4 (88189265554685) false = box10562_14_gram13_left := by decide +kernel

private def box10562_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram13_run0 0 0 3 4 (88189265554685) true).map Grid.toRows)
private def box10562_14_gram13_right : Option (Grid 12) := box10562_14_gram13_rightRows.map Grid.ofRows
private theorem box10562_14_gram13_right_eq : splitChild? row10562Orientation.signs box10562_14_gram13_run0 0 0 3 4 (88189265554685) true = box10562_14_gram13_right := by decide +kernel

private def box10562_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram13_left.bind (run row10562Orientation.signs 16 0x421021303260b043506260323260b086b384608464838143a043804370434031))).map Grid.toRows)
private def box10562_14_gram14_run0 : Option (Grid 12) := box10562_14_gram14_run0Rows.map Grid.ofRows
private theorem box10562_14_gram14_run0_eq : (box10562_14_gram13_left.bind (run row10562Orientation.signs 16 0x421021303260b043506260323260b086b384608464838143a043804370434031)) = box10562_14_gram14_run0 := by decide +kernel

private theorem box10562_14_gram14_run : box10562_14_gram13_left.bind (run row10562Orientation.signs 16 0x421021303260b043506260323260b086b384608464838143a043804370434031) = box10562_14_gram14_run0 :=
  box10562_14_gram14_run0_eq

private def box10562_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram14_run0 0 0 4 7 (-106479101429182) false).map Grid.toRows)
private def box10562_14_gram14_left : Option (Grid 12) := box10562_14_gram14_leftRows.map Grid.ofRows
private theorem box10562_14_gram14_left_eq : splitChild? row10562Orientation.signs box10562_14_gram14_run0 0 0 4 7 (-106479101429182) false = box10562_14_gram14_left := by decide +kernel

private def box10562_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram14_run0 0 0 4 7 (-106479101429182) true).map Grid.toRows)
private def box10562_14_gram14_right : Option (Grid 12) := box10562_14_gram14_rightRows.map Grid.ofRows
private theorem box10562_14_gram14_right_eq : splitChild? row10562Orientation.signs box10562_14_gram14_run0 0 0 4 7 (-106479101429182) true = box10562_14_gram14_right := by decide +kernel

private def box10562_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram14_left.bind (run row10562Orientation.signs 32 0xba80ba50a840a0b8b0a8b0a5a074508240828231423142a02130321085ba70a8a087a0b5ba85218350823280324085ba42a8a097a8b590a4ba94a97487437043))).map Grid.toRows)
private def box10562_14_gram15_run0 : Option (Grid 12) := box10562_14_gram15_run0Rows.map Grid.ofRows
private theorem box10562_14_gram15_run0_eq : (box10562_14_gram14_left.bind (run row10562Orientation.signs 32 0xba80ba50a840a0b8b0a8b0a5a074508240828231423142a02130321085ba70a8a087a0b5ba85218350823280324085ba42a8a097a8b590a4ba94a97487437043)) = box10562_14_gram15_run0 := by decide +kernel

private theorem box10562_14_gram15_run : box10562_14_gram14_left.bind (run row10562Orientation.signs 32 0xba80ba50a840a0b8b0a8b0a5a074508240828231423142a02130321085ba70a8a087a0b5ba85218350823280324085ba42a8a097a8b590a4ba94a97487437043) = box10562_14_gram15_run0 :=
  box10562_14_gram15_run0_eq

def box10562_14_gram15 : Tree 12 := .close 32 0xba80ba50a840a0b8b0a8b0a5a074508240828231423142a02130321085ba70a8a087a0b5ba85218350823280324085ba42a8a097a8b590a4ba94a97487437043
private theorem box10562_14_gram15_checked : box10562_14_gram15.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram15_run (by decide +kernel)

private def box10562_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram14_right.bind (run row10562Orientation.signs 23 0x423121302183324042312130218332404231213032404231324042a0a280a074a041a174a197a8b5ba94a9749174))).map Grid.toRows)
private def box10562_14_gram16_run0 : Option (Grid 12) := box10562_14_gram16_run0Rows.map Grid.ofRows
private theorem box10562_14_gram16_run0_eq : (box10562_14_gram14_right.bind (run row10562Orientation.signs 23 0x423121302183324042312130218332404231213032404231324042a0a280a074a041a174a197a8b5ba94a9749174)) = box10562_14_gram16_run0 := by decide +kernel

private theorem box10562_14_gram16_run : box10562_14_gram14_right.bind (run row10562Orientation.signs 23 0x423121302183324042312130218332404231213032404231324042a0a280a074a041a174a197a8b5ba94a9749174) = box10562_14_gram16_run0 :=
  box10562_14_gram16_run0_eq

private def box10562_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram16_run0 0 0 3 4 (82251251684131) false).map Grid.toRows)
private def box10562_14_gram16_left : Option (Grid 12) := box10562_14_gram16_leftRows.map Grid.ofRows
private theorem box10562_14_gram16_left_eq : splitChild? row10562Orientation.signs box10562_14_gram16_run0 0 0 3 4 (82251251684131) false = box10562_14_gram16_left := by decide +kernel

private def box10562_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram16_run0 0 0 3 4 (82251251684131) true).map Grid.toRows)
private def box10562_14_gram16_right : Option (Grid 12) := box10562_14_gram16_rightRows.map Grid.ofRows
private theorem box10562_14_gram16_right_eq : splitChild? row10562Orientation.signs box10562_14_gram16_run0 0 0 3 4 (82251251684131) true = box10562_14_gram16_right := by decide +kernel

private def box10562_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram16_left.bind (run row10562Orientation.signs 15 0xa082a05282a0a280a84050baa2b5b0a5a074b283b2437043403132803240))).map Grid.toRows)
private def box10562_14_gram17_run0 : Option (Grid 12) := box10562_14_gram17_run0Rows.map Grid.ofRows
private theorem box10562_14_gram17_run0_eq : (box10562_14_gram16_left.bind (run row10562Orientation.signs 15 0xa082a05282a0a280a84050baa2b5b0a5a074b283b2437043403132803240)) = box10562_14_gram17_run0 := by decide +kernel

private theorem box10562_14_gram17_run : box10562_14_gram16_left.bind (run row10562Orientation.signs 15 0xa082a05282a0a280a84050baa2b5b0a5a074b283b2437043403132803240) = box10562_14_gram17_run0 :=
  box10562_14_gram17_run0_eq

def box10562_14_gram17 : Tree 12 := .close 15 0xa082a05282a0a280a84050baa2b5b0a5a074b283b2437043403132803240
private theorem box10562_14_gram17_checked : box10562_14_gram17.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram17_run (by decide +kernel)

private def box10562_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram16_right.bind (run row10562Orientation.signs 9 0x218021308210321021833280814380434031))).map Grid.toRows)
private def box10562_14_gram18_run0 : Option (Grid 12) := box10562_14_gram18_run0Rows.map Grid.ofRows
private theorem box10562_14_gram18_run0_eq : (box10562_14_gram16_right.bind (run row10562Orientation.signs 9 0x218021308210321021833280814380434031)) = box10562_14_gram18_run0 := by decide +kernel

private theorem box10562_14_gram18_run : box10562_14_gram16_right.bind (run row10562Orientation.signs 9 0x218021308210321021833280814380434031) = box10562_14_gram18_run0 :=
  box10562_14_gram18_run0_eq

def box10562_14_gram18 : Tree 12 := .close 9 0x218021308210321021833280814380434031
private theorem box10562_14_gram18_checked : box10562_14_gram18.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram18_run (by decide +kernel)

def box10562_14_gram16 : Tree 12 := .split 23 0x423121302183324042312130218332404231213032404231324042a0a280a074a041a174a197a8b5ba94a9749174 3 4 (82251251684131) box10562_14_gram17 box10562_14_gram18
private theorem box10562_14_gram16_checked : box10562_14_gram16.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram16_run box10562_14_gram16_left_eq box10562_14_gram16_right_eq box10562_14_gram17_checked box10562_14_gram18_checked

def box10562_14_gram14 : Tree 12 := .split 16 0x421021303260b043506260323260b086b384608464838143a043804370434031 4 7 (-106479101429182) box10562_14_gram15 box10562_14_gram16
private theorem box10562_14_gram14_checked : box10562_14_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram14_run box10562_14_gram14_left_eq box10562_14_gram14_right_eq box10562_14_gram15_checked box10562_14_gram16_checked

private def box10562_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram13_right.bind (run row10562Orientation.signs 8 0x506242108143a0438043704360434031))).map Grid.toRows)
private def box10562_14_gram19_run0 : Option (Grid 12) := box10562_14_gram19_run0Rows.map Grid.ofRows
private theorem box10562_14_gram19_run0_eq : (box10562_14_gram13_right.bind (run row10562Orientation.signs 8 0x506242108143a0438043704360434031)) = box10562_14_gram19_run0 := by decide +kernel

private theorem box10562_14_gram19_run : box10562_14_gram13_right.bind (run row10562Orientation.signs 8 0x506242108143a0438043704360434031) = box10562_14_gram19_run0 :=
  box10562_14_gram19_run0_eq

private def box10562_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram19_run0 0 0 4 7 (-106479101429182) false).map Grid.toRows)
private def box10562_14_gram19_left : Option (Grid 12) := box10562_14_gram19_leftRows.map Grid.ofRows
private theorem box10562_14_gram19_left_eq : splitChild? row10562Orientation.signs box10562_14_gram19_run0 0 0 4 7 (-106479101429182) false = box10562_14_gram19_left := by decide +kernel

private def box10562_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram19_run0 0 0 4 7 (-106479101429182) true).map Grid.toRows)
private def box10562_14_gram19_right : Option (Grid 12) := box10562_14_gram19_rightRows.map Grid.ofRows
private theorem box10562_14_gram19_right_eq : splitChild? row10562Orientation.signs box10562_14_gram19_run0 0 0 4 7 (-106479101429182) true = box10562_14_gram19_right := by decide +kernel

private def box10562_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram19_left.bind (run row10562Orientation.signs 17 0x4082423142a021303210a085a07421835082324085ba42a8a087a8b5ba94a9748743))).map Grid.toRows)
private def box10562_14_gram20_run0 : Option (Grid 12) := box10562_14_gram20_run0Rows.map Grid.ofRows
private theorem box10562_14_gram20_run0_eq : (box10562_14_gram19_left.bind (run row10562Orientation.signs 17 0x4082423142a021303210a085a07421835082324085ba42a8a087a8b5ba94a9748743)) = box10562_14_gram20_run0 := by decide +kernel

private theorem box10562_14_gram20_run : box10562_14_gram19_left.bind (run row10562Orientation.signs 17 0x4082423142a021303210a085a07421835082324085ba42a8a087a8b5ba94a9748743) = box10562_14_gram20_run0 :=
  box10562_14_gram20_run0_eq

def box10562_14_gram20 : Tree 12 := .close 17 0x4082423142a021303210a085a07421835082324085ba42a8a087a8b5ba94a9748743
private theorem box10562_14_gram20_checked : box10562_14_gram20.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram20_run (by decide +kernel)

private def box10562_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram19_right.bind (run row10562Orientation.signs 29 0x8021218082402130321021844283423132402130423142a0a280a8403240a07442a3a341a04142312130a174324042a8a197a8b5ba94a9749174))).map Grid.toRows)
private def box10562_14_gram21_run0 : Option (Grid 12) := box10562_14_gram21_run0Rows.map Grid.ofRows
private theorem box10562_14_gram21_run0_eq : (box10562_14_gram19_right.bind (run row10562Orientation.signs 29 0x8021218082402130321021844283423132402130423142a0a280a8403240a07442a3a341a04142312130a174324042a8a197a8b5ba94a9749174)) = box10562_14_gram21_run0 := by decide +kernel

private theorem box10562_14_gram21_run : box10562_14_gram19_right.bind (run row10562Orientation.signs 29 0x8021218082402130321021844283423132402130423142a0a280a8403240a07442a3a341a04142312130a174324042a8a197a8b5ba94a9749174) = box10562_14_gram21_run0 :=
  box10562_14_gram21_run0_eq

def box10562_14_gram21 : Tree 12 := .close 29 0x8021218082402130321021844283423132402130423142a0a280a8403240a07442a3a341a04142312130a174324042a8a197a8b5ba94a9749174
private theorem box10562_14_gram21_checked : box10562_14_gram21.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram21_run (by decide +kernel)

def box10562_14_gram19 : Tree 12 := .split 8 0x506242108143a0438043704360434031 4 7 (-106479101429182) box10562_14_gram20 box10562_14_gram21
private theorem box10562_14_gram19_checked : box10562_14_gram19.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram19_run box10562_14_gram19_left_eq box10562_14_gram19_right_eq box10562_14_gram20_checked box10562_14_gram21_checked

def box10562_14_gram13 : Tree 12 := .split 3 0xa041a197a974 3 4 (88189265554685) box10562_14_gram14 box10562_14_gram19
private theorem box10562_14_gram13_checked : box10562_14_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram13_run box10562_14_gram13_left_eq box10562_14_gram13_right_eq box10562_14_gram14_checked box10562_14_gram19_checked

private def box10562_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram12_right.bind (run row10562Orientation.signs 2 0xa197a974))).map Grid.toRows)
private def box10562_14_gram22_run0 : Option (Grid 12) := box10562_14_gram22_run0Rows.map Grid.ofRows
private theorem box10562_14_gram22_run0_eq : (box10562_14_gram12_right.bind (run row10562Orientation.signs 2 0xa197a974)) = box10562_14_gram22_run0 := by decide +kernel

private theorem box10562_14_gram22_run : box10562_14_gram12_right.bind (run row10562Orientation.signs 2 0xa197a974) = box10562_14_gram22_run0 :=
  box10562_14_gram22_run0_eq

private def box10562_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram22_run0 0 0 3 4 (88189265554685) false).map Grid.toRows)
private def box10562_14_gram22_left : Option (Grid 12) := box10562_14_gram22_leftRows.map Grid.ofRows
private theorem box10562_14_gram22_left_eq : splitChild? row10562Orientation.signs box10562_14_gram22_run0 0 0 3 4 (88189265554685) false = box10562_14_gram22_left := by decide +kernel

private def box10562_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram22_run0 0 0 3 4 (88189265554685) true).map Grid.toRows)
private def box10562_14_gram22_right : Option (Grid 12) := box10562_14_gram22_rightRows.map Grid.ofRows
private theorem box10562_14_gram22_right_eq : splitChild? row10562Orientation.signs box10562_14_gram22_run0 0 0 3 4 (88189265554685) true = box10562_14_gram22_right := by decide +kernel

private def box10562_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram22_left.bind (run row10562Orientation.signs 14 0x20a992b8b2a598748743a280a8408740a074a073a043804370434031))).map Grid.toRows)
private def box10562_14_gram23_run0 : Option (Grid 12) := box10562_14_gram23_run0Rows.map Grid.ofRows
private theorem box10562_14_gram23_run0_eq : (box10562_14_gram22_left.bind (run row10562Orientation.signs 14 0x20a992b8b2a598748743a280a8408740a074a073a043804370434031)) = box10562_14_gram23_run0 := by decide +kernel

private theorem box10562_14_gram23_run : box10562_14_gram22_left.bind (run row10562Orientation.signs 14 0x20a992b8b2a598748743a280a8408740a074a073a043804370434031) = box10562_14_gram23_run0 :=
  box10562_14_gram23_run0_eq

def box10562_14_gram23 : Tree 12 := .close 14 0x20a992b8b2a598748743a280a8408740a074a073a043804370434031
private theorem box10562_14_gram23_checked : box10562_14_gram23.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram23_run (by decide +kernel)

private def box10562_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram22_right.bind (run row10562Orientation.signs 10 0x4231213032606043421064838143a04380434031))).map Grid.toRows)
private def box10562_14_gram24_run0 : Option (Grid 12) := box10562_14_gram24_run0Rows.map Grid.ofRows
private theorem box10562_14_gram24_run0_eq : (box10562_14_gram22_right.bind (run row10562Orientation.signs 10 0x4231213032606043421064838143a04380434031)) = box10562_14_gram24_run0 := by decide +kernel

private theorem box10562_14_gram24_run : box10562_14_gram22_right.bind (run row10562Orientation.signs 10 0x4231213032606043421064838143a04380434031) = box10562_14_gram24_run0 :=
  box10562_14_gram24_run0_eq

private def box10562_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram24_run0 0 0 4 7 (-84278890237619) false).map Grid.toRows)
private def box10562_14_gram24_left : Option (Grid 12) := box10562_14_gram24_leftRows.map Grid.ofRows
private theorem box10562_14_gram24_left_eq : splitChild? row10562Orientation.signs box10562_14_gram24_run0 0 0 4 7 (-84278890237619) false = box10562_14_gram24_left := by decide +kernel

private def box10562_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_14_gram24_run0 0 0 4 7 (-84278890237619) true).map Grid.toRows)
private def box10562_14_gram24_right : Option (Grid 12) := box10562_14_gram24_rightRows.map Grid.ofRows
private theorem box10562_14_gram24_right_eq : splitChild? row10562Orientation.signs box10562_14_gram24_run0 0 0 4 7 (-84278890237619) true = box10562_14_gram24_right := by decide +kernel

private def box10562_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram24_left.bind (run row10562Orientation.signs 24 0x312032842184428342313240213032102183423142a0a280a840324042a3a341a04142313240a17442a3a197a3749174))).map Grid.toRows)
private def box10562_14_gram25_run0 : Option (Grid 12) := box10562_14_gram25_run0Rows.map Grid.ofRows
private theorem box10562_14_gram25_run0_eq : (box10562_14_gram24_left.bind (run row10562Orientation.signs 24 0x312032842184428342313240213032102183423142a0a280a840324042a3a341a04142313240a17442a3a197a3749174)) = box10562_14_gram25_run0 := by decide +kernel

private theorem box10562_14_gram25_run : box10562_14_gram24_left.bind (run row10562Orientation.signs 24 0x312032842184428342313240213032102183423142a0a280a840324042a3a341a04142313240a17442a3a197a3749174) = box10562_14_gram25_run0 :=
  box10562_14_gram25_run0_eq

def box10562_14_gram25 : Tree 12 := .close 24 0x312032842184428342313240213032102183423142a0a280a840324042a3a341a04142313240a17442a3a197a3749174
private theorem box10562_14_gram25_checked : box10562_14_gram25.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box10562_14_gram25_run (by decide +kernel)

private def box10562_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram24_right.bind (run row10562Orientation.signs 21 0xb287728682b5b2a572a487a342a38743a243423121a0a280a8408740a340b794a174a074a07371437043))).map Grid.toRows)
private def box10562_14_gram26_run0 : Option (Grid 12) := box10562_14_gram26_run0Rows.map Grid.ofRows
private theorem box10562_14_gram26_run0_eq : (box10562_14_gram24_right.bind (run row10562Orientation.signs 21 0xb287728682b5b2a572a487a342a38743a243423121a0a280a8408740a340b794a174a074a07371437043)) = box10562_14_gram26_run0 := by decide +kernel

private theorem box10562_14_gram26_run : box10562_14_gram24_right.bind (run row10562Orientation.signs 21 0xb287728682b5b2a572a487a342a38743a243423121a0a280a8408740a340b794a174a074a07371437043) = box10562_14_gram26_run0 :=
  box10562_14_gram26_run0_eq

def box10562_14_gram26 : Tree 12 := .close 21 0xb287728682b5b2a572a487a342a38743a243423121a0a280a8408740a340b794a174a074a07371437043
private theorem box10562_14_gram26_checked : box10562_14_gram26.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram26_run (by decide +kernel)

def box10562_14_gram24 : Tree 12 := .split 10 0x4231213032606043421064838143a04380434031 4 7 (-84278890237619) box10562_14_gram25 box10562_14_gram26
private theorem box10562_14_gram24_checked : box10562_14_gram24.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram24_run box10562_14_gram24_left_eq box10562_14_gram24_right_eq box10562_14_gram25_checked box10562_14_gram26_checked

def box10562_14_gram22 : Tree 12 := .split 2 0xa197a974 3 4 (88189265554685) box10562_14_gram23 box10562_14_gram24
private theorem box10562_14_gram22_checked : box10562_14_gram22.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram22_run box10562_14_gram22_left_eq box10562_14_gram22_right_eq box10562_14_gram23_checked box10562_14_gram24_checked

def box10562_14_gram12 : Tree 12 := .split 0 0x0 4 7 (-95378995833400) box10562_14_gram13 box10562_14_gram22
private theorem box10562_14_gram12_checked : box10562_14_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram12_run box10562_14_gram12_left_eq box10562_14_gram12_right_eq box10562_14_gram13_checked box10562_14_gram22_checked

def box10562_14_gram10 : Tree 12 := .split 0 0x0 3 4 (76313237813578) box10562_14_gram11 box10562_14_gram12
private theorem box10562_14_gram10_checked : box10562_14_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram10_run box10562_14_gram10_left_eq box10562_14_gram10_right_eq box10562_14_gram11_checked box10562_14_gram12_checked

private def box10562_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram9_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box10562_14_gram27_run0 : Option (Grid 12) := box10562_14_gram27_run0Rows.map Grid.ofRows
private theorem box10562_14_gram27_run0_eq : (box10562_14_gram9_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974)) = box10562_14_gram27_run0 := by decide +kernel

private theorem box10562_14_gram27_run : box10562_14_gram9_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974) = box10562_14_gram27_run0 :=
  box10562_14_gram27_run0_eq

def box10562_14_gram27 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box10562_14_gram27_checked : box10562_14_gram27.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram27_run (by decide +kernel)

def box10562_14_gram9 : Tree 12 := .split 4 0xba8585b665b885b6 4 7 (-73178784641837) box10562_14_gram10 box10562_14_gram27
private theorem box10562_14_gram9_checked : box10562_14_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_14_gram9_run box10562_14_gram9_left_eq box10562_14_gram9_right_eq box10562_14_gram10_checked box10562_14_gram27_checked

private def box10562_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_14_gram8_right.bind (run row10562Orientation.signs 26 0x832121802130821032102183814380434031324021304310423140313240213043104210403132604310608442a3649340314310))).map Grid.toRows)
private def box10562_14_gram28_run0 : Option (Grid 12) := box10562_14_gram28_run0Rows.map Grid.ofRows
private theorem box10562_14_gram28_run0_eq : (box10562_14_gram8_right.bind (run row10562Orientation.signs 26 0x832121802130821032102183814380434031324021304310423140313240213043104210403132604310608442a3649340314310)) = box10562_14_gram28_run0 := by decide +kernel

private theorem box10562_14_gram28_run : box10562_14_gram8_right.bind (run row10562Orientation.signs 26 0x832121802130821032102183814380434031324021304310423140313240213043104210403132604310608442a3649340314310) = box10562_14_gram28_run0 :=
  box10562_14_gram28_run0_eq

def box10562_14_gram28 : Tree 12 := .close 26 0x832121802130821032102183814380434031324021304310423140313240213043104210403132604310608442a3649340314310
private theorem box10562_14_gram28_checked : box10562_14_gram28.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_14_gram28_run (by decide +kernel)

def box10562_14_gram8 : Tree 12 := .split 25 0x65b840314380431085b640314380431065b885b640314380431065b885b6403143804031431065b8b7a885b6ba94a9744031 3 4 (100065293295793) box10562_14_gram9 box10562_14_gram28
private theorem box10562_14_gram8_checked : box10562_14_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_14_gram8_run box10562_14_gram8_left_eq box10562_14_gram8_right_eq box10562_14_gram9_checked box10562_14_gram28_checked

def box10562_14_gram0 : Tree 12 := .split 7 0x2130a38787a36582a38260323260 4 7 (-117579207024963) box10562_14_gram1 box10562_14_gram8
private theorem box10562_14_gram0_checked : box10562_14_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_14_start = true :=
  Tree.checkToFrom_split_eq box10562_14_gram0_run box10562_14_gram0_left_eq box10562_14_gram0_right_eq box10562_14_gram1_checked box10562_14_gram8_checked

def box10562_14 : CoherenceTree 12 := .box box10562_14_gram0

theorem box10562_14_checked : box10562_14.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10562_14_gram0)
    box10562_14_start_eq box10562_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
