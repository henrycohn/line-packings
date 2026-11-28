module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10672_13_start : Option (Grid 12) := box10672_13_startRows.map Grid.ofRows
private theorem box10672_13_start_eq : (some (angleStart row10672Pattern row10672Cuts (208590549928640, 208959985835573))) = box10672_13_start := by decide +kernel

private def box10672_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_start.bind (run row10672Orientation.signs 10 0x2130321086942130321064a54391904140312130))).map Grid.toRows)
private def box10672_13_gram0_run0 : Option (Grid 12) := box10672_13_gram0_run0Rows.map Grid.ofRows
private theorem box10672_13_gram0_run0_eq : (box10672_13_start.bind (run row10672Orientation.signs 10 0x2130321086942130321064a54391904140312130)) = box10672_13_gram0_run0 := by decide +kernel

private theorem box10672_13_gram0_run : box10672_13_start.bind (run row10672Orientation.signs 10 0x2130321086942130321064a54391904140312130) = box10672_13_gram0_run0 :=
  box10672_13_gram0_run0_eq

private def box10672_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram0_run0 0 0 1 10 (120321873988820) false).map Grid.toRows)
private def box10672_13_gram0_left : Option (Grid 12) := box10672_13_gram0_leftRows.map Grid.ofRows
private theorem box10672_13_gram0_left_eq : splitChild? row10672Orientation.signs box10672_13_gram0_run0 0 0 1 10 (120321873988820) false = box10672_13_gram0_left := by decide +kernel

private def box10672_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram0_run0 0 0 1 10 (120321873988820) true).map Grid.toRows)
private def box10672_13_gram0_right : Option (Grid 12) := box10672_13_gram0_rightRows.map Grid.ofRows
private theorem box10672_13_gram0_right_eq : splitChild? row10672Orientation.signs box10672_13_gram0_run0 0 0 1 10 (120321873988820) true = box10672_13_gram0_right := by decide +kernel

private def box10672_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_13_gram1_run0 : Option (Grid 12) := box10672_13_gram1_run0Rows.map Grid.ofRows
private theorem box10672_13_gram1_run0_eq : (box10672_13_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_13_gram1_run0 := by decide +kernel

private theorem box10672_13_gram1_run : box10672_13_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_13_gram1_run0 :=
  box10672_13_gram1_run0_eq

private def box10672_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram1_run0 0 0 1 8 (153406658260944) false).map Grid.toRows)
private def box10672_13_gram1_left : Option (Grid 12) := box10672_13_gram1_leftRows.map Grid.ofRows
private theorem box10672_13_gram1_left_eq : splitChild? row10672Orientation.signs box10672_13_gram1_run0 0 0 1 8 (153406658260944) false = box10672_13_gram1_left := by decide +kernel

private def box10672_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram1_run0 0 0 1 8 (153406658260944) true).map Grid.toRows)
private def box10672_13_gram1_right : Option (Grid 12) := box10672_13_gram1_rightRows.map Grid.ofRows
private theorem box10672_13_gram1_right_eq : splitChild? row10672Orientation.signs box10672_13_gram1_run0 0 0 1 8 (153406658260944) true = box10672_13_gram1_right := by decide +kernel

private def box10672_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_13_gram2_run0 : Option (Grid 12) := box10672_13_gram2_run0Rows.map Grid.ofRows
private theorem box10672_13_gram2_run0_eq : (box10672_13_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_13_gram2_run0 := by decide +kernel

private theorem box10672_13_gram2_run : box10672_13_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_13_gram2_run0 :=
  box10672_13_gram2_run0_eq

def box10672_13_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_13_gram2_checked : box10672_13_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram2_run (by decide +kernel)

private theorem box10672_13_gram3_run : box10672_13_gram1_right.bind (run row10672Orientation.signs 0 0x0) = box10672_13_gram1_right :=
  run_from_zero row10672Orientation.signs 0 box10672_13_gram1_right

private def box10672_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram1_right 0 0 1 10 (76002818065444) false).map Grid.toRows)
private def box10672_13_gram3_left : Option (Grid 12) := box10672_13_gram3_leftRows.map Grid.ofRows
private theorem box10672_13_gram3_left_eq : splitChild? row10672Orientation.signs box10672_13_gram1_right 0 0 1 10 (76002818065444) false = box10672_13_gram3_left := by decide +kernel

private def box10672_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram1_right 0 0 1 10 (76002818065444) true).map Grid.toRows)
private def box10672_13_gram3_right : Option (Grid 12) := box10672_13_gram3_rightRows.map Grid.ofRows
private theorem box10672_13_gram3_right_eq : splitChild? row10672Orientation.signs box10672_13_gram1_right 0 0 1 10 (76002818065444) true = box10672_13_gram3_right := by decide +kernel

private def box10672_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box10672_13_gram4_run0 : Option (Grid 12) := box10672_13_gram4_run0Rows.map Grid.ofRows
private theorem box10672_13_gram4_run0_eq : (box10672_13_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041)) = box10672_13_gram4_run0 := by decide +kernel

private theorem box10672_13_gram4_run : box10672_13_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041) = box10672_13_gram4_run0 :=
  box10672_13_gram4_run0_eq

private def box10672_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram4_run0 0 0 1 8 (181183322048258) false).map Grid.toRows)
private def box10672_13_gram4_left : Option (Grid 12) := box10672_13_gram4_leftRows.map Grid.ofRows
private theorem box10672_13_gram4_left_eq : splitChild? row10672Orientation.signs box10672_13_gram4_run0 0 0 1 8 (181183322048258) false = box10672_13_gram4_left := by decide +kernel

private def box10672_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram4_run0 0 0 1 8 (181183322048258) true).map Grid.toRows)
private def box10672_13_gram4_right : Option (Grid 12) := box10672_13_gram4_rightRows.map Grid.ofRows
private theorem box10672_13_gram4_right_eq : splitChild? row10672Orientation.signs box10672_13_gram4_run0 0 0 1 8 (181183322048258) true = box10672_13_gram4_right := by decide +kernel

private def box10672_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram4_left.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a3949384908450847193906292a1a791403132a04310a394938440319580431060a88694a08190314031431064a9a8944391a94140319184518360a24381a0818031))).map Grid.toRows)
private def box10672_13_gram5_run0 : Option (Grid 12) := box10672_13_gram5_run0Rows.map Grid.ofRows
private theorem box10672_13_gram5_run0_eq : (box10672_13_gram4_left.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a3949384908450847193906292a1a791403132a04310a394938440319580431060a88694a08190314031431064a9a8944391a94140319184518360a24381a0818031)) = box10672_13_gram5_run0 := by decide +kernel

private def box10672_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram5_run0.bind (run row10672Orientation.signs 17 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a394))).map Grid.toRows)
private def box10672_13_gram5_run32 : Option (Grid 12) := box10672_13_gram5_run32Rows.map Grid.ofRows
private theorem box10672_13_gram5_run32_eq : (box10672_13_gram5_run0.bind (run row10672Orientation.signs 17 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a394)) = box10672_13_gram5_run32 := by decide +kernel

private theorem box10672_13_gram5_run : box10672_13_gram4_left.bind (run row10672Orientation.signs 49 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a3949384908450847193906292a1a791403132a04310a394938440319580431060a88694a08190314031431064a9a8944391a94140319184518360a24381a0818031) = box10672_13_gram5_run32 :=
  run_from_eq row10672Orientation.signs 32 17 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a3949384908450847193906292a1a791403132a04310a394938440319580431060a88694a08190314031431064a9a8944391a94140319184518360a24381a0818031 box10672_13_gram5_run0_eq (box10672_13_gram5_run32_eq)

def box10672_13_gram5 : Tree 12 := .close 49 0x705275a17591a5805198a894a09480947193906272a1a971923132a095402130a3949384908450847193906292a1a791403132a04310a394938440319580431060a88694a08190314031431064a9a8944391a94140319184518360a24381a0818031
private theorem box10672_13_gram5_checked : box10672_13_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram5_run (by decide +kernel)

private def box10672_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram4_right.bind (run row10672Orientation.signs 4 0xa7914391a9719184))).map Grid.toRows)
private def box10672_13_gram6_run0 : Option (Grid 12) := box10672_13_gram6_run0Rows.map Grid.ofRows
private theorem box10672_13_gram6_run0_eq : (box10672_13_gram4_right.bind (run row10672Orientation.signs 4 0xa7914391a9719184)) = box10672_13_gram6_run0 := by decide +kernel

private theorem box10672_13_gram6_run : box10672_13_gram4_right.bind (run row10672Orientation.signs 4 0xa7914391a9719184) = box10672_13_gram6_run0 :=
  box10672_13_gram6_run0_eq

private def box10672_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram6_run0 0 0 1 10 (53843290103756) false).map Grid.toRows)
private def box10672_13_gram6_left : Option (Grid 12) := box10672_13_gram6_leftRows.map Grid.ofRows
private theorem box10672_13_gram6_left_eq : splitChild? row10672Orientation.signs box10672_13_gram6_run0 0 0 1 10 (53843290103756) false = box10672_13_gram6_left := by decide +kernel

private def box10672_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram6_run0 0 0 1 10 (53843290103756) true).map Grid.toRows)
private def box10672_13_gram6_right : Option (Grid 12) := box10672_13_gram6_rightRows.map Grid.ofRows
private theorem box10672_13_gram6_right_eq : splitChild? row10672Orientation.signs box10672_13_gram6_run0 0 0 1 10 (53843290103756) true = box10672_13_gram6_right := by decide +kernel

private def box10672_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram6_left.bind (run row10672Orientation.signs 7 0x3120217672a161a9619761a4a971))).map Grid.toRows)
private def box10672_13_gram7_run0 : Option (Grid 12) := box10672_13_gram7_run0Rows.map Grid.ofRows
private theorem box10672_13_gram7_run0_eq : (box10672_13_gram6_left.bind (run row10672Orientation.signs 7 0x3120217672a161a9619761a4a971)) = box10672_13_gram7_run0 := by decide +kernel

private theorem box10672_13_gram7_run : box10672_13_gram6_left.bind (run row10672Orientation.signs 7 0x3120217672a161a9619761a4a971) = box10672_13_gram7_run0 :=
  box10672_13_gram7_run0_eq

def box10672_13_gram7 : Tree 12 := .close 7 0x3120217672a161a9619761a4a971
private theorem box10672_13_gram7_checked : box10672_13_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram7_run (by decide +kernel)

private def box10672_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram6_right.bind (run row10672Orientation.signs 10 0x61a787a1a791a39161a961a4a894a971a941a041))).map Grid.toRows)
private def box10672_13_gram8_run0 : Option (Grid 12) := box10672_13_gram8_run0Rows.map Grid.ofRows
private theorem box10672_13_gram8_run0_eq : (box10672_13_gram6_right.bind (run row10672Orientation.signs 10 0x61a787a1a791a39161a961a4a894a971a941a041)) = box10672_13_gram8_run0 := by decide +kernel

private theorem box10672_13_gram8_run : box10672_13_gram6_right.bind (run row10672Orientation.signs 10 0x61a787a1a791a39161a961a4a894a971a941a041) = box10672_13_gram8_run0 :=
  box10672_13_gram8_run0_eq

private def box10672_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram8_run0 0 0 1 8 (195071653941915) false).map Grid.toRows)
private def box10672_13_gram8_left : Option (Grid 12) := box10672_13_gram8_leftRows.map Grid.ofRows
private theorem box10672_13_gram8_left_eq : splitChild? row10672Orientation.signs box10672_13_gram8_run0 0 0 1 8 (195071653941915) false = box10672_13_gram8_left := by decide +kernel

private def box10672_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram8_run0 0 0 1 8 (195071653941915) true).map Grid.toRows)
private def box10672_13_gram8_right : Option (Grid 12) := box10672_13_gram8_rightRows.map Grid.ofRows
private theorem box10672_13_gram8_right_eq : splitChild? row10672Orientation.signs box10672_13_gram8_run0 0 0 1 8 (195071653941915) true = box10672_13_gram8_right := by decide +kernel

private def box10672_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram8_left.bind (run row10672Orientation.signs 10 0x90629231903132a060a891849381a08186718031))).map Grid.toRows)
private def box10672_13_gram9_run0 : Option (Grid 12) := box10672_13_gram9_run0Rows.map Grid.ofRows
private theorem box10672_13_gram9_run0_eq : (box10672_13_gram8_left.bind (run row10672Orientation.signs 10 0x90629231903132a060a891849381a08186718031)) = box10672_13_gram9_run0 := by decide +kernel

private theorem box10672_13_gram9_run : box10672_13_gram8_left.bind (run row10672Orientation.signs 10 0x90629231903132a060a891849381a08186718031) = box10672_13_gram9_run0 :=
  box10672_13_gram9_run0_eq

def box10672_13_gram9 : Tree 12 := .close 10 0x90629231903132a060a891849381a08186718031
private theorem box10672_13_gram9_checked : box10672_13_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram9_run (by decide +kernel)

private def box10672_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram8_right.bind (run row10672Orientation.signs 21 0x90a6a096a0949084906292a1a971a9414031215060a8519891845084718387a187914381a08186718031))).map Grid.toRows)
private def box10672_13_gram10_run0 : Option (Grid 12) := box10672_13_gram10_run0Rows.map Grid.ofRows
private theorem box10672_13_gram10_run0_eq : (box10672_13_gram8_right.bind (run row10672Orientation.signs 21 0x90a6a096a0949084906292a1a971a9414031215060a8519891845084718387a187914381a08186718031)) = box10672_13_gram10_run0 := by decide +kernel

private theorem box10672_13_gram10_run : box10672_13_gram8_right.bind (run row10672Orientation.signs 21 0x90a6a096a0949084906292a1a971a9414031215060a8519891845084718387a187914381a08186718031) = box10672_13_gram10_run0 :=
  box10672_13_gram10_run0_eq

def box10672_13_gram10 : Tree 12 := .close 21 0x90a6a096a0949084906292a1a971a9414031215060a8519891845084718387a187914381a08186718031
private theorem box10672_13_gram10_checked : box10672_13_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram10_run (by decide +kernel)

def box10672_13_gram8 : Tree 12 := .split 10 0x61a787a1a791a39161a961a4a894a971a941a041 1 8 (195071653941915) box10672_13_gram9 box10672_13_gram10
private theorem box10672_13_gram8_checked : box10672_13_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram8_run box10672_13_gram8_left_eq box10672_13_gram8_right_eq box10672_13_gram9_checked box10672_13_gram10_checked

def box10672_13_gram6 : Tree 12 := .split 4 0xa7914391a9719184 1 10 (53843290103756) box10672_13_gram7 box10672_13_gram8
private theorem box10672_13_gram6_checked : box10672_13_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram6_run box10672_13_gram6_left_eq box10672_13_gram6_right_eq box10672_13_gram7_checked box10672_13_gram8_checked

def box10672_13_gram4 : Tree 12 := .split 2 0xa341a041 1 8 (181183322048258) box10672_13_gram5 box10672_13_gram6
private theorem box10672_13_gram4_checked : box10672_13_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_13_gram4_run box10672_13_gram4_left_eq box10672_13_gram4_right_eq box10672_13_gram5_checked box10672_13_gram6_checked

private def box10672_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram3_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_13_gram11_run0 : Option (Grid 12) := box10672_13_gram11_run0Rows.map Grid.ofRows
private theorem box10672_13_gram11_run0_eq : (box10672_13_gram3_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_13_gram11_run0 := by decide +kernel

private theorem box10672_13_gram11_run : box10672_13_gram3_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_13_gram11_run0 :=
  box10672_13_gram11_run0_eq

private def box10672_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram11_run0 0 0 1 8 (181183322048258) false).map Grid.toRows)
private def box10672_13_gram11_left : Option (Grid 12) := box10672_13_gram11_leftRows.map Grid.ofRows
private theorem box10672_13_gram11_left_eq : splitChild? row10672Orientation.signs box10672_13_gram11_run0 0 0 1 8 (181183322048258) false = box10672_13_gram11_left := by decide +kernel

private def box10672_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram11_run0 0 0 1 8 (181183322048258) true).map Grid.toRows)
private def box10672_13_gram11_right : Option (Grid 12) := box10672_13_gram11_rightRows.map Grid.ofRows
private theorem box10672_13_gram11_right_eq : splitChild? row10672Orientation.signs box10672_13_gram11_run0 0 0 1 8 (181183322048258) true = box10672_13_gram11_right := by decide +kernel

private def box10672_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram11_left.bind (run row10672Orientation.signs 32 0xa79474937193a97142a06497a79493847493749140314310938471934031431093844031743043104031431070934391a94190314031918474834381a0818031))).map Grid.toRows)
private def box10672_13_gram12_run0 : Option (Grid 12) := box10672_13_gram12_run0Rows.map Grid.ofRows
private theorem box10672_13_gram12_run0_eq : (box10672_13_gram11_left.bind (run row10672Orientation.signs 32 0xa79474937193a97142a06497a79493847493749140314310938471934031431093844031743043104031431070934391a94190314031918474834381a0818031)) = box10672_13_gram12_run0 := by decide +kernel

private theorem box10672_13_gram12_run : box10672_13_gram11_left.bind (run row10672Orientation.signs 32 0xa79474937193a97142a06497a79493847493749140314310938471934031431093844031743043104031431070934391a94190314031918474834381a0818031) = box10672_13_gram12_run0 :=
  box10672_13_gram12_run0_eq

private def box10672_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram12_run0 0 0 1 10 (98162346027132) false).map Grid.toRows)
private def box10672_13_gram12_left : Option (Grid 12) := box10672_13_gram12_leftRows.map Grid.ofRows
private theorem box10672_13_gram12_left_eq : splitChild? row10672Orientation.signs box10672_13_gram12_run0 0 0 1 10 (98162346027132) false = box10672_13_gram12_left := by decide +kernel

private def box10672_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram12_run0 0 0 1 10 (98162346027132) true).map Grid.toRows)
private def box10672_13_gram12_right : Option (Grid 12) := box10672_13_gram12_rightRows.map Grid.ofRows
private theorem box10672_13_gram12_right_eq : splitChild? row10672Orientation.signs box10672_13_gram12_run0 0 0 1 10 (98162346027132) true = box10672_13_gram12_right := by decide +kernel

private def box10672_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram12_left.bind (run row10672Orientation.signs 13 0x90629231903132a0214060a8a8948694a391a081a971a941a341))).map Grid.toRows)
private def box10672_13_gram13_run0 : Option (Grid 12) := box10672_13_gram13_run0Rows.map Grid.ofRows
private theorem box10672_13_gram13_run0_eq : (box10672_13_gram12_left.bind (run row10672Orientation.signs 13 0x90629231903132a0214060a8a8948694a391a081a971a941a341)) = box10672_13_gram13_run0 := by decide +kernel

private theorem box10672_13_gram13_run : box10672_13_gram12_left.bind (run row10672Orientation.signs 13 0x90629231903132a0214060a8a8948694a391a081a971a941a341) = box10672_13_gram13_run0 :=
  box10672_13_gram13_run0_eq

def box10672_13_gram13 : Tree 12 := .close 13 0x90629231903132a0214060a8a8948694a391a081a971a941a341
private theorem box10672_13_gram13_checked : box10672_13_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram13_run (by decide +kernel)

private def box10672_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram12_right.bind (run row10672Orientation.signs 20 0x90629231903132a021a021a9a39797a6a29660a4938492a1a791a971a941a341a041403121404310))).map Grid.toRows)
private def box10672_13_gram14_run0 : Option (Grid 12) := box10672_13_gram14_run0Rows.map Grid.ofRows
private theorem box10672_13_gram14_run0_eq : (box10672_13_gram12_right.bind (run row10672Orientation.signs 20 0x90629231903132a021a021a9a39797a6a29660a4938492a1a791a971a941a341a041403121404310)) = box10672_13_gram14_run0 := by decide +kernel

private theorem box10672_13_gram14_run : box10672_13_gram12_right.bind (run row10672Orientation.signs 20 0x90629231903132a021a021a9a39797a6a29660a4938492a1a791a971a941a341a041403121404310) = box10672_13_gram14_run0 :=
  box10672_13_gram14_run0_eq

def box10672_13_gram14 : Tree 12 := .close 20 0x90629231903132a021a021a9a39797a6a29660a4938492a1a791a971a941a341a041403121404310
private theorem box10672_13_gram14_checked : box10672_13_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram14_run (by decide +kernel)

def box10672_13_gram12 : Tree 12 := .split 32 0xa79474937193a97142a06497a79493847493749140314310938471934031431093844031743043104031431070934391a94190314031918474834381a0818031 1 10 (98162346027132) box10672_13_gram13 box10672_13_gram14
private theorem box10672_13_gram12_checked : box10672_13_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box10672_13_gram12_run box10672_13_gram12_left_eq box10672_13_gram12_right_eq box10672_13_gram13_checked box10672_13_gram14_checked

private def box10672_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram11_right.bind (run row10672Orientation.signs 10 0xa081a0414031a7914391a9419031918443818031))).map Grid.toRows)
private def box10672_13_gram15_run0 : Option (Grid 12) := box10672_13_gram15_run0Rows.map Grid.ofRows
private theorem box10672_13_gram15_run0_eq : (box10672_13_gram11_right.bind (run row10672Orientation.signs 10 0xa081a0414031a7914391a9419031918443818031)) = box10672_13_gram15_run0 := by decide +kernel

private theorem box10672_13_gram15_run : box10672_13_gram11_right.bind (run row10672Orientation.signs 10 0xa081a0414031a7914391a9419031918443818031) = box10672_13_gram15_run0 :=
  box10672_13_gram15_run0_eq

private def box10672_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram15_run0 0 0 1 10 (98162346027132) false).map Grid.toRows)
private def box10672_13_gram15_left : Option (Grid 12) := box10672_13_gram15_leftRows.map Grid.ofRows
private theorem box10672_13_gram15_left_eq : splitChild? row10672Orientation.signs box10672_13_gram15_run0 0 0 1 10 (98162346027132) false = box10672_13_gram15_left := by decide +kernel

private def box10672_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram15_run0 0 0 1 10 (98162346027132) true).map Grid.toRows)
private def box10672_13_gram15_right : Option (Grid 12) := box10672_13_gram15_rightRows.map Grid.ofRows
private theorem box10672_13_gram15_right_eq : splitChild? row10672Orientation.signs box10672_13_gram15_run0 0 0 1 10 (98162346027132) true = box10672_13_gram15_right := by decide +kernel

private def box10672_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram15_left.bind (run row10672Orientation.signs 32 0x932121a0321021a9a296a09691a4a09460849062a97192312130321086a921a964a860a8649897a6a296a8948694719392a1a791a9712130321064a921a964a897a6a296a894719397a192a1a791a081a971a941))).map Grid.toRows)
private def box10672_13_gram16_run0 : Option (Grid 12) := box10672_13_gram16_run0Rows.map Grid.ofRows
private theorem box10672_13_gram16_run0_eq : (box10672_13_gram15_left.bind (run row10672Orientation.signs 32 0x932121a0321021a9a296a09691a4a09460849062a97192312130321086a921a964a860a8649897a6a296a8948694719392a1a791a9712130321064a921a964a897a6a296a894719397a192a1a791a081a971a941)) = box10672_13_gram16_run0 := by decide +kernel

private def box10672_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram16_run0.bind (run row10672Orientation.signs 10 0x932121a0321021a9a296a09691a4a09460849062))).map Grid.toRows)
private def box10672_13_gram16_run32 : Option (Grid 12) := box10672_13_gram16_run32Rows.map Grid.ofRows
private theorem box10672_13_gram16_run32_eq : (box10672_13_gram16_run0.bind (run row10672Orientation.signs 10 0x932121a0321021a9a296a09691a4a09460849062)) = box10672_13_gram16_run32 := by decide +kernel

private theorem box10672_13_gram16_run : box10672_13_gram15_left.bind (run row10672Orientation.signs 42 0x932121a0321021a9a296a09691a4a09460849062a97192312130321086a921a964a860a8649897a6a296a8948694719392a1a791a9712130321064a921a964a897a6a296a894719397a192a1a791a081a971a941) = box10672_13_gram16_run32 :=
  run_from_eq row10672Orientation.signs 32 10 0x932121a0321021a9a296a09691a4a09460849062a97192312130321086a921a964a860a8649897a6a296a8948694719392a1a791a9712130321064a921a964a897a6a296a894719397a192a1a791a081a971a941 box10672_13_gram16_run0_eq (box10672_13_gram16_run32_eq)

def box10672_13_gram16 : Tree 12 := .close 42 0x932121a0321021a9a296a09691a4a09460849062a97192312130321086a921a964a860a8649897a6a296a8948694719392a1a791a9712130321064a921a964a897a6a296a894719397a192a1a791a081a971a941
private theorem box10672_13_gram16_checked : box10672_13_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram16_run (by decide +kernel)

private def box10672_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram15_right.bind (run row10672Orientation.signs 21 0x843043104098809490629231324021a9429660849231321021a96498869492a142a021a064a9a941a041))).map Grid.toRows)
private def box10672_13_gram17_run0 : Option (Grid 12) := box10672_13_gram17_run0Rows.map Grid.ofRows
private theorem box10672_13_gram17_run0_eq : (box10672_13_gram15_right.bind (run row10672Orientation.signs 21 0x843043104098809490629231324021a9429660849231321021a96498869492a142a021a064a9a941a041)) = box10672_13_gram17_run0 := by decide +kernel

private theorem box10672_13_gram17_run : box10672_13_gram15_right.bind (run row10672Orientation.signs 21 0x843043104098809490629231324021a9429660849231321021a96498869492a142a021a064a9a941a041) = box10672_13_gram17_run0 :=
  box10672_13_gram17_run0_eq

def box10672_13_gram17 : Tree 12 := .close 21 0x843043104098809490629231324021a9429660849231321021a96498869492a142a021a064a9a941a041
private theorem box10672_13_gram17_checked : box10672_13_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram17_run (by decide +kernel)

def box10672_13_gram15 : Tree 12 := .split 10 0xa081a0414031a7914391a9419031918443818031 1 10 (98162346027132) box10672_13_gram16 box10672_13_gram17
private theorem box10672_13_gram15_checked : box10672_13_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram15_run box10672_13_gram15_left_eq box10672_13_gram15_right_eq box10672_13_gram16_checked box10672_13_gram17_checked

def box10672_13_gram11 : Tree 12 := .split 1 0xa041 1 8 (181183322048258) box10672_13_gram12 box10672_13_gram15
private theorem box10672_13_gram11_checked : box10672_13_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram11_run box10672_13_gram11_left_eq box10672_13_gram11_right_eq box10672_13_gram12_checked box10672_13_gram15_checked

def box10672_13_gram3 : Tree 12 := .split 0 0x0 1 10 (76002818065444) box10672_13_gram4 box10672_13_gram11
private theorem box10672_13_gram3_checked : box10672_13_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram3_run box10672_13_gram3_left_eq box10672_13_gram3_right_eq box10672_13_gram4_checked box10672_13_gram11_checked

def box10672_13_gram1 : Tree 12 := .split 5 0x81434310403143104031 1 8 (153406658260944) box10672_13_gram2 box10672_13_gram3
private theorem box10672_13_gram1_checked : box10672_13_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_13_gram1_run box10672_13_gram1_left_eq box10672_13_gram1_right_eq box10672_13_gram2_checked box10672_13_gram3_checked

private def box10672_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_13_gram18_run0 : Option (Grid 12) := box10672_13_gram18_run0Rows.map Grid.ofRows
private theorem box10672_13_gram18_run0_eq : (box10672_13_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_13_gram18_run0 := by decide +kernel

private theorem box10672_13_gram18_run : box10672_13_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_13_gram18_run0 :=
  box10672_13_gram18_run0_eq

private def box10672_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram18_run0 0 0 1 8 (153406658260944) false).map Grid.toRows)
private def box10672_13_gram18_left : Option (Grid 12) := box10672_13_gram18_leftRows.map Grid.ofRows
private theorem box10672_13_gram18_left_eq : splitChild? row10672Orientation.signs box10672_13_gram18_run0 0 0 1 8 (153406658260944) false = box10672_13_gram18_left := by decide +kernel

private def box10672_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram18_run0 0 0 1 8 (153406658260944) true).map Grid.toRows)
private def box10672_13_gram18_right : Option (Grid 12) := box10672_13_gram18_rightRows.map Grid.ofRows
private theorem box10672_13_gram18_right_eq : splitChild? row10672Orientation.signs box10672_13_gram18_run0 0 0 1 8 (153406658260944) true = box10672_13_gram18_right := by decide +kernel

private def box10672_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_13_gram19_run0 : Option (Grid 12) := box10672_13_gram19_run0Rows.map Grid.ofRows
private theorem box10672_13_gram19_run0_eq : (box10672_13_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_13_gram19_run0 := by decide +kernel

private theorem box10672_13_gram19_run : box10672_13_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_13_gram19_run0 :=
  box10672_13_gram19_run0_eq

def box10672_13_gram19 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_13_gram19_checked : box10672_13_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram19_run (by decide +kernel)

private theorem box10672_13_gram20_run : box10672_13_gram18_right.bind (run row10672Orientation.signs 0 0x0) = box10672_13_gram18_right :=
  run_from_zero row10672Orientation.signs 0 box10672_13_gram18_right

private def box10672_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram18_right 0 0 1 10 (164640929912196) false).map Grid.toRows)
private def box10672_13_gram20_left : Option (Grid 12) := box10672_13_gram20_leftRows.map Grid.ofRows
private theorem box10672_13_gram20_left_eq : splitChild? row10672Orientation.signs box10672_13_gram18_right 0 0 1 10 (164640929912196) false = box10672_13_gram20_left := by decide +kernel

private def box10672_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram18_right 0 0 1 10 (164640929912196) true).map Grid.toRows)
private def box10672_13_gram20_right : Option (Grid 12) := box10672_13_gram20_rightRows.map Grid.ofRows
private theorem box10672_13_gram20_right_eq : splitChild? row10672Orientation.signs box10672_13_gram18_right 0 0 1 10 (164640929912196) true = box10672_13_gram20_right := by decide +kernel

private theorem box10672_13_gram21_run : box10672_13_gram20_left.bind (run row10672Orientation.signs 0 0x0) = box10672_13_gram20_left :=
  run_from_zero row10672Orientation.signs 0 box10672_13_gram20_left

private def box10672_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram20_left 0 0 1 8 (181183322048258) false).map Grid.toRows)
private def box10672_13_gram21_left : Option (Grid 12) := box10672_13_gram21_leftRows.map Grid.ofRows
private theorem box10672_13_gram21_left_eq : splitChild? row10672Orientation.signs box10672_13_gram20_left 0 0 1 8 (181183322048258) false = box10672_13_gram21_left := by decide +kernel

private def box10672_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram20_left 0 0 1 8 (181183322048258) true).map Grid.toRows)
private def box10672_13_gram21_right : Option (Grid 12) := box10672_13_gram21_rightRows.map Grid.ofRows
private theorem box10672_13_gram21_right_eq : splitChild? row10672Orientation.signs box10672_13_gram20_left 0 0 1 8 (181183322048258) true = box10672_13_gram21_right := by decide +kernel

private def box10672_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram21_left.bind (run row10672Orientation.signs 32 0x605465926092509292313240429664a5a540321064988694509292312140321064a593849031403142a09580a5402140431090845084403142a04310403143104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_13_gram22_run0 : Option (Grid 12) := box10672_13_gram22_run0Rows.map Grid.ofRows
private theorem box10672_13_gram22_run0_eq : (box10672_13_gram21_left.bind (run row10672Orientation.signs 32 0x605465926092509292313240429664a5a540321064988694509292312140321064a593849031403142a09580a5402140431090845084403142a04310403143104391a081a0414031918443818031)) = box10672_13_gram22_run0 := by decide +kernel

private def box10672_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram22_run0.bind (run row10672Orientation.signs 7 0x6054659260925092923132404296))).map Grid.toRows)
private def box10672_13_gram22_run32 : Option (Grid 12) := box10672_13_gram22_run32Rows.map Grid.ofRows
private theorem box10672_13_gram22_run32_eq : (box10672_13_gram22_run0.bind (run row10672Orientation.signs 7 0x6054659260925092923132404296)) = box10672_13_gram22_run32 := by decide +kernel

private theorem box10672_13_gram22_run : box10672_13_gram21_left.bind (run row10672Orientation.signs 39 0x605465926092509292313240429664a5a540321064988694509292312140321064a593849031403142a09580a5402140431090845084403142a04310403143104391a081a0414031918443818031) = box10672_13_gram22_run32 :=
  run_from_eq row10672Orientation.signs 32 7 0x605465926092509292313240429664a5a540321064988694509292312140321064a593849031403142a09580a5402140431090845084403142a04310403143104391a081a0414031918443818031 box10672_13_gram22_run0_eq (box10672_13_gram22_run32_eq)

def box10672_13_gram22 : Tree 12 := .close 39 0x605465926092509292313240429664a5a540321064988694509292312140321064a593849031403142a09580a5402140431090845084403142a04310403143104391a081a0414031918443818031
private theorem box10672_13_gram22_checked : box10672_13_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram22_run (by decide +kernel)

private def box10672_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram21_right.bind (run row10672Orientation.signs 4 0x9031403191844381))).map Grid.toRows)
private def box10672_13_gram23_run0 : Option (Grid 12) := box10672_13_gram23_run0Rows.map Grid.ofRows
private theorem box10672_13_gram23_run0_eq : (box10672_13_gram21_right.bind (run row10672Orientation.signs 4 0x9031403191844381)) = box10672_13_gram23_run0 := by decide +kernel

private theorem box10672_13_gram23_run : box10672_13_gram21_right.bind (run row10672Orientation.signs 4 0x9031403191844381) = box10672_13_gram23_run0 :=
  box10672_13_gram23_run0_eq

private def box10672_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram23_run0 0 0 1 10 (142481401950508) false).map Grid.toRows)
private def box10672_13_gram23_left : Option (Grid 12) := box10672_13_gram23_leftRows.map Grid.ofRows
private theorem box10672_13_gram23_left_eq : splitChild? row10672Orientation.signs box10672_13_gram23_run0 0 0 1 10 (142481401950508) false = box10672_13_gram23_left := by decide +kernel

private def box10672_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram23_run0 0 0 1 10 (142481401950508) true).map Grid.toRows)
private def box10672_13_gram23_right : Option (Grid 12) := box10672_13_gram23_rightRows.map Grid.ofRows
private theorem box10672_13_gram23_right_eq : splitChild? row10672Orientation.signs box10672_13_gram23_run0 0 0 1 10 (142481401950508) true = box10672_13_gram23_right := by decide +kernel

private def box10672_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram23_left.bind (run row10672Orientation.signs 19 0x90a2a042923142a021a032404296a092923142a021a0321064a921a992a3a083a391a941a041))).map Grid.toRows)
private def box10672_13_gram24_run0 : Option (Grid 12) := box10672_13_gram24_run0Rows.map Grid.ofRows
private theorem box10672_13_gram24_run0_eq : (box10672_13_gram23_left.bind (run row10672Orientation.signs 19 0x90a2a042923142a021a032404296a092923142a021a0321064a921a992a3a083a391a941a041)) = box10672_13_gram24_run0 := by decide +kernel

private theorem box10672_13_gram24_run : box10672_13_gram23_left.bind (run row10672Orientation.signs 19 0x90a2a042923142a021a032404296a092923142a021a0321064a921a992a3a083a391a941a041) = box10672_13_gram24_run0 :=
  box10672_13_gram24_run0_eq

def box10672_13_gram24 : Tree 12 := .close 19 0x90a2a042923142a021a032404296a092923142a021a0321064a921a992a3a083a391a941a041
private theorem box10672_13_gram24_checked : box10672_13_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram24_run (by decide +kernel)

private def box10672_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box10672_13_gram25_run0 : Option (Grid 12) := box10672_13_gram25_run0Rows.map Grid.ofRows
private theorem box10672_13_gram25_run0_eq : (box10672_13_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041)) = box10672_13_gram25_run0 := by decide +kernel

private theorem box10672_13_gram25_run : box10672_13_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041) = box10672_13_gram25_run0 :=
  box10672_13_gram25_run0_eq

private def box10672_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram25_run0 0 0 1 8 (195071653941915) false).map Grid.toRows)
private def box10672_13_gram25_left : Option (Grid 12) := box10672_13_gram25_leftRows.map Grid.ofRows
private theorem box10672_13_gram25_left_eq : splitChild? row10672Orientation.signs box10672_13_gram25_run0 0 0 1 8 (195071653941915) false = box10672_13_gram25_left := by decide +kernel

private def box10672_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram25_run0 0 0 1 8 (195071653941915) true).map Grid.toRows)
private def box10672_13_gram25_right : Option (Grid 12) := box10672_13_gram25_rightRows.map Grid.ofRows
private theorem box10672_13_gram25_right_eq : splitChild? row10672Orientation.signs box10672_13_gram25_run0 0 0 1 8 (195071653941915) true = box10672_13_gram25_right := by decide +kernel

private def box10672_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031))).map Grid.toRows)
private def box10672_13_gram26_run0 : Option (Grid 12) := box10672_13_gram26_run0Rows.map Grid.ofRows
private theorem box10672_13_gram26_run0_eq : (box10672_13_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031)) = box10672_13_gram26_run0 := by decide +kernel

private theorem box10672_13_gram26_run : box10672_13_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031) = box10672_13_gram26_run0 :=
  box10672_13_gram26_run0_eq

def box10672_13_gram26 : Tree 12 := .close 12 0x321032a921a992a3a3919381a94121a09184a981a0818031
private theorem box10672_13_gram26_checked : box10672_13_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram26_run (by decide +kernel)

private def box10672_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram25_right.bind (run row10672Orientation.signs 21 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a081a8418031))).map Grid.toRows)
private def box10672_13_gram27_run0 : Option (Grid 12) := box10672_13_gram27_run0Rows.map Grid.ofRows
private theorem box10672_13_gram27_run0_eq : (box10672_13_gram25_right.bind (run row10672Orientation.signs 21 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a081a8418031)) = box10672_13_gram27_run0 := by decide +kernel

private theorem box10672_13_gram27_run : box10672_13_gram25_right.bind (run row10672Orientation.signs 21 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a081a8418031) = box10672_13_gram27_run0 :=
  box10672_13_gram27_run0_eq

def box10672_13_gram27 : Tree 12 := .close 21 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a081a8418031
private theorem box10672_13_gram27_checked : box10672_13_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram27_run (by decide +kernel)

def box10672_13_gram25 : Tree 12 := .split 2 0xa341a041 1 8 (195071653941915) box10672_13_gram26 box10672_13_gram27
private theorem box10672_13_gram25_checked : box10672_13_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram25_run box10672_13_gram25_left_eq box10672_13_gram25_right_eq box10672_13_gram26_checked box10672_13_gram27_checked

def box10672_13_gram23 : Tree 12 := .split 4 0x9031403191844381 1 10 (142481401950508) box10672_13_gram24 box10672_13_gram25
private theorem box10672_13_gram23_checked : box10672_13_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram23_run box10672_13_gram23_left_eq box10672_13_gram23_right_eq box10672_13_gram24_checked box10672_13_gram25_checked

def box10672_13_gram21 : Tree 12 := .split 0 0x0 1 8 (181183322048258) box10672_13_gram22 box10672_13_gram23
private theorem box10672_13_gram21_checked : box10672_13_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box10672_13_gram21_run box10672_13_gram21_left_eq box10672_13_gram21_right_eq box10672_13_gram22_checked box10672_13_gram23_checked

private def box10672_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram20_right.bind (run row10672Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box10672_13_gram28_run0 : Option (Grid 12) := box10672_13_gram28_run0Rows.map Grid.ofRows
private theorem box10672_13_gram28_run0_eq : (box10672_13_gram20_right.bind (run row10672Orientation.signs 1 0x51a4)) = box10672_13_gram28_run0 := by decide +kernel

private theorem box10672_13_gram28_run : box10672_13_gram20_right.bind (run row10672Orientation.signs 1 0x51a4) = box10672_13_gram28_run0 :=
  box10672_13_gram28_run0_eq

private def box10672_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram28_run0 0 0 1 8 (181183322048258) false).map Grid.toRows)
private def box10672_13_gram28_left : Option (Grid 12) := box10672_13_gram28_leftRows.map Grid.ofRows
private theorem box10672_13_gram28_left_eq : splitChild? row10672Orientation.signs box10672_13_gram28_run0 0 0 1 8 (181183322048258) false = box10672_13_gram28_left := by decide +kernel

private def box10672_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram28_run0 0 0 1 8 (181183322048258) true).map Grid.toRows)
private def box10672_13_gram28_right : Option (Grid 12) := box10672_13_gram28_rightRows.map Grid.ofRows
private theorem box10672_13_gram28_right_eq : splitChild? row10672Orientation.signs box10672_13_gram28_run0 0 0 1 8 (181183322048258) true = box10672_13_gram28_right := by decide +kernel

private def box10672_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram28_left.bind (run row10672Orientation.signs 30 0x705275917291927172512130321072a932a9938492a37193a9437591a391a34121a0a980431093849084403143104391a04140315198918443818031))).map Grid.toRows)
private def box10672_13_gram29_run0 : Option (Grid 12) := box10672_13_gram29_run0Rows.map Grid.ofRows
private theorem box10672_13_gram29_run0_eq : (box10672_13_gram28_left.bind (run row10672Orientation.signs 30 0x705275917291927172512130321072a932a9938492a37193a9437591a391a34121a0a980431093849084403143104391a04140315198918443818031)) = box10672_13_gram29_run0 := by decide +kernel

private theorem box10672_13_gram29_run : box10672_13_gram28_left.bind (run row10672Orientation.signs 30 0x705275917291927172512130321072a932a9938492a37193a9437591a391a34121a0a980431093849084403143104391a04140315198918443818031) = box10672_13_gram29_run0 :=
  box10672_13_gram29_run0_eq

def box10672_13_gram29 : Tree 12 := .close 30 0x705275917291927172512130321072a932a9938492a37193a9437591a391a34121a0a980431093849084403143104391a04140315198918443818031
private theorem box10672_13_gram29_checked : box10672_13_gram29.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram29_run (by decide +kernel)

private def box10672_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram28_right.bind (run row10672Orientation.signs 2 0x91844381))).map Grid.toRows)
private def box10672_13_gram30_run0 : Option (Grid 12) := box10672_13_gram30_run0Rows.map Grid.ofRows
private theorem box10672_13_gram30_run0_eq : (box10672_13_gram28_right.bind (run row10672Orientation.signs 2 0x91844381)) = box10672_13_gram30_run0 := by decide +kernel

private theorem box10672_13_gram30_run : box10672_13_gram28_right.bind (run row10672Orientation.signs 2 0x91844381) = box10672_13_gram30_run0 :=
  box10672_13_gram30_run0_eq

private def box10672_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram30_run0 0 0 1 10 (186800457873884) false).map Grid.toRows)
private def box10672_13_gram30_left : Option (Grid 12) := box10672_13_gram30_leftRows.map Grid.ofRows
private theorem box10672_13_gram30_left_eq : splitChild? row10672Orientation.signs box10672_13_gram30_run0 0 0 1 10 (186800457873884) false = box10672_13_gram30_left := by decide +kernel

private def box10672_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram30_run0 0 0 1 10 (186800457873884) true).map Grid.toRows)
private def box10672_13_gram30_right : Option (Grid 12) := box10672_13_gram30_rightRows.map Grid.ofRows
private theorem box10672_13_gram30_right_eq : splitChild? row10672Orientation.signs box10672_13_gram30_run0 0 0 1 10 (186800457873884) true = box10672_13_gram30_right := by decide +kernel

private theorem box10672_13_gram31_run : box10672_13_gram30_left.bind (run row10672Orientation.signs 0 0x0) = box10672_13_gram30_left :=
  run_from_zero row10672Orientation.signs 0 box10672_13_gram30_left

private def box10672_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram30_left 0 0 1 8 (195071653941915) false).map Grid.toRows)
private def box10672_13_gram31_left : Option (Grid 12) := box10672_13_gram31_leftRows.map Grid.ofRows
private theorem box10672_13_gram31_left_eq : splitChild? row10672Orientation.signs box10672_13_gram30_left 0 0 1 8 (195071653941915) false = box10672_13_gram31_left := by decide +kernel

private def box10672_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_13_gram30_left 0 0 1 8 (195071653941915) true).map Grid.toRows)
private def box10672_13_gram31_right : Option (Grid 12) := box10672_13_gram31_rightRows.map Grid.ofRows
private theorem box10672_13_gram31_right_eq : splitChild? row10672Orientation.signs box10672_13_gram30_left 0 0 1 8 (195071653941915) true = box10672_13_gram31_right := by decide +kernel

private def box10672_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram31_left.bind (run row10672Orientation.signs 15 0x7052759172919271213032a9519891847193a943a391a98193814381a841))).map Grid.toRows)
private def box10672_13_gram32_run0 : Option (Grid 12) := box10672_13_gram32_run0Rows.map Grid.ofRows
private theorem box10672_13_gram32_run0_eq : (box10672_13_gram31_left.bind (run row10672Orientation.signs 15 0x7052759172919271213032a9519891847193a943a391a98193814381a841)) = box10672_13_gram32_run0 := by decide +kernel

private theorem box10672_13_gram32_run : box10672_13_gram31_left.bind (run row10672Orientation.signs 15 0x7052759172919271213032a9519891847193a943a391a98193814381a841) = box10672_13_gram32_run0 :=
  box10672_13_gram32_run0_eq

def box10672_13_gram32 : Tree 12 := .close 15 0x7052759172919271213032a9519891847193a943a391a98193814381a841
private theorem box10672_13_gram32_checked : box10672_13_gram32.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box10672_13_gram32_run (by decide +kernel)

private def box10672_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram31_right.bind (run row10672Orientation.signs 14 0x70527591729192717251213072a932a951989184a943a391a9814381))).map Grid.toRows)
private def box10672_13_gram33_run0 : Option (Grid 12) := box10672_13_gram33_run0Rows.map Grid.ofRows
private theorem box10672_13_gram33_run0_eq : (box10672_13_gram31_right.bind (run row10672Orientation.signs 14 0x70527591729192717251213072a932a951989184a943a391a9814381)) = box10672_13_gram33_run0 := by decide +kernel

private theorem box10672_13_gram33_run : box10672_13_gram31_right.bind (run row10672Orientation.signs 14 0x70527591729192717251213072a932a951989184a943a391a9814381) = box10672_13_gram33_run0 :=
  box10672_13_gram33_run0_eq

def box10672_13_gram33 : Tree 12 := .close 14 0x70527591729192717251213072a932a951989184a943a391a9814381
private theorem box10672_13_gram33_checked : box10672_13_gram33.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram33_run (by decide +kernel)

def box10672_13_gram31 : Tree 12 := .split 0 0x0 1 8 (195071653941915) box10672_13_gram32 box10672_13_gram33
private theorem box10672_13_gram31_checked : box10672_13_gram31.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box10672_13_gram31_run box10672_13_gram31_left_eq box10672_13_gram31_right_eq box10672_13_gram32_checked box10672_13_gram33_checked

private def box10672_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_13_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981))).map Grid.toRows)
private def box10672_13_gram34_run0 : Option (Grid 12) := box10672_13_gram34_run0Rows.map Grid.ofRows
private theorem box10672_13_gram34_run0_eq : (box10672_13_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981)) = box10672_13_gram34_run0 := by decide +kernel

private theorem box10672_13_gram34_run : box10672_13_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981) = box10672_13_gram34_run0 :=
  box10672_13_gram34_run0_eq

def box10672_13_gram34 : Tree 12 := .close 7 0xa8968694a94164a9a943a391a981
private theorem box10672_13_gram34_checked : box10672_13_gram34.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box10672_13_gram34_run (by decide +kernel)

def box10672_13_gram30 : Tree 12 := .split 2 0x91844381 1 10 (186800457873884) box10672_13_gram31 box10672_13_gram34
private theorem box10672_13_gram30_checked : box10672_13_gram30.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram30_run box10672_13_gram30_left_eq box10672_13_gram30_right_eq box10672_13_gram31_checked box10672_13_gram34_checked

def box10672_13_gram28 : Tree 12 := .split 1 0x51a4 1 8 (181183322048258) box10672_13_gram29 box10672_13_gram30
private theorem box10672_13_gram28_checked : box10672_13_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram28_run box10672_13_gram28_left_eq box10672_13_gram28_right_eq box10672_13_gram29_checked box10672_13_gram30_checked

def box10672_13_gram20 : Tree 12 := .split 0 0x0 1 10 (164640929912196) box10672_13_gram21 box10672_13_gram28
private theorem box10672_13_gram20_checked : box10672_13_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram20_run box10672_13_gram20_left_eq box10672_13_gram20_right_eq box10672_13_gram21_checked box10672_13_gram28_checked

def box10672_13_gram18 : Tree 12 := .split 5 0x81434310403143104031 1 8 (153406658260944) box10672_13_gram19 box10672_13_gram20
private theorem box10672_13_gram18_checked : box10672_13_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_13_gram18_run box10672_13_gram18_left_eq box10672_13_gram18_right_eq box10672_13_gram19_checked box10672_13_gram20_checked

def box10672_13_gram0 : Tree 12 := .split 10 0x2130321086942130321064a54391904140312130 1 10 (120321873988820) box10672_13_gram1 box10672_13_gram18
private theorem box10672_13_gram0_checked : box10672_13_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_13_start = true :=
  Tree.checkToFrom_split_eq box10672_13_gram0_run box10672_13_gram0_left_eq box10672_13_gram0_right_eq box10672_13_gram1_checked box10672_13_gram18_checked

def box10672_13 : CoherenceTree 12 := .box box10672_13_gram0

theorem box10672_13_checked : box10672_13.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10672_13_gram0)
    box10672_13_start_eq box10672_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
