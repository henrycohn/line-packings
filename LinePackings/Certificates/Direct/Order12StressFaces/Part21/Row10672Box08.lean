module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10672_8_start : Option (Grid 12) := box10672_8_startRows.map Grid.ofRows
private theorem box10672_8_start_eq : (some (angleStart row10672Pattern row10672Cuts (206743370393976, 207112806300908))) = box10672_8_start := by decide +kernel

private def box10672_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_start.bind (run row10672Orientation.signs 13 0x2130321021303210213032102130321090834391213042103210))).map Grid.toRows)
private def box10672_8_gram0_run0 : Option (Grid 12) := box10672_8_gram0_run0Rows.map Grid.ofRows
private theorem box10672_8_gram0_run0_eq : (box10672_8_start.bind (run row10672Orientation.signs 13 0x2130321021303210213032102130321090834391213042103210)) = box10672_8_gram0_run0 := by decide +kernel

private theorem box10672_8_gram0_run : box10672_8_start.bind (run row10672Orientation.signs 13 0x2130321021303210213032102130321090834391213042103210) = box10672_8_gram0_run0 :=
  box10672_8_gram0_run0_eq

private def box10672_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram0_run0 0 0 1 10 (116833522949415) false).map Grid.toRows)
private def box10672_8_gram0_left : Option (Grid 12) := box10672_8_gram0_leftRows.map Grid.ofRows
private theorem box10672_8_gram0_left_eq : splitChild? row10672Orientation.signs box10672_8_gram0_run0 0 0 1 10 (116833522949415) false = box10672_8_gram0_left := by decide +kernel

private def box10672_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram0_run0 0 0 1 10 (116833522949415) true).map Grid.toRows)
private def box10672_8_gram0_right : Option (Grid 12) := box10672_8_gram0_rightRows.map Grid.ofRows
private theorem box10672_8_gram0_right_eq : splitChild? row10672Orientation.signs box10672_8_gram0_run0 0 0 1 10 (116833522949415) true = box10672_8_gram0_right := by decide +kernel

private def box10672_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031))).map Grid.toRows)
private def box10672_8_gram1_run0 : Option (Grid 12) := box10672_8_gram1_run0Rows.map Grid.ofRows
private theorem box10672_8_gram1_run0_eq : (box10672_8_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031)) = box10672_8_gram1_run0 := by decide +kernel

private theorem box10672_8_gram1_run : box10672_8_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a9414031) = box10672_8_gram1_run0 :=
  box10672_8_gram1_run0_eq

private def box10672_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram1_run0 0 0 1 8 (151120572881435) false).map Grid.toRows)
private def box10672_8_gram1_left : Option (Grid 12) := box10672_8_gram1_leftRows.map Grid.ofRows
private theorem box10672_8_gram1_left_eq : splitChild? row10672Orientation.signs box10672_8_gram1_run0 0 0 1 8 (151120572881435) false = box10672_8_gram1_left := by decide +kernel

private def box10672_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram1_run0 0 0 1 8 (151120572881435) true).map Grid.toRows)
private def box10672_8_gram1_right : Option (Grid 12) := box10672_8_gram1_rightRows.map Grid.ofRows
private theorem box10672_8_gram1_right_eq : splitChild? row10672Orientation.signs box10672_8_gram1_run0 0 0 1 8 (151120572881435) true = box10672_8_gram1_right := by decide +kernel

private def box10672_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_8_gram2_run0 : Option (Grid 12) := box10672_8_gram2_run0Rows.map Grid.ofRows
private theorem box10672_8_gram2_run0_eq : (box10672_8_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_8_gram2_run0 := by decide +kernel

private theorem box10672_8_gram2_run : box10672_8_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_8_gram2_run0 :=
  box10672_8_gram2_run0_eq

def box10672_8_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_8_gram2_checked : box10672_8_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram2_run (by decide +kernel)

private def box10672_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184))).map Grid.toRows)
private def box10672_8_gram3_run0 : Option (Grid 12) := box10672_8_gram3_run0Rows.map Grid.ofRows
private theorem box10672_8_gram3_run0_eq : (box10672_8_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184)) = box10672_8_gram3_run0 := by decide +kernel

private theorem box10672_8_gram3_run : box10672_8_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184) = box10672_8_gram3_run0 :=
  box10672_8_gram3_run0_eq

private def box10672_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram3_run0 0 0 1 10 (71693881273668) false).map Grid.toRows)
private def box10672_8_gram3_left : Option (Grid 12) := box10672_8_gram3_leftRows.map Grid.ofRows
private theorem box10672_8_gram3_left_eq : splitChild? row10672Orientation.signs box10672_8_gram3_run0 0 0 1 10 (71693881273668) false = box10672_8_gram3_left := by decide +kernel

private def box10672_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram3_run0 0 0 1 10 (71693881273668) true).map Grid.toRows)
private def box10672_8_gram3_right : Option (Grid 12) := box10672_8_gram3_rightRows.map Grid.ofRows
private theorem box10672_8_gram3_right_eq : splitChild? row10672Orientation.signs box10672_8_gram3_run0 0 0 1 10 (71693881273668) true = box10672_8_gram3_right := by decide +kernel

private def box10672_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram3_left.bind (run row10672Orientation.signs 10 0xa894a9714310a791a971a0414031431040314310))).map Grid.toRows)
private def box10672_8_gram4_run0 : Option (Grid 12) := box10672_8_gram4_run0Rows.map Grid.ofRows
private theorem box10672_8_gram4_run0_eq : (box10672_8_gram3_left.bind (run row10672Orientation.signs 10 0xa894a9714310a791a971a0414031431040314310)) = box10672_8_gram4_run0 := by decide +kernel

private theorem box10672_8_gram4_run : box10672_8_gram3_left.bind (run row10672Orientation.signs 10 0xa894a9714310a791a971a0414031431040314310) = box10672_8_gram4_run0 :=
  box10672_8_gram4_run0_eq

private def box10672_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram4_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10672_8_gram4_left : Option (Grid 12) := box10672_8_gram4_leftRows.map Grid.ofRows
private theorem box10672_8_gram4_left_eq : splitChild? row10672Orientation.signs box10672_8_gram4_run0 0 0 1 8 (179116689591171) false = box10672_8_gram4_left := by decide +kernel

private def box10672_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram4_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10672_8_gram4_right : Option (Grid 12) := box10672_8_gram4_rightRows.map Grid.ofRows
private theorem box10672_8_gram4_right_eq : splitChild? row10672Orientation.signs box10672_8_gram4_run0 0 0 1 8 (179116689591171) true = box10672_8_gram4_right := by decide +kernel

private def box10672_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram4_left.bind (run row10672Orientation.signs 14 0x31909384906292a14391a97190319184718360a287a18791a0818031))).map Grid.toRows)
private def box10672_8_gram5_run0 : Option (Grid 12) := box10672_8_gram5_run0Rows.map Grid.ofRows
private theorem box10672_8_gram5_run0_eq : (box10672_8_gram4_left.bind (run row10672Orientation.signs 14 0x31909384906292a14391a97190319184718360a287a18791a0818031)) = box10672_8_gram5_run0 := by decide +kernel

private theorem box10672_8_gram5_run : box10672_8_gram4_left.bind (run row10672Orientation.signs 14 0x31909384906292a14391a97190319184718360a287a18791a0818031) = box10672_8_gram5_run0 :=
  box10672_8_gram5_run0_eq

def box10672_8_gram5 : Tree 12 := .close 14 0x31909384906292a14391a97190319184718360a287a18791a0818031
private theorem box10672_8_gram5_checked : box10672_8_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram5_run (by decide +kernel)

private def box10672_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram4_right.bind (run row10672Orientation.signs 13 0x3120217661a961a472a1a97164a964a861977193a791a9719184))).map Grid.toRows)
private def box10672_8_gram6_run0 : Option (Grid 12) := box10672_8_gram6_run0Rows.map Grid.ofRows
private theorem box10672_8_gram6_run0_eq : (box10672_8_gram4_right.bind (run row10672Orientation.signs 13 0x3120217661a961a472a1a97164a964a861977193a791a9719184)) = box10672_8_gram6_run0 := by decide +kernel

private theorem box10672_8_gram6_run : box10672_8_gram4_right.bind (run row10672Orientation.signs 13 0x3120217661a961a472a1a97164a964a861977193a791a9719184) = box10672_8_gram6_run0 :=
  box10672_8_gram6_run0_eq

def box10672_8_gram6 : Tree 12 := .close 13 0x3120217661a961a472a1a97164a964a861977193a791a9719184
private theorem box10672_8_gram6_checked : box10672_8_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box10672_8_gram6_run (by decide +kernel)

def box10672_8_gram4 : Tree 12 := .split 10 0xa894a9714310a791a971a0414031431040314310 1 8 (179116689591171) box10672_8_gram5 box10672_8_gram6
private theorem box10672_8_gram4_checked : box10672_8_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_8_gram4_run box10672_8_gram4_left_eq box10672_8_gram4_right_eq box10672_8_gram5_checked box10672_8_gram6_checked

private def box10672_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram3_right.bind (run row10672Orientation.signs 5 0xa791a971a791a971a041))).map Grid.toRows)
private def box10672_8_gram7_run0 : Option (Grid 12) := box10672_8_gram7_run0Rows.map Grid.ofRows
private theorem box10672_8_gram7_run0_eq : (box10672_8_gram3_right.bind (run row10672Orientation.signs 5 0xa791a971a791a971a041)) = box10672_8_gram7_run0 := by decide +kernel

private theorem box10672_8_gram7_run : box10672_8_gram3_right.bind (run row10672Orientation.signs 5 0xa791a971a791a971a041) = box10672_8_gram7_run0 :=
  box10672_8_gram7_run0_eq

private def box10672_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram7_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10672_8_gram7_left : Option (Grid 12) := box10672_8_gram7_leftRows.map Grid.ofRows
private theorem box10672_8_gram7_left_eq : splitChild? row10672Orientation.signs box10672_8_gram7_run0 0 0 1 8 (179116689591171) false = box10672_8_gram7_left := by decide +kernel

private def box10672_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram7_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10672_8_gram7_right : Option (Grid 12) := box10672_8_gram7_rightRows.map Grid.ofRows
private theorem box10672_8_gram7_right_eq : splitChild? row10672Orientation.signs box10672_8_gram7_run0 0 0 1 8 (179116689591171) true = box10672_8_gram7_right := by decide +kernel

private def box10672_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram7_left.bind (run row10672Orientation.signs 32 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a02140431060a864986497a7948694938474937193403142a04310649793847493a34140317430431093844031431070937491a3914391a9419031403191844381a0818031))).map Grid.toRows)
private def box10672_8_gram8_run0 : Option (Grid 12) := box10672_8_gram8_run0Rows.map Grid.ofRows
private theorem box10672_8_gram8_run0_eq : (box10672_8_gram7_left.bind (run row10672Orientation.signs 32 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a02140431060a864986497a7948694938474937193403142a04310649793847493a34140317430431093844031431070937491a3914391a9419031403191844381a0818031)) = box10672_8_gram8_run0 := by decide +kernel

private def box10672_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram8_run0.bind (run row10672Orientation.signs 20 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a021404310))).map Grid.toRows)
private def box10672_8_gram8_run32 : Option (Grid 12) := box10672_8_gram8_run32Rows.map Grid.ofRows
private theorem box10672_8_gram8_run32_eq : (box10672_8_gram8_run0.bind (run row10672Orientation.signs 20 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a021404310)) = box10672_8_gram8_run32 := by decide +kernel

private theorem box10672_8_gram8_run : box10672_8_gram7_left.bind (run row10672Orientation.signs 52 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a02140431060a864986497a7948694938474937193403142a04310649793847493a34140317430431093844031431070937491a3914391a9419031403191844381a0818031) = box10672_8_gram8_run32 :=
  run_from_eq row10672Orientation.signs 32 20 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a02140431060a864986497a7948694938474937193403142a04310649793847493a34140317430431093844031431070937491a3914391a9419031403191844381a0818031 box10672_8_gram8_run0_eq (box10672_8_gram8_run32_eq)

def box10672_8_gram8 : Tree 12 := .close 52 0x90629231903132a0214060a8a09660a4869493849062a391a97192319031403142a032a02140431060a864986497a7948694938474937193403142a04310649793847493a34140317430431093844031431070937491a3914391a9419031403191844381a0818031
private theorem box10672_8_gram8_checked : box10672_8_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram8_run (by decide +kernel)

private def box10672_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram7_right.bind (run row10672Orientation.signs 32 0x32103276217672a163712130321021a961a76197a296a194719392a1a791a971a9412130321061a921a997a6a296a194719392a1a791a97197a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184))).map Grid.toRows)
private def box10672_8_gram9_run0 : Option (Grid 12) := box10672_8_gram9_run0Rows.map Grid.ofRows
private theorem box10672_8_gram9_run0_eq : (box10672_8_gram7_right.bind (run row10672Orientation.signs 32 0x32103276217672a163712130321021a961a76197a296a194719392a1a791a971a9412130321061a921a997a6a296a194719392a1a791a97197a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184)) = box10672_8_gram9_run0 := by decide +kernel

private def box10672_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram9_run0.bind (run row10672Orientation.signs 11 0x32103276217672a163712130321021a961a76197a296))).map Grid.toRows)
private def box10672_8_gram9_run32 : Option (Grid 12) := box10672_8_gram9_run32Rows.map Grid.ofRows
private theorem box10672_8_gram9_run32_eq : (box10672_8_gram9_run0.bind (run row10672Orientation.signs 11 0x32103276217672a163712130321021a961a76197a296)) = box10672_8_gram9_run32 := by decide +kernel

private theorem box10672_8_gram9_run : box10672_8_gram7_right.bind (run row10672Orientation.signs 43 0x32103276217672a163712130321021a961a76197a296a194719392a1a791a971a9412130321061a921a997a6a296a194719392a1a791a97197a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184) = box10672_8_gram9_run32 :=
  run_from_eq row10672Orientation.signs 32 11 0x32103276217672a163712130321021a961a76197a296a194719392a1a791a971a9412130321061a921a997a6a296a194719392a1a791a97197a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184 box10672_8_gram9_run0_eq (box10672_8_gram9_run32_eq)

def box10672_8_gram9 : Tree 12 := .close 43 0x32103276217672a163712130321021a961a76197a296a194719392a1a791a971a9412130321061a921a997a6a296a194719392a1a791a97197a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184
private theorem box10672_8_gram9_checked : box10672_8_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box10672_8_gram9_run (by decide +kernel)

def box10672_8_gram7 : Tree 12 := .split 5 0xa791a971a791a971a041 1 8 (179116689591171) box10672_8_gram8 box10672_8_gram9
private theorem box10672_8_gram7_checked : box10672_8_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram7_run box10672_8_gram7_left_eq box10672_8_gram7_right_eq box10672_8_gram8_checked box10672_8_gram9_checked

def box10672_8_gram3 : Tree 12 := .split 3 0x403143919184 1 10 (71693881273668) box10672_8_gram4 box10672_8_gram7
private theorem box10672_8_gram3_checked : box10672_8_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram3_run box10672_8_gram3_left_eq box10672_8_gram3_right_eq box10672_8_gram4_checked box10672_8_gram7_checked

def box10672_8_gram1 : Tree 12 := .split 8 0x814343104031431040314310a9414031 1 8 (151120572881435) box10672_8_gram2 box10672_8_gram3
private theorem box10672_8_gram1_checked : box10672_8_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_8_gram1_run box10672_8_gram1_left_eq box10672_8_gram1_right_eq box10672_8_gram2_checked box10672_8_gram3_checked

private def box10672_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_8_gram10_run0 : Option (Grid 12) := box10672_8_gram10_run0Rows.map Grid.ofRows
private theorem box10672_8_gram10_run0_eq : (box10672_8_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_8_gram10_run0 := by decide +kernel

private theorem box10672_8_gram10_run : box10672_8_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_8_gram10_run0 :=
  box10672_8_gram10_run0_eq

private def box10672_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram10_run0 0 0 1 8 (151120572881435) false).map Grid.toRows)
private def box10672_8_gram10_left : Option (Grid 12) := box10672_8_gram10_leftRows.map Grid.ofRows
private theorem box10672_8_gram10_left_eq : splitChild? row10672Orientation.signs box10672_8_gram10_run0 0 0 1 8 (151120572881435) false = box10672_8_gram10_left := by decide +kernel

private def box10672_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram10_run0 0 0 1 8 (151120572881435) true).map Grid.toRows)
private def box10672_8_gram10_right : Option (Grid 12) := box10672_8_gram10_rightRows.map Grid.ofRows
private theorem box10672_8_gram10_right_eq : splitChild? row10672Orientation.signs box10672_8_gram10_run0 0 0 1 8 (151120572881435) true = box10672_8_gram10_right := by decide +kernel

private def box10672_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_8_gram11_run0 : Option (Grid 12) := box10672_8_gram11_run0Rows.map Grid.ofRows
private theorem box10672_8_gram11_run0_eq : (box10672_8_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_8_gram11_run0 := by decide +kernel

private theorem box10672_8_gram11_run : box10672_8_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_8_gram11_run0 :=
  box10672_8_gram11_run0_eq

def box10672_8_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_8_gram11_checked : box10672_8_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram11_run (by decide +kernel)

private def box10672_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram10_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_8_gram12_run0 : Option (Grid 12) := box10672_8_gram12_run0Rows.map Grid.ofRows
private theorem box10672_8_gram12_run0_eq : (box10672_8_gram10_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_8_gram12_run0 := by decide +kernel

private theorem box10672_8_gram12_run : box10672_8_gram10_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_8_gram12_run0 :=
  box10672_8_gram12_run0_eq

private def box10672_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram12_run0 0 0 1 10 (161973164625161) false).map Grid.toRows)
private def box10672_8_gram12_left : Option (Grid 12) := box10672_8_gram12_leftRows.map Grid.ofRows
private theorem box10672_8_gram12_left_eq : splitChild? row10672Orientation.signs box10672_8_gram12_run0 0 0 1 10 (161973164625161) false = box10672_8_gram12_left := by decide +kernel

private def box10672_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram12_run0 0 0 1 10 (161973164625161) true).map Grid.toRows)
private def box10672_8_gram12_right : Option (Grid 12) := box10672_8_gram12_rightRows.map Grid.ofRows
private theorem box10672_8_gram12_right_eq : splitChild? row10672Orientation.signs box10672_8_gram12_run0 0 0 1 10 (161973164625161) true = box10672_8_gram12_right := by decide +kernel

private def box10672_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram12_left.bind (run row10672Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10672_8_gram13_run0 : Option (Grid 12) := box10672_8_gram13_run0Rows.map Grid.ofRows
private theorem box10672_8_gram13_run0_eq : (box10672_8_gram12_left.bind (run row10672Orientation.signs 4 0x4310403143104031)) = box10672_8_gram13_run0 := by decide +kernel

private theorem box10672_8_gram13_run : box10672_8_gram12_left.bind (run row10672Orientation.signs 4 0x4310403143104031) = box10672_8_gram13_run0 :=
  box10672_8_gram13_run0_eq

private def box10672_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram13_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10672_8_gram13_left : Option (Grid 12) := box10672_8_gram13_leftRows.map Grid.ofRows
private theorem box10672_8_gram13_left_eq : splitChild? row10672Orientation.signs box10672_8_gram13_run0 0 0 1 8 (179116689591171) false = box10672_8_gram13_left := by decide +kernel

private def box10672_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram13_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10672_8_gram13_right : Option (Grid 12) := box10672_8_gram13_rightRows.map Grid.ofRows
private theorem box10672_8_gram13_right_eq : splitChild? row10672Orientation.signs box10672_8_gram13_run0 0 0 1 8 (179116689591171) true = box10672_8_gram13_right := by decide +kernel

private def box10672_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram13_left.bind (run row10672Orientation.signs 32 0x9231932121303210217661a432949384719364a27291923142a021404310321061a86498429686949384719364a29231403142a0214043109384403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_8_gram14_run0 : Option (Grid 12) := box10672_8_gram14_run0Rows.map Grid.ofRows
private theorem box10672_8_gram14_run0_eq : (box10672_8_gram13_left.bind (run row10672Orientation.signs 32 0x9231932121303210217661a432949384719364a27291923142a021404310321061a86498429686949384719364a29231403142a0214043109384403142a043104391a081a0414031918443818031)) = box10672_8_gram14_run0 := by decide +kernel

private def box10672_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram14_run0.bind (run row10672Orientation.signs 7 0x9231932121303210217661a43294))).map Grid.toRows)
private def box10672_8_gram14_run32 : Option (Grid 12) := box10672_8_gram14_run32Rows.map Grid.ofRows
private theorem box10672_8_gram14_run32_eq : (box10672_8_gram14_run0.bind (run row10672Orientation.signs 7 0x9231932121303210217661a43294)) = box10672_8_gram14_run32 := by decide +kernel

private theorem box10672_8_gram14_run : box10672_8_gram13_left.bind (run row10672Orientation.signs 39 0x9231932121303210217661a432949384719364a27291923142a021404310321061a86498429686949384719364a29231403142a0214043109384403142a043104391a081a0414031918443818031) = box10672_8_gram14_run32 :=
  run_from_eq row10672Orientation.signs 32 7 0x9231932121303210217661a432949384719364a27291923142a021404310321061a86498429686949384719364a29231403142a0214043109384403142a043104391a081a0414031918443818031 box10672_8_gram14_run0_eq (box10672_8_gram14_run32_eq)

def box10672_8_gram14 : Tree 12 := .close 39 0x9231932121303210217661a432949384719364a27291923142a021404310321061a86498429686949384719364a29231403142a0214043109384403142a043104391a081a0414031918443818031
private theorem box10672_8_gram14_checked : box10672_8_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram14_run (by decide +kernel)

private def box10672_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram13_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_8_gram15_run0 : Option (Grid 12) := box10672_8_gram15_run0Rows.map Grid.ofRows
private theorem box10672_8_gram15_run0_eq : (box10672_8_gram13_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_8_gram15_run0 := by decide +kernel

private theorem box10672_8_gram15_run : box10672_8_gram13_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_8_gram15_run0 :=
  box10672_8_gram15_run0_eq

private def box10672_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram15_run0 0 0 1 10 (139403343787288) false).map Grid.toRows)
private def box10672_8_gram15_left : Option (Grid 12) := box10672_8_gram15_leftRows.map Grid.ofRows
private theorem box10672_8_gram15_left_eq : splitChild? row10672Orientation.signs box10672_8_gram15_run0 0 0 1 10 (139403343787288) false = box10672_8_gram15_left := by decide +kernel

private def box10672_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram15_run0 0 0 1 10 (139403343787288) true).map Grid.toRows)
private def box10672_8_gram15_right : Option (Grid 12) := box10672_8_gram15_rightRows.map Grid.ofRows
private theorem box10672_8_gram15_right_eq : splitChild? row10672Orientation.signs box10672_8_gram15_run0 0 0 1 10 (139403343787288) true = box10672_8_gram15_right := by decide +kernel

private def box10672_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram15_left.bind (run row10672Orientation.signs 8 0x312032a921a9a39792a1a791a391a941))).map Grid.toRows)
private def box10672_8_gram16_run0 : Option (Grid 12) := box10672_8_gram16_run0Rows.map Grid.ofRows
private theorem box10672_8_gram16_run0_eq : (box10672_8_gram15_left.bind (run row10672Orientation.signs 8 0x312032a921a9a39792a1a791a391a941)) = box10672_8_gram16_run0 := by decide +kernel

private theorem box10672_8_gram16_run : box10672_8_gram15_left.bind (run row10672Orientation.signs 8 0x312032a921a9a39792a1a791a391a941) = box10672_8_gram16_run0 :=
  box10672_8_gram16_run0_eq

def box10672_8_gram16 : Tree 12 := .close 8 0x312032a921a9a39792a1a791a391a941
private theorem box10672_8_gram16_checked : box10672_8_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram16_run (by decide +kernel)

private def box10672_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram15_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_8_gram17_run0 : Option (Grid 12) := box10672_8_gram17_run0Rows.map Grid.ofRows
private theorem box10672_8_gram17_run0_eq : (box10672_8_gram15_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_8_gram17_run0 := by decide +kernel

private theorem box10672_8_gram17_run : box10672_8_gram15_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_8_gram17_run0 :=
  box10672_8_gram17_run0_eq

private def box10672_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram17_run0 0 0 1 8 (193114747946039) false).map Grid.toRows)
private def box10672_8_gram17_left : Option (Grid 12) := box10672_8_gram17_leftRows.map Grid.ofRows
private theorem box10672_8_gram17_left_eq : splitChild? row10672Orientation.signs box10672_8_gram17_run0 0 0 1 8 (193114747946039) false = box10672_8_gram17_left := by decide +kernel

private def box10672_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram17_run0 0 0 1 8 (193114747946039) true).map Grid.toRows)
private def box10672_8_gram17_right : Option (Grid 12) := box10672_8_gram17_rightRows.map Grid.ofRows
private theorem box10672_8_gram17_right_eq : splitChild? row10672Orientation.signs box10672_8_gram17_run0 0 0 1 8 (193114747946039) true = box10672_8_gram17_right := by decide +kernel

private def box10672_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram17_left.bind (run row10672Orientation.signs 10 0x82a992a89271a94182a021a09184a081a8418031))).map Grid.toRows)
private def box10672_8_gram18_run0 : Option (Grid 12) := box10672_8_gram18_run0Rows.map Grid.ofRows
private theorem box10672_8_gram18_run0_eq : (box10672_8_gram17_left.bind (run row10672Orientation.signs 10 0x82a992a89271a94182a021a09184a081a8418031)) = box10672_8_gram18_run0 := by decide +kernel

private theorem box10672_8_gram18_run : box10672_8_gram17_left.bind (run row10672Orientation.signs 10 0x82a992a89271a94182a021a09184a081a8418031) = box10672_8_gram18_run0 :=
  box10672_8_gram18_run0_eq

def box10672_8_gram18 : Tree 12 := .close 10 0x82a992a89271a94182a021a09184a081a8418031
private theorem box10672_8_gram18_checked : box10672_8_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram18_run (by decide +kernel)

private def box10672_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841))).map Grid.toRows)
private def box10672_8_gram19_run0 : Option (Grid 12) := box10672_8_gram19_run0Rows.map Grid.ofRows
private theorem box10672_8_gram19_run0_eq : (box10672_8_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841)) = box10672_8_gram19_run0 := by decide +kernel

private theorem box10672_8_gram19_run : box10672_8_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841) = box10672_8_gram19_run0 :=
  box10672_8_gram19_run0_eq

def box10672_8_gram19 : Tree 12 := .close 10 0xa8968694a94164a99184a943a391a9814381a841
private theorem box10672_8_gram19_checked : box10672_8_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box10672_8_gram19_run (by decide +kernel)

def box10672_8_gram17 : Tree 12 := .split 1 0xa041 1 8 (193114747946039) box10672_8_gram18 box10672_8_gram19
private theorem box10672_8_gram17_checked : box10672_8_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram17_run box10672_8_gram17_left_eq box10672_8_gram17_right_eq box10672_8_gram18_checked box10672_8_gram19_checked

def box10672_8_gram15 : Tree 12 := .split 1 0x9184 1 10 (139403343787288) box10672_8_gram16 box10672_8_gram17
private theorem box10672_8_gram15_checked : box10672_8_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram15_run box10672_8_gram15_left_eq box10672_8_gram15_right_eq box10672_8_gram16_checked box10672_8_gram17_checked

def box10672_8_gram13 : Tree 12 := .split 4 0x4310403143104031 1 8 (179116689591171) box10672_8_gram14 box10672_8_gram15
private theorem box10672_8_gram13_checked : box10672_8_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box10672_8_gram13_run box10672_8_gram13_left_eq box10672_8_gram13_right_eq box10672_8_gram14_checked box10672_8_gram15_checked

private def box10672_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram12_right.bind (run row10672Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box10672_8_gram20_run0 : Option (Grid 12) := box10672_8_gram20_run0Rows.map Grid.ofRows
private theorem box10672_8_gram20_run0_eq : (box10672_8_gram12_right.bind (run row10672Orientation.signs 1 0x51a4)) = box10672_8_gram20_run0 := by decide +kernel

private theorem box10672_8_gram20_run : box10672_8_gram12_right.bind (run row10672Orientation.signs 1 0x51a4) = box10672_8_gram20_run0 :=
  box10672_8_gram20_run0_eq

private def box10672_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram20_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10672_8_gram20_left : Option (Grid 12) := box10672_8_gram20_leftRows.map Grid.ofRows
private theorem box10672_8_gram20_left_eq : splitChild? row10672Orientation.signs box10672_8_gram20_run0 0 0 1 8 (179116689591171) false = box10672_8_gram20_left := by decide +kernel

private def box10672_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram20_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10672_8_gram20_right : Option (Grid 12) := box10672_8_gram20_rightRows.map Grid.ofRows
private theorem box10672_8_gram20_right_eq : splitChild? row10672Orientation.signs box10672_8_gram20_run0 0 0 1 8 (179116689591171) true = box10672_8_gram20_right := by decide +kernel

private def box10672_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram20_left.bind (run row10672Orientation.signs 19 0x705275917291213032a9a943a391a34143109384403143104391a98192714031519891844381))).map Grid.toRows)
private def box10672_8_gram21_run0 : Option (Grid 12) := box10672_8_gram21_run0Rows.map Grid.ofRows
private theorem box10672_8_gram21_run0_eq : (box10672_8_gram20_left.bind (run row10672Orientation.signs 19 0x705275917291213032a9a943a391a34143109384403143104391a98192714031519891844381)) = box10672_8_gram21_run0 := by decide +kernel

private theorem box10672_8_gram21_run : box10672_8_gram20_left.bind (run row10672Orientation.signs 19 0x705275917291213032a9a943a391a34143109384403143104391a98192714031519891844381) = box10672_8_gram21_run0 :=
  box10672_8_gram21_run0_eq

def box10672_8_gram21 : Tree 12 := .close 19 0x705275917291213032a9a943a391a34143109384403143104391a98192714031519891844381
private theorem box10672_8_gram21_checked : box10672_8_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram21_run (by decide +kernel)

private def box10672_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram20_right.bind (run row10672Orientation.signs 4 0x4391918451844381))).map Grid.toRows)
private def box10672_8_gram22_run0 : Option (Grid 12) := box10672_8_gram22_run0Rows.map Grid.ofRows
private theorem box10672_8_gram22_run0_eq : (box10672_8_gram20_right.bind (run row10672Orientation.signs 4 0x4391918451844381)) = box10672_8_gram22_run0 := by decide +kernel

private theorem box10672_8_gram22_run : box10672_8_gram20_right.bind (run row10672Orientation.signs 4 0x4391918451844381) = box10672_8_gram22_run0 :=
  box10672_8_gram22_run0_eq

private def box10672_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram22_run0 0 0 1 10 (184542985463034) false).map Grid.toRows)
private def box10672_8_gram22_left : Option (Grid 12) := box10672_8_gram22_leftRows.map Grid.ofRows
private theorem box10672_8_gram22_left_eq : splitChild? row10672Orientation.signs box10672_8_gram22_run0 0 0 1 10 (184542985463034) false = box10672_8_gram22_left := by decide +kernel

private def box10672_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram22_run0 0 0 1 10 (184542985463034) true).map Grid.toRows)
private def box10672_8_gram22_right : Option (Grid 12) := box10672_8_gram22_rightRows.map Grid.ofRows
private theorem box10672_8_gram22_right_eq : splitChild? row10672Orientation.signs box10672_8_gram22_run0 0 0 1 10 (184542985463034) true = box10672_8_gram22_right := by decide +kernel

private theorem box10672_8_gram23_run : box10672_8_gram22_left.bind (run row10672Orientation.signs 0 0x0) = box10672_8_gram22_left :=
  run_from_zero row10672Orientation.signs 0 box10672_8_gram22_left

private def box10672_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram22_left 0 0 1 8 (193114747946039) false).map Grid.toRows)
private def box10672_8_gram23_left : Option (Grid 12) := box10672_8_gram23_leftRows.map Grid.ofRows
private theorem box10672_8_gram23_left_eq : splitChild? row10672Orientation.signs box10672_8_gram22_left 0 0 1 8 (193114747946039) false = box10672_8_gram23_left := by decide +kernel

private def box10672_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_8_gram22_left 0 0 1 8 (193114747946039) true).map Grid.toRows)
private def box10672_8_gram23_right : Option (Grid 12) := box10672_8_gram23_rightRows.map Grid.ofRows
private theorem box10672_8_gram23_right_eq : splitChild? row10672Orientation.signs box10672_8_gram22_left 0 0 1 8 (193114747946039) true = box10672_8_gram23_right := by decide +kernel

private def box10672_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram23_left.bind (run row10672Orientation.signs 13 0xa9212130321032a921a9918492a3a943a391a98193814381a841))).map Grid.toRows)
private def box10672_8_gram24_run0 : Option (Grid 12) := box10672_8_gram24_run0Rows.map Grid.ofRows
private theorem box10672_8_gram24_run0_eq : (box10672_8_gram23_left.bind (run row10672Orientation.signs 13 0xa9212130321032a921a9918492a3a943a391a98193814381a841)) = box10672_8_gram24_run0 := by decide +kernel

private theorem box10672_8_gram24_run : box10672_8_gram23_left.bind (run row10672Orientation.signs 13 0xa9212130321032a921a9918492a3a943a391a98193814381a841) = box10672_8_gram24_run0 :=
  box10672_8_gram24_run0_eq

def box10672_8_gram24 : Tree 12 := .close 13 0xa9212130321032a921a9918492a3a943a391a98193814381a841
private theorem box10672_8_gram24_checked : box10672_8_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box10672_8_gram24_run (by decide +kernel)

private def box10672_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram23_right.bind (run row10672Orientation.signs 10 0x312032a921a9938492a3a943a391a9814381a841))).map Grid.toRows)
private def box10672_8_gram25_run0 : Option (Grid 12) := box10672_8_gram25_run0Rows.map Grid.ofRows
private theorem box10672_8_gram25_run0_eq : (box10672_8_gram23_right.bind (run row10672Orientation.signs 10 0x312032a921a9938492a3a943a391a9814381a841)) = box10672_8_gram25_run0 := by decide +kernel

private theorem box10672_8_gram25_run : box10672_8_gram23_right.bind (run row10672Orientation.signs 10 0x312032a921a9938492a3a943a391a9814381a841) = box10672_8_gram25_run0 :=
  box10672_8_gram25_run0_eq

def box10672_8_gram25 : Tree 12 := .close 10 0x312032a921a9938492a3a943a391a9814381a841
private theorem box10672_8_gram25_checked : box10672_8_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box10672_8_gram25_run (by decide +kernel)

def box10672_8_gram23 : Tree 12 := .split 0 0x0 1 8 (193114747946039) box10672_8_gram24 box10672_8_gram25
private theorem box10672_8_gram23_checked : box10672_8_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box10672_8_gram23_run box10672_8_gram23_left_eq box10672_8_gram23_right_eq box10672_8_gram24_checked box10672_8_gram25_checked

private def box10672_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_8_gram22_right.bind (run row10672Orientation.signs 10 0x7052759172919231213032a9a943a391a981a341))).map Grid.toRows)
private def box10672_8_gram26_run0 : Option (Grid 12) := box10672_8_gram26_run0Rows.map Grid.ofRows
private theorem box10672_8_gram26_run0_eq : (box10672_8_gram22_right.bind (run row10672Orientation.signs 10 0x7052759172919231213032a9a943a391a981a341)) = box10672_8_gram26_run0 := by decide +kernel

private theorem box10672_8_gram26_run : box10672_8_gram22_right.bind (run row10672Orientation.signs 10 0x7052759172919231213032a9a943a391a981a341) = box10672_8_gram26_run0 :=
  box10672_8_gram26_run0_eq

def box10672_8_gram26 : Tree 12 := .close 10 0x7052759172919231213032a9a943a391a981a341
private theorem box10672_8_gram26_checked : box10672_8_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box10672_8_gram26_run (by decide +kernel)

def box10672_8_gram22 : Tree 12 := .split 4 0x4391918451844381 1 10 (184542985463034) box10672_8_gram23 box10672_8_gram26
private theorem box10672_8_gram22_checked : box10672_8_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram22_run box10672_8_gram22_left_eq box10672_8_gram22_right_eq box10672_8_gram23_checked box10672_8_gram26_checked

def box10672_8_gram20 : Tree 12 := .split 1 0x51a4 1 8 (179116689591171) box10672_8_gram21 box10672_8_gram22
private theorem box10672_8_gram20_checked : box10672_8_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram20_run box10672_8_gram20_left_eq box10672_8_gram20_right_eq box10672_8_gram21_checked box10672_8_gram22_checked

def box10672_8_gram12 : Tree 12 := .split 2 0x43919184 1 10 (161973164625161) box10672_8_gram13 box10672_8_gram20
private theorem box10672_8_gram12_checked : box10672_8_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram12_run box10672_8_gram12_left_eq box10672_8_gram12_right_eq box10672_8_gram13_checked box10672_8_gram20_checked

def box10672_8_gram10 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (151120572881435) box10672_8_gram11 box10672_8_gram12
private theorem box10672_8_gram10_checked : box10672_8_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_8_gram10_run box10672_8_gram10_left_eq box10672_8_gram10_right_eq box10672_8_gram11_checked box10672_8_gram12_checked

def box10672_8_gram0 : Tree 12 := .split 13 0x2130321021303210213032102130321090834391213042103210 1 10 (116833522949415) box10672_8_gram1 box10672_8_gram10
private theorem box10672_8_gram0_checked : box10672_8_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_8_start = true :=
  Tree.checkToFrom_split_eq box10672_8_gram0_run box10672_8_gram0_left_eq box10672_8_gram0_right_eq box10672_8_gram1_checked box10672_8_gram10_checked

def box10672_8 : CoherenceTree 12 := .box box10672_8_gram0

theorem box10672_8_checked : box10672_8.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10672_8_gram0)
    box10672_8_start_eq box10672_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
