module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10562_6_start : Option (Grid 12) := box10562_6_startRows.map Grid.ofRows
private theorem box10562_6_start_eq : (some (angleStart row10562Pattern row10562Cuts (206004498580110, 206373934487043))) = box10562_6_start := by decide +kernel

private def box10562_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_start.bind (run row10562Orientation.signs 9 0x70836032213072a842a887a3a08365823260))).map Grid.toRows)
private def box10562_6_gram0_run0 : Option (Grid 12) := box10562_6_gram0_run0Rows.map Grid.ofRows
private theorem box10562_6_gram0_run0_eq : (box10562_6_start.bind (run row10562Orientation.signs 9 0x70836032213072a842a887a3a08365823260)) = box10562_6_gram0_run0 := by decide +kernel

private theorem box10562_6_gram0_run : box10562_6_start.bind (run row10562Orientation.signs 9 0x70836032213072a842a887a3a08365823260) = box10562_6_gram0_run0 :=
  box10562_6_gram0_run0_eq

private def box10562_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box10562_6_gram0_left : Option (Grid 12) := box10562_6_gram0_leftRows.map Grid.ofRows
private theorem box10562_6_gram0_left_eq : splitChild? row10562Orientation.signs box10562_6_gram0_run0 0 0 4 7 (-113219021286511) false = box10562_6_gram0_left := by decide +kernel

private def box10562_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box10562_6_gram0_right : Option (Grid 12) := box10562_6_gram0_rightRows.map Grid.ofRows
private theorem box10562_6_gram0_right_eq : splitChild? row10562Orientation.signs box10562_6_gram0_run0 0 0 4 7 (-113219021286511) true = box10562_6_gram0_right := by decide +kernel

private def box10562_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b665b885b665b885b6438065b885b665b885b665b885b6403165b8648785b64371))).map Grid.toRows)
private def box10562_6_gram1_run0 : Option (Grid 12) := box10562_6_gram1_run0Rows.map Grid.ofRows
private theorem box10562_6_gram1_run0_eq : (box10562_6_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b665b885b665b885b6438065b885b665b885b665b885b6403165b8648785b64371)) = box10562_6_gram1_run0 := by decide +kernel

private theorem box10562_6_gram1_run : box10562_6_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b665b885b665b885b6438065b885b665b885b665b885b6403165b8648785b64371) = box10562_6_gram1_run0 :=
  box10562_6_gram1_run0_eq

private def box10562_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram1_run0 0 0 3 4 (89828644220637) false).map Grid.toRows)
private def box10562_6_gram1_left : Option (Grid 12) := box10562_6_gram1_leftRows.map Grid.ofRows
private theorem box10562_6_gram1_left_eq : splitChild? row10562Orientation.signs box10562_6_gram1_run0 0 0 3 4 (89828644220637) false = box10562_6_gram1_left := by decide +kernel

private def box10562_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram1_run0 0 0 3 4 (89828644220637) true).map Grid.toRows)
private def box10562_6_gram1_right : Option (Grid 12) := box10562_6_gram1_rightRows.map Grid.ofRows
private theorem box10562_6_gram1_right_eq : splitChild? row10562Orientation.signs box10562_6_gram1_run0 0 0 3 4 (89828644220637) true = box10562_6_gram1_right := by decide +kernel

private def box10562_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram1_left.bind (run row10562Orientation.signs 20 0x4031438042504031548043808043508250624031438085b66084648380434031438065b885b64031))).map Grid.toRows)
private def box10562_6_gram2_run0 : Option (Grid 12) := box10562_6_gram2_run0Rows.map Grid.ofRows
private theorem box10562_6_gram2_run0_eq : (box10562_6_gram1_left.bind (run row10562Orientation.signs 20 0x4031438042504031548043808043508250624031438085b66084648380434031438065b885b64031)) = box10562_6_gram2_run0 := by decide +kernel

private theorem box10562_6_gram2_run : box10562_6_gram1_left.bind (run row10562Orientation.signs 20 0x4031438042504031548043808043508250624031438085b66084648380434031438065b885b64031) = box10562_6_gram2_run0 :=
  box10562_6_gram2_run0_eq

private def box10562_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram2_run0 0 0 4 7 (-147793953599788) false).map Grid.toRows)
private def box10562_6_gram2_left : Option (Grid 12) := box10562_6_gram2_leftRows.map Grid.ofRows
private theorem box10562_6_gram2_left_eq : splitChild? row10562Orientation.signs box10562_6_gram2_run0 0 0 4 7 (-147793953599788) false = box10562_6_gram2_left := by decide +kernel

private def box10562_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram2_run0 0 0 4 7 (-147793953599788) true).map Grid.toRows)
private def box10562_6_gram2_right : Option (Grid 12) := box10562_6_gram2_rightRows.map Grid.ofRows
private theorem box10562_6_gram2_right_eq : splitChild? row10562Orientation.signs box10562_6_gram2_run0 0 0 4 7 (-147793953599788) true = box10562_6_gram2_right := by decide +kernel

private def box10562_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram2_left.bind (run row10562Orientation.signs 26 0x432142802180213032102183426332803240213042a5403154804380a28032404210a0878741a04180316487a187817470838743))).map Grid.toRows)
private def box10562_6_gram3_run0 : Option (Grid 12) := box10562_6_gram3_run0Rows.map Grid.ofRows
private theorem box10562_6_gram3_run0_eq : (box10562_6_gram2_left.bind (run row10562Orientation.signs 26 0x432142802180213032102183426332803240213042a5403154804380a28032404210a0878741a04180316487a187817470838743)) = box10562_6_gram3_run0 := by decide +kernel

private theorem box10562_6_gram3_run : box10562_6_gram2_left.bind (run row10562Orientation.signs 26 0x432142802180213032102183426332803240213042a5403154804380a28032404210a0878741a04180316487a187817470838743) = box10562_6_gram3_run0 :=
  box10562_6_gram3_run0_eq

def box10562_6_gram3 : Tree 12 := .close 26 0x432142802180213032102183426332803240213042a5403154804380a28032404210a0878741a04180316487a187817470838743
private theorem box10562_6_gram3_checked : box10562_6_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_6_gram3_run (by decide +kernel)

private def box10562_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram2_right.bind (run row10562Orientation.signs 10 0x4210213032404210213032404210213032404210))).map Grid.toRows)
private def box10562_6_gram4_run0 : Option (Grid 12) := box10562_6_gram4_run0Rows.map Grid.ofRows
private theorem box10562_6_gram4_run0_eq : (box10562_6_gram2_right.bind (run row10562Orientation.signs 10 0x4210213032404210213032404210213032404210)) = box10562_6_gram4_run0 := by decide +kernel

private theorem box10562_6_gram4_run : box10562_6_gram2_right.bind (run row10562Orientation.signs 10 0x4210213032404210213032404210213032404210) = box10562_6_gram4_run0 :=
  box10562_6_gram4_run0_eq

private def box10562_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram4_run0 0 0 3 4 (68631777704334) false).map Grid.toRows)
private def box10562_6_gram4_left : Option (Grid 12) := box10562_6_gram4_leftRows.map Grid.ofRows
private theorem box10562_6_gram4_left_eq : splitChild? row10562Orientation.signs box10562_6_gram4_run0 0 0 3 4 (68631777704334) false = box10562_6_gram4_left := by decide +kernel

private def box10562_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram4_run0 0 0 3 4 (68631777704334) true).map Grid.toRows)
private def box10562_6_gram4_right : Option (Grid 12) := box10562_6_gram4_rightRows.map Grid.ofRows
private theorem box10562_6_gram4_right_eq : splitChild? row10562Orientation.signs box10562_6_gram4_run0 0 0 3 4 (68631777704334) true = box10562_6_gram4_right := by decide +kernel

private def box10562_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram4_left.bind (run row10562Orientation.signs 10 0x4021428021802130321021834083814380433240))).map Grid.toRows)
private def box10562_6_gram5_run0 : Option (Grid 12) := box10562_6_gram5_run0Rows.map Grid.ofRows
private theorem box10562_6_gram5_run0_eq : (box10562_6_gram4_left.bind (run row10562Orientation.signs 10 0x4021428021802130321021834083814380433240)) = box10562_6_gram5_run0 := by decide +kernel

private theorem box10562_6_gram5_run : box10562_6_gram4_left.bind (run row10562Orientation.signs 10 0x4021428021802130321021834083814380433240) = box10562_6_gram5_run0 :=
  box10562_6_gram5_run0_eq

def box10562_6_gram5 : Tree 12 := .close 10 0x4021428021802130321021834083814380433240
private theorem box10562_6_gram5_checked : box10562_6_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_6_gram5_run (by decide +kernel)

private def box10562_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram4_right.bind (run row10562Orientation.signs 13 0x8062603232818231213032102183324042106084648381434031))).map Grid.toRows)
private def box10562_6_gram6_run0 : Option (Grid 12) := box10562_6_gram6_run0Rows.map Grid.ofRows
private theorem box10562_6_gram6_run0_eq : (box10562_6_gram4_right.bind (run row10562Orientation.signs 13 0x8062603232818231213032102183324042106084648381434031)) = box10562_6_gram6_run0 := by decide +kernel

private theorem box10562_6_gram6_run : box10562_6_gram4_right.bind (run row10562Orientation.signs 13 0x8062603232818231213032102183324042106084648381434031) = box10562_6_gram6_run0 :=
  box10562_6_gram6_run0_eq

def box10562_6_gram6 : Tree 12 := .close 13 0x8062603232818231213032102183324042106084648381434031
private theorem box10562_6_gram6_checked : box10562_6_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_6_gram6_run (by decide +kernel)

def box10562_6_gram4 : Tree 12 := .split 10 0x4210213032404210213032404210213032404210 3 4 (68631777704334) box10562_6_gram5 box10562_6_gram6
private theorem box10562_6_gram4_checked : box10562_6_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_6_gram4_run box10562_6_gram4_left_eq box10562_6_gram4_right_eq box10562_6_gram5_checked box10562_6_gram6_checked

def box10562_6_gram2 : Tree 12 := .split 20 0x4031438042504031548043808043508250624031438085b66084648380434031438065b885b64031 4 7 (-147793953599788) box10562_6_gram3 box10562_6_gram4
private theorem box10562_6_gram2_checked : box10562_6_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_6_gram2_run box10562_6_gram2_left_eq box10562_6_gram2_right_eq box10562_6_gram3_checked box10562_6_gram4_checked

private def box10562_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram1_right.bind (run row10562Orientation.signs 22 0x8210218381438043804242314250213043104210321021878743814350825062403172304310608470434031))).map Grid.toRows)
private def box10562_6_gram7_run0 : Option (Grid 12) := box10562_6_gram7_run0Rows.map Grid.ofRows
private theorem box10562_6_gram7_run0_eq : (box10562_6_gram1_right.bind (run row10562Orientation.signs 22 0x8210218381438043804242314250213043104210321021878743814350825062403172304310608470434031)) = box10562_6_gram7_run0 := by decide +kernel

private theorem box10562_6_gram7_run : box10562_6_gram1_right.bind (run row10562Orientation.signs 22 0x8210218381438043804242314250213043104210321021878743814350825062403172304310608470434031) = box10562_6_gram7_run0 :=
  box10562_6_gram7_run0_eq

def box10562_6_gram7 : Tree 12 := .close 22 0x8210218381438043804242314250213043104210321021878743814350825062403172304310608470434031
private theorem box10562_6_gram7_checked : box10562_6_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_6_gram7_run (by decide +kernel)

def box10562_6_gram1 : Tree 12 := .split 18 0x65b885b665b885b665b885b6438065b885b665b885b665b885b6403165b8648785b64371 3 4 (89828644220637) box10562_6_gram2 box10562_6_gram7
private theorem box10562_6_gram1_checked : box10562_6_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_6_gram1_run box10562_6_gram1_left_eq box10562_6_gram1_right_eq box10562_6_gram2_checked box10562_6_gram7_checked

private def box10562_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram0_right.bind (run row10562Orientation.signs 26 0x40314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380a2b5ba94a9744031))).map Grid.toRows)
private def box10562_6_gram8_run0 : Option (Grid 12) := box10562_6_gram8_run0Rows.map Grid.ofRows
private theorem box10562_6_gram8_run0_eq : (box10562_6_gram0_right.bind (run row10562Orientation.signs 26 0x40314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380a2b5ba94a9744031)) = box10562_6_gram8_run0 := by decide +kernel

private theorem box10562_6_gram8_run : box10562_6_gram0_right.bind (run row10562Orientation.signs 26 0x40314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380a2b5ba94a9744031) = box10562_6_gram8_run0 :=
  box10562_6_gram8_run0_eq

private def box10562_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram8_run0 0 0 3 4 (92782524585318) false).map Grid.toRows)
private def box10562_6_gram8_left : Option (Grid 12) := box10562_6_gram8_leftRows.map Grid.ofRows
private theorem box10562_6_gram8_left_eq : splitChild? row10562Orientation.signs box10562_6_gram8_run0 0 0 3 4 (92782524585318) false = box10562_6_gram8_left := by decide +kernel

private def box10562_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram8_run0 0 0 3 4 (92782524585318) true).map Grid.toRows)
private def box10562_6_gram8_right : Option (Grid 12) := box10562_6_gram8_rightRows.map Grid.ofRows
private theorem box10562_6_gram8_right_eq : splitChild? row10562Orientation.signs box10562_6_gram8_run0 0 0 3 4 (92782524585318) true = box10562_6_gram8_right := by decide +kernel

private def box10562_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram8_left.bind (run row10562Orientation.signs 7 0x61846483b18381434031ba85b384))).map Grid.toRows)
private def box10562_6_gram9_run0 : Option (Grid 12) := box10562_6_gram9_run0Rows.map Grid.ofRows
private theorem box10562_6_gram9_run0_eq : (box10562_6_gram8_left.bind (run row10562Orientation.signs 7 0x61846483b18381434031ba85b384)) = box10562_6_gram9_run0 := by decide +kernel

private theorem box10562_6_gram9_run : box10562_6_gram8_left.bind (run row10562Orientation.signs 7 0x61846483b18381434031ba85b384) = box10562_6_gram9_run0 :=
  box10562_6_gram9_run0_eq

private def box10562_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram9_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box10562_6_gram9_left : Option (Grid 12) := box10562_6_gram9_leftRows.map Grid.ofRows
private theorem box10562_6_gram9_left_eq : splitChild? row10562Orientation.signs box10562_6_gram9_run0 0 0 4 7 (-66641564686245) false = box10562_6_gram9_left := by decide +kernel

private def box10562_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram9_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box10562_6_gram9_right : Option (Grid 12) := box10562_6_gram9_rightRows.map Grid.ofRows
private theorem box10562_6_gram9_right_eq : splitChild? row10562Orientation.signs box10562_6_gram9_run0 0 0 4 7 (-66641564686245) true = box10562_6_gram9_right := by decide +kernel

private def box10562_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram9_left.bind (run row10562Orientation.signs 2 0xa041a197))).map Grid.toRows)
private def box10562_6_gram10_run0 : Option (Grid 12) := box10562_6_gram10_run0Rows.map Grid.ofRows
private theorem box10562_6_gram10_run0_eq : (box10562_6_gram9_left.bind (run row10562Orientation.signs 2 0xa041a197)) = box10562_6_gram10_run0 := by decide +kernel

private theorem box10562_6_gram10_run : box10562_6_gram9_left.bind (run row10562Orientation.signs 2 0xa041a197) = box10562_6_gram10_run0 :=
  box10562_6_gram10_run0_eq

private def box10562_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram10_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box10562_6_gram10_left : Option (Grid 12) := box10562_6_gram10_leftRows.map Grid.ofRows
private theorem box10562_6_gram10_left_eq : splitChild? row10562Orientation.signs box10562_6_gram10_run0 0 0 4 7 (-89930292986378) false = box10562_6_gram10_left := by decide +kernel

private def box10562_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_6_gram10_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box10562_6_gram10_right : Option (Grid 12) := box10562_6_gram10_rightRows.map Grid.ofRows
private theorem box10562_6_gram10_right_eq : splitChild? row10562Orientation.signs box10562_6_gram10_run0 0 0 4 7 (-89930292986378) true = box10562_6_gram10_right := by decide +kernel

private def box10562_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram10_left.bind (run row10562Orientation.signs 20 0xb0a8b0a5ba85b043a041b340b0a5a085a17450825062a04185ba60a8a197a8b5a6b5ba94a694a974))).map Grid.toRows)
private def box10562_6_gram11_run0 : Option (Grid 12) := box10562_6_gram11_run0Rows.map Grid.ofRows
private theorem box10562_6_gram11_run0_eq : (box10562_6_gram10_left.bind (run row10562Orientation.signs 20 0xb0a8b0a5ba85b043a041b340b0a5a085a17450825062a04185ba60a8a197a8b5a6b5ba94a694a974)) = box10562_6_gram11_run0 := by decide +kernel

private theorem box10562_6_gram11_run : box10562_6_gram10_left.bind (run row10562Orientation.signs 20 0xb0a8b0a5ba85b043a041b340b0a5a085a17450825062a04185ba60a8a197a8b5a6b5ba94a694a974) = box10562_6_gram11_run0 :=
  box10562_6_gram11_run0_eq

def box10562_6_gram11 : Tree 12 := .close 20 0xb0a8b0a5ba85b043a041b340b0a5a085a17450825062a04185ba60a8a197a8b5a6b5ba94a694a974
private theorem box10562_6_gram11_checked : box10562_6_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_6_gram11_run (by decide +kernel)

private def box10562_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram10_right.bind (run row10562Orientation.signs 15 0x312021b932b892b682b5b2a5a280a082a041a28091a4a174a041a197a974))).map Grid.toRows)
private def box10562_6_gram12_run0 : Option (Grid 12) := box10562_6_gram12_run0Rows.map Grid.ofRows
private theorem box10562_6_gram12_run0_eq : (box10562_6_gram10_right.bind (run row10562Orientation.signs 15 0x312021b932b892b682b5b2a5a280a082a041a28091a4a174a041a197a974)) = box10562_6_gram12_run0 := by decide +kernel

private theorem box10562_6_gram12_run : box10562_6_gram10_right.bind (run row10562Orientation.signs 15 0x312021b932b892b682b5b2a5a280a082a041a28091a4a174a041a197a974) = box10562_6_gram12_run0 :=
  box10562_6_gram12_run0_eq

def box10562_6_gram12 : Tree 12 := .close 15 0x312021b932b892b682b5b2a5a280a082a041a28091a4a174a041a197a974
private theorem box10562_6_gram12_checked : box10562_6_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box10562_6_gram12_run (by decide +kernel)

def box10562_6_gram10 : Tree 12 := .split 2 0xa041a197 4 7 (-89930292986378) box10562_6_gram11 box10562_6_gram12
private theorem box10562_6_gram10_checked : box10562_6_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_6_gram10_run box10562_6_gram10_left_eq box10562_6_gram10_right_eq box10562_6_gram11_checked box10562_6_gram12_checked

private def box10562_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram9_right.bind (run row10562Orientation.signs 12 0x706276917280617087407630728660848073764370438741))).map Grid.toRows)
private def box10562_6_gram13_run0 : Option (Grid 12) := box10562_6_gram13_run0Rows.map Grid.ofRows
private theorem box10562_6_gram13_run0_eq : (box10562_6_gram9_right.bind (run row10562Orientation.signs 12 0x706276917280617087407630728660848073764370438741)) = box10562_6_gram13_run0 := by decide +kernel

private theorem box10562_6_gram13_run : box10562_6_gram9_right.bind (run row10562Orientation.signs 12 0x706276917280617087407630728660848073764370438741) = box10562_6_gram13_run0 :=
  box10562_6_gram13_run0_eq

def box10562_6_gram13 : Tree 12 := .close 12 0x706276917280617087407630728660848073764370438741
private theorem box10562_6_gram13_checked : box10562_6_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_6_gram13_run (by decide +kernel)

def box10562_6_gram9 : Tree 12 := .split 7 0x61846483b18381434031ba85b384 4 7 (-66641564686245) box10562_6_gram10 box10562_6_gram13
private theorem box10562_6_gram9_checked : box10562_6_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_6_gram9_run box10562_6_gram9_left_eq box10562_6_gram9_right_eq box10562_6_gram10_checked box10562_6_gram13_checked

private def box10562_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_6_gram8_right.bind (run row10562Orientation.signs 25 0x8132328132412180425021308143804350825062403132404310421085b68043604340313260431065b885b6604340314310))).map Grid.toRows)
private def box10562_6_gram14_run0 : Option (Grid 12) := box10562_6_gram14_run0Rows.map Grid.ofRows
private theorem box10562_6_gram14_run0_eq : (box10562_6_gram8_right.bind (run row10562Orientation.signs 25 0x8132328132412180425021308143804350825062403132404310421085b68043604340313260431065b885b6604340314310)) = box10562_6_gram14_run0 := by decide +kernel

private theorem box10562_6_gram14_run : box10562_6_gram8_right.bind (run row10562Orientation.signs 25 0x8132328132412180425021308143804350825062403132404310421085b68043604340313260431065b885b6604340314310) = box10562_6_gram14_run0 :=
  box10562_6_gram14_run0_eq

def box10562_6_gram14 : Tree 12 := .close 25 0x8132328132412180425021308143804350825062403132404310421085b68043604340313260431065b885b6604340314310
private theorem box10562_6_gram14_checked : box10562_6_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_6_gram14_run (by decide +kernel)

def box10562_6_gram8 : Tree 12 := .split 26 0x40314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380a2b5ba94a9744031 3 4 (92782524585318) box10562_6_gram9 box10562_6_gram14
private theorem box10562_6_gram8_checked : box10562_6_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_6_gram8_run box10562_6_gram8_left_eq box10562_6_gram8_right_eq box10562_6_gram9_checked box10562_6_gram14_checked

def box10562_6_gram0 : Tree 12 := .split 9 0x70836032213072a842a887a3a08365823260 4 7 (-113219021286511) box10562_6_gram1 box10562_6_gram8
private theorem box10562_6_gram0_checked : box10562_6_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_6_start = true :=
  Tree.checkToFrom_split_eq box10562_6_gram0_run box10562_6_gram0_left_eq box10562_6_gram0_right_eq box10562_6_gram1_checked box10562_6_gram8_checked

def box10562_6 : CoherenceTree 12 := .box box10562_6_gram0

theorem box10562_6_checked : box10562_6.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10562_6_gram0)
    box10562_6_start_eq box10562_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
