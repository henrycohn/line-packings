module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10562_3_start : Option (Grid 12) := box10562_3_startRows.map Grid.ofRows
private theorem box10562_3_start_eq : (some (angleStart row10562Pattern row10562Cuts (204896190859312, 205265626766245))) = box10562_3_start := by decide +kernel

private def box10562_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260))).map Grid.toRows)
private def box10562_3_gram0_run0 : Option (Grid 12) := box10562_3_gram0_run0Rows.map Grid.ofRows
private theorem box10562_3_gram0_run0_eq : (box10562_3_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260)) = box10562_3_gram0_run0 := by decide +kernel

private theorem box10562_3_gram0_run : box10562_3_start.bind (run row10562Orientation.signs 6 0x213072a842a8658260323260) = box10562_3_gram0_run0 :=
  box10562_3_gram0_run0_eq

private def box10562_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram0_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box10562_3_gram0_left : Option (Grid 12) := box10562_3_gram0_leftRows.map Grid.ofRows
private theorem box10562_3_gram0_left_eq : splitChild? row10562Orientation.signs box10562_3_gram0_run0 0 0 4 7 (-111046945961444) false = box10562_3_gram0_left := by decide +kernel

private def box10562_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram0_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box10562_3_gram0_right : Option (Grid 12) := box10562_3_gram0_rightRows.map Grid.ofRows
private theorem box10562_3_gram0_right_eq : splitChild? row10562Orientation.signs box10562_3_gram0_run0 0 0 4 7 (-111046945961444) true = box10562_3_gram0_right := by decide +kernel

private def box10562_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram0_left.bind (run row10562Orientation.signs 22 0x65b885b665b885b665b885b665b885b665b885b665b885b6438065b885b640314380403165b8648785b64371))).map Grid.toRows)
private def box10562_3_gram1_run0 : Option (Grid 12) := box10562_3_gram1_run0Rows.map Grid.ofRows
private theorem box10562_3_gram1_run0_eq : (box10562_3_gram0_left.bind (run row10562Orientation.signs 22 0x65b885b665b885b665b885b665b885b665b885b665b885b6438065b885b640314380403165b8648785b64371)) = box10562_3_gram1_run0 := by decide +kernel

private theorem box10562_3_gram1_run : box10562_3_gram0_left.bind (run row10562Orientation.signs 22 0x65b885b665b885b665b885b665b885b665b885b665b885b6438065b885b640314380403165b8648785b64371) = box10562_3_gram1_run0 :=
  box10562_3_gram1_run0_eq

private def box10562_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram1_run0 0 0 3 4 (90063645890143) false).map Grid.toRows)
private def box10562_3_gram1_left : Option (Grid 12) := box10562_3_gram1_leftRows.map Grid.ofRows
private theorem box10562_3_gram1_left_eq : splitChild? row10562Orientation.signs box10562_3_gram1_run0 0 0 3 4 (90063645890143) false = box10562_3_gram1_left := by decide +kernel

private def box10562_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram1_run0 0 0 3 4 (90063645890143) true).map Grid.toRows)
private def box10562_3_gram1_right : Option (Grid 12) := box10562_3_gram1_rightRows.map Grid.ofRows
private theorem box10562_3_gram1_right_eq : splitChild? row10562Orientation.signs box10562_3_gram1_run0 0 0 3 4 (90063645890143) true = box10562_3_gram1_right := by decide +kernel

private def box10562_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram1_left.bind (run row10562Orientation.signs 32 0x312021833210218332402130421032102183814340314380425032402130421040315480438032604250213060846483804350825062603240314380326085b6608464834031))).map Grid.toRows)
private def box10562_3_gram2_run0 : Option (Grid 12) := box10562_3_gram2_run0Rows.map Grid.ofRows
private theorem box10562_3_gram2_run0_eq : (box10562_3_gram1_left.bind (run row10562Orientation.signs 32 0x312021833210218332402130421032102183814340314380425032402130421040315480438032604250213060846483804350825062603240314380326085b6608464834031)) = box10562_3_gram2_run0 := by decide +kernel

private def box10562_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram2_run0.bind (run row10562Orientation.signs 3 0x312021833210))).map Grid.toRows)
private def box10562_3_gram2_run32 : Option (Grid 12) := box10562_3_gram2_run32Rows.map Grid.ofRows
private theorem box10562_3_gram2_run32_eq : (box10562_3_gram2_run0.bind (run row10562Orientation.signs 3 0x312021833210)) = box10562_3_gram2_run32 := by decide +kernel

private theorem box10562_3_gram2_run : box10562_3_gram1_left.bind (run row10562Orientation.signs 35 0x312021833210218332402130421032102183814340314380425032402130421040315480438032604250213060846483804350825062603240314380326085b6608464834031) = box10562_3_gram2_run32 :=
  run_from_eq row10562Orientation.signs 32 3 0x312021833210218332402130421032102183814340314380425032402130421040315480438032604250213060846483804350825062603240314380326085b6608464834031 box10562_3_gram2_run0_eq (box10562_3_gram2_run32_eq)

def box10562_3_gram2 : Tree 12 := .close 35 0x312021833210218332402130421032102183814340314380425032402130421040315480438032604250213060846483804350825062603240314380326085b6608464834031
private theorem box10562_3_gram2_checked : box10562_3_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_3_gram2_run (by decide +kernel)

private def box10562_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram1_right.bind (run row10562Orientation.signs 18 0x408280424231425021304210321021878743814350825062403172304310608470434031))).map Grid.toRows)
private def box10562_3_gram3_run0 : Option (Grid 12) := box10562_3_gram3_run0Rows.map Grid.ofRows
private theorem box10562_3_gram3_run0_eq : (box10562_3_gram1_right.bind (run row10562Orientation.signs 18 0x408280424231425021304210321021878743814350825062403172304310608470434031)) = box10562_3_gram3_run0 := by decide +kernel

private theorem box10562_3_gram3_run : box10562_3_gram1_right.bind (run row10562Orientation.signs 18 0x408280424231425021304210321021878743814350825062403172304310608470434031) = box10562_3_gram3_run0 :=
  box10562_3_gram3_run0_eq

def box10562_3_gram3 : Tree 12 := .close 18 0x408280424231425021304210321021878743814350825062403172304310608470434031
private theorem box10562_3_gram3_checked : box10562_3_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_3_gram3_run (by decide +kernel)

def box10562_3_gram1 : Tree 12 := .split 22 0x65b885b665b885b665b885b665b885b665b885b665b885b6438065b885b640314380403165b8648785b64371 3 4 (90063645890143) box10562_3_gram2 box10562_3_gram3
private theorem box10562_3_gram1_checked : box10562_3_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_3_gram1_run box10562_3_gram1_left_eq box10562_3_gram1_right_eq box10562_3_gram2_checked box10562_3_gram3_checked

private def box10562_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b665b885b665b885b64380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031431065b885b64031438065b885b64031))).map Grid.toRows)
private def box10562_3_gram4_run0 : Option (Grid 12) := box10562_3_gram4_run0Rows.map Grid.ofRows
private theorem box10562_3_gram4_run0_eq : (box10562_3_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b665b885b665b885b64380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031431065b885b64031438065b885b64031)) = box10562_3_gram4_run0 := by decide +kernel

private def box10562_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram4_run0.bind (run row10562Orientation.signs 2 0x65b885b6))).map Grid.toRows)
private def box10562_3_gram4_run32 : Option (Grid 12) := box10562_3_gram4_run32Rows.map Grid.ofRows
private theorem box10562_3_gram4_run32_eq : (box10562_3_gram4_run0.bind (run row10562Orientation.signs 2 0x65b885b6)) = box10562_3_gram4_run32 := by decide +kernel

private theorem box10562_3_gram4_run : box10562_3_gram0_right.bind (run row10562Orientation.signs 34 0x65b885b665b885b665b885b64380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031431065b885b64031438065b885b64031) = box10562_3_gram4_run32 :=
  run_from_eq row10562Orientation.signs 32 2 0x65b885b665b885b665b885b64380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031431065b885b64031438065b885b64031 box10562_3_gram4_run0_eq (box10562_3_gram4_run32_eq)

private def box10562_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram4_run32 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10562_3_gram4_left : Option (Grid 12) := box10562_3_gram4_leftRows.map Grid.ofRows
private theorem box10562_3_gram4_left_eq : splitChild? row10562Orientation.signs box10562_3_gram4_run32 0 0 3 4 (90148770763226) false = box10562_3_gram4_left := by decide +kernel

private def box10562_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_3_gram4_run32 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10562_3_gram4_right : Option (Grid 12) := box10562_3_gram4_rightRows.map Grid.ofRows
private theorem box10562_3_gram4_right_eq : splitChild? row10562Orientation.signs box10562_3_gram4_run32 0 0 3 4 (90148770763226) true = box10562_3_gram4_right := by decide +kernel

private def box10562_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram4_left.bind (run row10562Orientation.signs 32 0x312021833210218332402130421032102183403143804250324021304210803140315480438032604250213085b6608464838143804350825062603240314380326065b885b6608464834031))).map Grid.toRows)
private def box10562_3_gram5_run0 : Option (Grid 12) := box10562_3_gram5_run0Rows.map Grid.ofRows
private theorem box10562_3_gram5_run0_eq : (box10562_3_gram4_left.bind (run row10562Orientation.signs 32 0x312021833210218332402130421032102183403143804250324021304210803140315480438032604250213085b6608464838143804350825062603240314380326065b885b6608464834031)) = box10562_3_gram5_run0 := by decide +kernel

private def box10562_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram5_run0.bind (run row10562Orientation.signs 6 0x312021833210218332402130))).map Grid.toRows)
private def box10562_3_gram5_run32 : Option (Grid 12) := box10562_3_gram5_run32Rows.map Grid.ofRows
private theorem box10562_3_gram5_run32_eq : (box10562_3_gram5_run0.bind (run row10562Orientation.signs 6 0x312021833210218332402130)) = box10562_3_gram5_run32 := by decide +kernel

private theorem box10562_3_gram5_run : box10562_3_gram4_left.bind (run row10562Orientation.signs 38 0x312021833210218332402130421032102183403143804250324021304210803140315480438032604250213085b6608464838143804350825062603240314380326065b885b6608464834031) = box10562_3_gram5_run32 :=
  run_from_eq row10562Orientation.signs 32 6 0x312021833210218332402130421032102183403143804250324021304210803140315480438032604250213085b6608464838143804350825062603240314380326065b885b6608464834031 box10562_3_gram5_run0_eq (box10562_3_gram5_run32_eq)

def box10562_3_gram5 : Tree 12 := .close 38 0x312021833210218332402130421032102183403143804250324021304210803140315480438032604250213085b6608464838143804350825062603240314380326065b885b6608464834031
private theorem box10562_3_gram5_checked : box10562_3_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_3_gram5_run (by decide +kernel)

private def box10562_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_3_gram4_right.bind (run row10562Orientation.signs 14 0x42808210421021838143804342313240431042104031326043104031))).map Grid.toRows)
private def box10562_3_gram6_run0 : Option (Grid 12) := box10562_3_gram6_run0Rows.map Grid.ofRows
private theorem box10562_3_gram6_run0_eq : (box10562_3_gram4_right.bind (run row10562Orientation.signs 14 0x42808210421021838143804342313240431042104031326043104031)) = box10562_3_gram6_run0 := by decide +kernel

private theorem box10562_3_gram6_run : box10562_3_gram4_right.bind (run row10562Orientation.signs 14 0x42808210421021838143804342313240431042104031326043104031) = box10562_3_gram6_run0 :=
  box10562_3_gram6_run0_eq

def box10562_3_gram6 : Tree 12 := .close 14 0x42808210421021838143804342313240431042104031326043104031
private theorem box10562_3_gram6_checked : box10562_3_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_3_gram6_run (by decide +kernel)

def box10562_3_gram4 : Tree 12 := .split 34 0x65b885b665b885b665b885b64380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031431065b885b64031438065b885b64031 3 4 (90148770763226) box10562_3_gram5 box10562_3_gram6
private theorem box10562_3_gram4_checked : box10562_3_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_3_gram4_run box10562_3_gram4_left_eq box10562_3_gram4_right_eq box10562_3_gram5_checked box10562_3_gram6_checked

def box10562_3_gram0 : Tree 12 := .split 6 0x213072a842a8658260323260 4 7 (-111046945961444) box10562_3_gram1 box10562_3_gram4
private theorem box10562_3_gram0_checked : box10562_3_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_3_start = true :=
  Tree.checkToFrom_split_eq box10562_3_gram0_run box10562_3_gram0_left_eq box10562_3_gram0_right_eq box10562_3_gram1_checked box10562_3_gram4_checked

def box10562_3 : CoherenceTree 12 := .box box10562_3_gram0

theorem box10562_3_checked : box10562_3.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10562_3_gram0)
    box10562_3_start_eq box10562_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
