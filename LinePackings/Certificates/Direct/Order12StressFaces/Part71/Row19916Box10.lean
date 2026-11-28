module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19916_10_start : Option (Grid 12) := box19916_10_startRows.map Grid.ofRows
private theorem box19916_10_start_eq : (some (angleStart row19916Pattern row19916Cuts (207482242207841, 207851678114774))) = box19916_10_start := by decide +kernel

private def box19916_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_start.bind (run row19916Orientation.signs 17 0x21532130321021303210215321303210b6a8b175756381532153ba71326021303210))).map Grid.toRows)
private def box19916_10_gram0_run0 : Option (Grid 12) := box19916_10_gram0_run0Rows.map Grid.ofRows
private theorem box19916_10_gram0_run0_eq : (box19916_10_start.bind (run row19916Orientation.signs 17 0x21532130321021303210215321303210b6a8b175756381532153ba71326021303210)) = box19916_10_gram0_run0 := by decide +kernel

private theorem box19916_10_gram0_run : box19916_10_start.bind (run row19916Orientation.signs 17 0x21532130321021303210215321303210b6a8b175756381532153ba71326021303210) = box19916_10_gram0_run0 :=
  box19916_10_gram0_run0_eq

private def box19916_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram0_run0 0 0 1 9 (116128698489512) false).map Grid.toRows)
private def box19916_10_gram0_left : Option (Grid 12) := box19916_10_gram0_leftRows.map Grid.ofRows
private theorem box19916_10_gram0_left_eq : splitChild? row19916Orientation.signs box19916_10_gram0_run0 0 0 1 9 (116128698489512) false = box19916_10_gram0_left := by decide +kernel

private def box19916_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram0_run0 0 0 1 9 (116128698489512) true).map Grid.toRows)
private def box19916_10_gram0_right : Option (Grid 12) := box19916_10_gram0_rightRows.map Grid.ofRows
private theorem box19916_10_gram0_right_eq : splitChild? row19916Orientation.signs box19916_10_gram0_run0 0 0 1 9 (116128698489512) true = box19916_10_gram0_right := by decide +kernel

private def box19916_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram0_left.bind (run row19916Orientation.signs 13 0x81b7819671b561b5619464a391b2b192653292b1b29121303210))).map Grid.toRows)
private def box19916_10_gram1_run0 : Option (Grid 12) := box19916_10_gram1_run0Rows.map Grid.ofRows
private theorem box19916_10_gram1_run0_eq : (box19916_10_gram0_left.bind (run row19916Orientation.signs 13 0x81b7819671b561b5619464a391b2b192653292b1b29121303210)) = box19916_10_gram1_run0 := by decide +kernel

private theorem box19916_10_gram1_run : box19916_10_gram0_left.bind (run row19916Orientation.signs 13 0x81b7819671b561b5619464a391b2b192653292b1b29121303210) = box19916_10_gram1_run0 :=
  box19916_10_gram1_run0_eq

def box19916_10_gram1 : Tree 12 := .close 13 0x81b7819671b561b5619464a391b2b192653292b1b29121303210
private theorem box19916_10_gram1_checked : box19916_10_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_10_gram1_run (by decide +kernel)

private def box19916_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram0_right.bind (run row19916Orientation.signs 14 0x3210b265215361526532213032102153603221303210215321303210))).map Grid.toRows)
private def box19916_10_gram2_run0 : Option (Grid 12) := box19916_10_gram2_run0Rows.map Grid.ofRows
private theorem box19916_10_gram2_run0_eq : (box19916_10_gram0_right.bind (run row19916Orientation.signs 14 0x3210b265215361526532213032102153603221303210215321303210)) = box19916_10_gram2_run0 := by decide +kernel

private theorem box19916_10_gram2_run : box19916_10_gram0_right.bind (run row19916Orientation.signs 14 0x3210b265215361526532213032102153603221303210215321303210) = box19916_10_gram2_run0 :=
  box19916_10_gram2_run0_eq

private def box19916_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram2_run0 0 0 1 8 (117061413710058) false).map Grid.toRows)
private def box19916_10_gram2_left : Option (Grid 12) := box19916_10_gram2_leftRows.map Grid.ofRows
private theorem box19916_10_gram2_left_eq : splitChild? row19916Orientation.signs box19916_10_gram2_run0 0 0 1 8 (117061413710058) false = box19916_10_gram2_left := by decide +kernel

private def box19916_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram2_run0 0 0 1 8 (117061413710058) true).map Grid.toRows)
private def box19916_10_gram2_right : Option (Grid 12) := box19916_10_gram2_rightRows.map Grid.ofRows
private theorem box19916_10_gram2_right_eq : splitChild? row19916Orientation.signs box19916_10_gram2_run0 0 0 1 8 (117061413710058) true = box19916_10_gram2_right := by decide +kernel

private theorem box19916_10_gram3_run : box19916_10_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_10_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_10_gram2_left

private def box19916_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram2_left 0 0 1 9 (161990188302143) false).map Grid.toRows)
private def box19916_10_gram3_left : Option (Grid 12) := box19916_10_gram3_leftRows.map Grid.ofRows
private theorem box19916_10_gram3_left_eq : splitChild? row19916Orientation.signs box19916_10_gram2_left 0 0 1 9 (161990188302143) false = box19916_10_gram3_left := by decide +kernel

private def box19916_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram2_left 0 0 1 9 (161990188302143) true).map Grid.toRows)
private def box19916_10_gram3_right : Option (Grid 12) := box19916_10_gram3_rightRows.map Grid.ofRows
private theorem box19916_10_gram3_right_eq : splitChild? row19916Orientation.signs box19916_10_gram2_left 0 0 1 9 (161990188302143) true = box19916_10_gram3_right := by decide +kernel

private def box19916_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram3_left.bind (run row19916Orientation.signs 4 0x3120216332616198))).map Grid.toRows)
private def box19916_10_gram4_run0 : Option (Grid 12) := box19916_10_gram4_run0Rows.map Grid.ofRows
private theorem box19916_10_gram4_run0_eq : (box19916_10_gram3_left.bind (run row19916Orientation.signs 4 0x3120216332616198)) = box19916_10_gram4_run0 := by decide +kernel

private theorem box19916_10_gram4_run : box19916_10_gram3_left.bind (run row19916Orientation.signs 4 0x3120216332616198) = box19916_10_gram4_run0 :=
  box19916_10_gram4_run0_eq

def box19916_10_gram4 : Tree 12 := .close 4 0x3120216332616198
private theorem box19916_10_gram4_checked : box19916_10_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_10_gram4_run (by decide +kernel)

private theorem box19916_10_gram5_run : box19916_10_gram3_right.bind (run row19916Orientation.signs 0 0x0) = box19916_10_gram3_right :=
  run_from_zero row19916Orientation.signs 0 box19916_10_gram3_right

private def box19916_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram3_right 0 0 1 8 (72829797055200) false).map Grid.toRows)
private def box19916_10_gram5_left : Option (Grid 12) := box19916_10_gram5_leftRows.map Grid.ofRows
private theorem box19916_10_gram5_left_eq : splitChild? row19916Orientation.signs box19916_10_gram3_right 0 0 1 8 (72829797055200) false = box19916_10_gram5_left := by decide +kernel

private def box19916_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram3_right 0 0 1 8 (72829797055200) true).map Grid.toRows)
private def box19916_10_gram5_right : Option (Grid 12) := box19916_10_gram5_rightRows.map Grid.ofRows
private theorem box19916_10_gram5_right_eq : splitChild? row19916Orientation.signs box19916_10_gram3_right 0 0 1 8 (72829797055200) true = box19916_10_gram5_right := by decide +kernel

private def box19916_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram5_left.bind (run row19916Orientation.signs 4 0x3120216332616183))).map Grid.toRows)
private def box19916_10_gram6_run0 : Option (Grid 12) := box19916_10_gram6_run0Rows.map Grid.ofRows
private theorem box19916_10_gram6_run0_eq : (box19916_10_gram5_left.bind (run row19916Orientation.signs 4 0x3120216332616183)) = box19916_10_gram6_run0 := by decide +kernel

private theorem box19916_10_gram6_run : box19916_10_gram5_left.bind (run row19916Orientation.signs 4 0x3120216332616183) = box19916_10_gram6_run0 :=
  box19916_10_gram6_run0_eq

def box19916_10_gram6 : Tree 12 := .close 4 0x3120216332616183
private theorem box19916_10_gram6_checked : box19916_10_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_10_gram6_run (by decide +kernel)

private def box19916_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram5_right.bind (run row19916Orientation.signs 10 0x8163632121303210216361322130321021636198))).map Grid.toRows)
private def box19916_10_gram7_run0 : Option (Grid 12) := box19916_10_gram7_run0Rows.map Grid.ofRows
private theorem box19916_10_gram7_run0_eq : (box19916_10_gram5_right.bind (run row19916Orientation.signs 10 0x8163632121303210216361322130321021636198)) = box19916_10_gram7_run0 := by decide +kernel

private theorem box19916_10_gram7_run : box19916_10_gram5_right.bind (run row19916Orientation.signs 10 0x8163632121303210216361322130321021636198) = box19916_10_gram7_run0 :=
  box19916_10_gram7_run0_eq

def box19916_10_gram7 : Tree 12 := .close 10 0x8163632121303210216361322130321021636198
private theorem box19916_10_gram7_checked : box19916_10_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box19916_10_gram7_run (by decide +kernel)

def box19916_10_gram5 : Tree 12 := .split 0 0x0 1 8 (72829797055200) box19916_10_gram6 box19916_10_gram7
private theorem box19916_10_gram5_checked : box19916_10_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_10_gram5_run box19916_10_gram5_left_eq box19916_10_gram5_right_eq box19916_10_gram6_checked box19916_10_gram7_checked

def box19916_10_gram3 : Tree 12 := .split 0 0x0 1 9 (161990188302143) box19916_10_gram4 box19916_10_gram5
private theorem box19916_10_gram3_checked : box19916_10_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_10_gram3_run box19916_10_gram3_left_eq box19916_10_gram3_right_eq box19916_10_gram4_checked box19916_10_gram5_checked

private def box19916_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram2_right.bind (run row19916Orientation.signs 2 0x95868510))).map Grid.toRows)
private def box19916_10_gram8_run0 : Option (Grid 12) := box19916_10_gram8_run0Rows.map Grid.ofRows
private theorem box19916_10_gram8_run0_eq : (box19916_10_gram2_right.bind (run row19916Orientation.signs 2 0x95868510)) = box19916_10_gram8_run0 := by decide +kernel

private theorem box19916_10_gram8_run : box19916_10_gram2_right.bind (run row19916Orientation.signs 2 0x95868510) = box19916_10_gram8_run0 :=
  box19916_10_gram8_run0_eq

private def box19916_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram8_run0 0 0 1 9 (161990188302143) false).map Grid.toRows)
private def box19916_10_gram8_left : Option (Grid 12) := box19916_10_gram8_leftRows.map Grid.ofRows
private theorem box19916_10_gram8_left_eq : splitChild? row19916Orientation.signs box19916_10_gram8_run0 0 0 1 9 (161990188302143) false = box19916_10_gram8_left := by decide +kernel

private def box19916_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram8_run0 0 0 1 9 (161990188302143) true).map Grid.toRows)
private def box19916_10_gram8_right : Option (Grid 12) := box19916_10_gram8_rightRows.map Grid.ofRows
private theorem box19916_10_gram8_right_eq : splitChild? row19916Orientation.signs box19916_10_gram8_run0 0 0 1 9 (161990188302143) true = box19916_10_gram8_right := by decide +kernel

private def box19916_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram8_left.bind (run row19916Orientation.signs 25 0x918393629352329193819541543192312130321081b921b99385b265b19295326532439193812130321081b921b9b198b192))).map Grid.toRows)
private def box19916_10_gram9_run0 : Option (Grid 12) := box19916_10_gram9_run0Rows.map Grid.ofRows
private theorem box19916_10_gram9_run0_eq : (box19916_10_gram8_left.bind (run row19916Orientation.signs 25 0x918393629352329193819541543192312130321081b921b99385b265b19295326532439193812130321081b921b9b198b192)) = box19916_10_gram9_run0 := by decide +kernel

private theorem box19916_10_gram9_run : box19916_10_gram8_left.bind (run row19916Orientation.signs 25 0x918393629352329193819541543192312130321081b921b99385b265b19295326532439193812130321081b921b9b198b192) = box19916_10_gram9_run0 :=
  box19916_10_gram9_run0_eq

def box19916_10_gram9 : Tree 12 := .close 25 0x918393629352329193819541543192312130321081b921b99385b265b19295326532439193812130321081b921b9b198b192
private theorem box19916_10_gram9_checked : box19916_10_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box19916_10_gram9_run (by decide +kernel)

private def box19916_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram8_right.bind (run row19916Orientation.signs 5 0x95415431903143919341))).map Grid.toRows)
private def box19916_10_gram10_run0 : Option (Grid 12) := box19916_10_gram10_run0Rows.map Grid.ofRows
private theorem box19916_10_gram10_run0_eq : (box19916_10_gram8_right.bind (run row19916Orientation.signs 5 0x95415431903143919341)) = box19916_10_gram10_run0 := by decide +kernel

private theorem box19916_10_gram10_run : box19916_10_gram8_right.bind (run row19916Orientation.signs 5 0x95415431903143919341) = box19916_10_gram10_run0 :=
  box19916_10_gram10_run0_eq

private def box19916_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram10_run0 0 0 1 8 (161293030364916) false).map Grid.toRows)
private def box19916_10_gram10_left : Option (Grid 12) := box19916_10_gram10_leftRows.map Grid.ofRows
private theorem box19916_10_gram10_left_eq : splitChild? row19916Orientation.signs box19916_10_gram10_run0 0 0 1 8 (161293030364916) false = box19916_10_gram10_left := by decide +kernel

private def box19916_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_10_gram10_run0 0 0 1 8 (161293030364916) true).map Grid.toRows)
private def box19916_10_gram10_right : Option (Grid 12) := box19916_10_gram10_rightRows.map Grid.ofRows
private theorem box19916_10_gram10_right_eq : splitChild? row19916Orientation.signs box19916_10_gram10_run0 0 0 1 8 (161293030364916) true = box19916_10_gram10_right := by decide +kernel

private def box19916_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram10_left.bind (run row19916Orientation.signs 25 0x1063603232616321213032106198918321639352613295412130321054632163645343816120649861986098849193818031))).map Grid.toRows)
private def box19916_10_gram11_run0 : Option (Grid 12) := box19916_10_gram11_run0Rows.map Grid.ofRows
private theorem box19916_10_gram11_run0_eq : (box19916_10_gram10_left.bind (run row19916Orientation.signs 25 0x1063603232616321213032106198918321639352613295412130321054632163645343816120649861986098849193818031)) = box19916_10_gram11_run0 := by decide +kernel

private theorem box19916_10_gram11_run : box19916_10_gram10_left.bind (run row19916Orientation.signs 25 0x1063603232616321213032106198918321639352613295412130321054632163645343816120649861986098849193818031) = box19916_10_gram11_run0 :=
  box19916_10_gram11_run0_eq

def box19916_10_gram11 : Tree 12 := .close 25 0x1063603232616321213032106198918321639352613295412130321054632163645343816120649861986098849193818031
private theorem box19916_10_gram11_checked : box19916_10_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box19916_10_gram11_run (by decide +kernel)

private def box19916_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_10_gram10_right.bind (run row19916Orientation.signs 16 0x8694849364539352436195416498619861855493953284914391938185318431))).map Grid.toRows)
private def box19916_10_gram12_run0 : Option (Grid 12) := box19916_10_gram12_run0Rows.map Grid.ofRows
private theorem box19916_10_gram12_run0_eq : (box19916_10_gram10_right.bind (run row19916Orientation.signs 16 0x8694849364539352436195416498619861855493953284914391938185318431)) = box19916_10_gram12_run0 := by decide +kernel

private theorem box19916_10_gram12_run : box19916_10_gram10_right.bind (run row19916Orientation.signs 16 0x8694849364539352436195416498619861855493953284914391938185318431) = box19916_10_gram12_run0 :=
  box19916_10_gram12_run0_eq

def box19916_10_gram12 : Tree 12 := .close 16 0x8694849364539352436195416498619861855493953284914391938185318431
private theorem box19916_10_gram12_checked : box19916_10_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box19916_10_gram12_run (by decide +kernel)

def box19916_10_gram10 : Tree 12 := .split 5 0x95415431903143919341 1 8 (161293030364916) box19916_10_gram11 box19916_10_gram12
private theorem box19916_10_gram10_checked : box19916_10_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box19916_10_gram10_run box19916_10_gram10_left_eq box19916_10_gram10_right_eq box19916_10_gram11_checked box19916_10_gram12_checked

def box19916_10_gram8 : Tree 12 := .split 2 0x95868510 1 9 (161990188302143) box19916_10_gram9 box19916_10_gram10
private theorem box19916_10_gram8_checked : box19916_10_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_10_gram8_run box19916_10_gram8_left_eq box19916_10_gram8_right_eq box19916_10_gram9_checked box19916_10_gram10_checked

def box19916_10_gram2 : Tree 12 := .split 14 0x3210b265215361526532213032102153603221303210215321303210 1 8 (117061413710058) box19916_10_gram3 box19916_10_gram8
private theorem box19916_10_gram2_checked : box19916_10_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_10_gram2_run box19916_10_gram2_left_eq box19916_10_gram2_right_eq box19916_10_gram3_checked box19916_10_gram8_checked

def box19916_10_gram0 : Tree 12 := .split 17 0x21532130321021303210215321303210b6a8b175756381532153ba71326021303210 1 9 (116128698489512) box19916_10_gram1 box19916_10_gram2
private theorem box19916_10_gram0_checked : box19916_10_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_10_start = true :=
  Tree.checkToFrom_split_eq box19916_10_gram0_run box19916_10_gram0_left_eq box19916_10_gram0_right_eq box19916_10_gram1_checked box19916_10_gram2_checked

def box19916_10 : CoherenceTree 12 := .box box19916_10_gram0

theorem box19916_10_checked : box19916_10.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19916_10_gram0)
    box19916_10_start_eq box19916_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
