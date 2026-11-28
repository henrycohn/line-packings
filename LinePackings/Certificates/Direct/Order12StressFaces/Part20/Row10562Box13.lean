module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10562_13_start : Option (Grid 12) := box10562_13_startRows.map Grid.ofRows
private theorem box10562_13_start_eq : (some (angleStart row10562Pattern row10562Cuts (208590549928640, 208959985835573))) = box10562_13_start := by decide +kernel

private def box10562_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_start.bind (run row10562Orientation.signs 8 0xa387213098b487a39063658260323260))).map Grid.toRows)
private def box10562_13_gram0_run0 : Option (Grid 12) := box10562_13_gram0_run0Rows.map Grid.ofRows
private theorem box10562_13_gram0_run0_eq : (box10562_13_start.bind (run row10562Orientation.signs 8 0xa387213098b487a39063658260323260)) = box10562_13_gram0_run0 := by decide +kernel

private theorem box10562_13_gram0_run : box10562_13_start.bind (run row10562Orientation.signs 8 0xa387213098b487a39063658260323260) = box10562_13_gram0_run0 :=
  box10562_13_gram0_run0_eq

private def box10562_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram0_run0 0 0 4 7 (-117483182989367) false).map Grid.toRows)
private def box10562_13_gram0_left : Option (Grid 12) := box10562_13_gram0_leftRows.map Grid.ofRows
private theorem box10562_13_gram0_left_eq : splitChild? row10562Orientation.signs box10562_13_gram0_run0 0 0 4 7 (-117483182989367) false = box10562_13_gram0_left := by decide +kernel

private def box10562_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram0_run0 0 0 4 7 (-117483182989367) true).map Grid.toRows)
private def box10562_13_gram0_right : Option (Grid 12) := box10562_13_gram0_rightRows.map Grid.ofRows
private theorem box10562_13_gram0_right_eq : splitChild? row10562Orientation.signs box10562_13_gram0_run0 0 0 4 7 (-117483182989367) true = box10562_13_gram0_right := by decide +kernel

private def box10562_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram0_left.bind (run row10562Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10562_13_gram1_run0 : Option (Grid 12) := box10562_13_gram1_run0Rows.map Grid.ofRows
private theorem box10562_13_gram1_run0_eq : (box10562_13_gram0_left.bind (run row10562Orientation.signs 1 0x6487)) = box10562_13_gram1_run0 := by decide +kernel

private theorem box10562_13_gram1_run : box10562_13_gram0_left.bind (run row10562Orientation.signs 1 0x6487) = box10562_13_gram1_run0 :=
  box10562_13_gram1_run0_eq

private def box10562_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram1_run0 0 0 3 4 (89427205032371) false).map Grid.toRows)
private def box10562_13_gram1_left : Option (Grid 12) := box10562_13_gram1_leftRows.map Grid.ofRows
private theorem box10562_13_gram1_left_eq : splitChild? row10562Orientation.signs box10562_13_gram1_run0 0 0 3 4 (89427205032371) false = box10562_13_gram1_left := by decide +kernel

private def box10562_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram1_run0 0 0 3 4 (89427205032371) true).map Grid.toRows)
private def box10562_13_gram1_right : Option (Grid 12) := box10562_13_gram1_rightRows.map Grid.ofRows
private theorem box10562_13_gram1_right_eq : splitChild? row10562Orientation.signs box10562_13_gram1_run0 0 0 3 4 (89427205032371) true = box10562_13_gram1_right := by decide +kernel

private def box10562_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram1_left.bind (run row10562Orientation.signs 13 0x6032438032606084804340314380804360324031438032604031))).map Grid.toRows)
private def box10562_13_gram2_run0 : Option (Grid 12) := box10562_13_gram2_run0Rows.map Grid.ofRows
private theorem box10562_13_gram2_run0_eq : (box10562_13_gram1_left.bind (run row10562Orientation.signs 13 0x6032438032606084804340314380804360324031438032604031)) = box10562_13_gram2_run0 := by decide +kernel

private theorem box10562_13_gram2_run : box10562_13_gram1_left.bind (run row10562Orientation.signs 13 0x6032438032606084804340314380804360324031438032604031) = box10562_13_gram2_run0 :=
  box10562_13_gram2_run0_eq

private def box10562_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram2_run0 0 0 4 7 (-144958591417598) false).map Grid.toRows)
private def box10562_13_gram2_left : Option (Grid 12) := box10562_13_gram2_leftRows.map Grid.ofRows
private theorem box10562_13_gram2_left_eq : splitChild? row10562Orientation.signs box10562_13_gram2_run0 0 0 4 7 (-144958591417598) false = box10562_13_gram2_left := by decide +kernel

private def box10562_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram2_run0 0 0 4 7 (-144958591417598) true).map Grid.toRows)
private def box10562_13_gram2_right : Option (Grid 12) := box10562_13_gram2_rightRows.map Grid.ofRows
private theorem box10562_13_gram2_right_eq : splitChild? row10562Orientation.signs box10562_13_gram2_run0 0 0 4 7 (-144958591417598) true = box10562_13_gram2_right := by decide +kernel

private def box10562_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram2_left.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_13_gram3_run0 : Option (Grid 12) := box10562_13_gram3_run0Rows.map Grid.ofRows
private theorem box10562_13_gram3_run0_eq : (box10562_13_gram2_left.bind (run row10562Orientation.signs 1 0x7043)) = box10562_13_gram3_run0 := by decide +kernel

private theorem box10562_13_gram3_run : box10562_13_gram2_left.bind (run row10562Orientation.signs 1 0x7043) = box10562_13_gram3_run0 :=
  box10562_13_gram3_run0_eq

def box10562_13_gram3 : Tree 12 := .close 1 0x7043
private theorem box10562_13_gram3_checked : box10562_13_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram3_run (by decide +kernel)

private def box10562_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram2_right.bind (run row10562Orientation.signs 15 0x85baba8585baba8585baba8585baba8585baba85a041a8b5ba94a9749874))).map Grid.toRows)
private def box10562_13_gram4_run0 : Option (Grid 12) := box10562_13_gram4_run0Rows.map Grid.ofRows
private theorem box10562_13_gram4_run0_eq : (box10562_13_gram2_right.bind (run row10562Orientation.signs 15 0x85baba8585baba8585baba8585baba8585baba85a041a8b5ba94a9749874)) = box10562_13_gram4_run0 := by decide +kernel

private theorem box10562_13_gram4_run : box10562_13_gram2_right.bind (run row10562Orientation.signs 15 0x85baba8585baba8585baba8585baba8585baba85a041a8b5ba94a9749874) = box10562_13_gram4_run0 :=
  box10562_13_gram4_run0_eq

private def box10562_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram4_run0 0 0 3 4 (72373856580236) false).map Grid.toRows)
private def box10562_13_gram4_left : Option (Grid 12) := box10562_13_gram4_leftRows.map Grid.ofRows
private theorem box10562_13_gram4_left_eq : splitChild? row10562Orientation.signs box10562_13_gram4_run0 0 0 3 4 (72373856580236) false = box10562_13_gram4_left := by decide +kernel

private def box10562_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram4_run0 0 0 3 4 (72373856580236) true).map Grid.toRows)
private def box10562_13_gram4_right : Option (Grid 12) := box10562_13_gram4_rightRows.map Grid.ofRows
private theorem box10562_13_gram4_right_eq : splitChild? row10562Orientation.signs box10562_13_gram4_run0 0 0 3 4 (72373856580236) true = box10562_13_gram4_right := by decide +kernel

private def box10562_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram4_left.bind (run row10562Orientation.signs 2 0x30414083))).map Grid.toRows)
private def box10562_13_gram5_run0 : Option (Grid 12) := box10562_13_gram5_run0Rows.map Grid.ofRows
private theorem box10562_13_gram5_run0_eq : (box10562_13_gram4_left.bind (run row10562Orientation.signs 2 0x30414083)) = box10562_13_gram5_run0 := by decide +kernel

private theorem box10562_13_gram5_run : box10562_13_gram4_left.bind (run row10562Orientation.signs 2 0x30414083) = box10562_13_gram5_run0 :=
  box10562_13_gram5_run0_eq

def box10562_13_gram5 : Tree 12 := .close 2 0x30414083
private theorem box10562_13_gram5_checked : box10562_13_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram5_run (by decide +kernel)

private def box10562_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram4_right.bind (run row10562Orientation.signs 32 0x43214280213032104283218321303210218332402130423142a0324021304210a0b5b0a5326042502130a087b0435082506260323260a097b08690a4b3849084608487438143a043804370434031))).map Grid.toRows)
private def box10562_13_gram6_run0 : Option (Grid 12) := box10562_13_gram6_run0Rows.map Grid.ofRows
private theorem box10562_13_gram6_run0_eq : (box10562_13_gram4_right.bind (run row10562Orientation.signs 32 0x43214280213032104283218321303210218332402130423142a0324021304210a0b5b0a5326042502130a087b0435082506260323260a097b08690a4b3849084608487438143a043804370434031)) = box10562_13_gram6_run0 := by decide +kernel

private def box10562_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram6_run0.bind (run row10562Orientation.signs 7 0x4321428021303210428321832130))).map Grid.toRows)
private def box10562_13_gram6_run32 : Option (Grid 12) := box10562_13_gram6_run32Rows.map Grid.ofRows
private theorem box10562_13_gram6_run32_eq : (box10562_13_gram6_run0.bind (run row10562Orientation.signs 7 0x4321428021303210428321832130)) = box10562_13_gram6_run32 := by decide +kernel

private theorem box10562_13_gram6_run : box10562_13_gram4_right.bind (run row10562Orientation.signs 39 0x43214280213032104283218321303210218332402130423142a0324021304210a0b5b0a5326042502130a087b0435082506260323260a097b08690a4b3849084608487438143a043804370434031) = box10562_13_gram6_run32 :=
  run_from_eq row10562Orientation.signs 32 7 0x43214280213032104283218321303210218332402130423142a0324021304210a0b5b0a5326042502130a087b0435082506260323260a097b08690a4b3849084608487438143a043804370434031 box10562_13_gram6_run0_eq (box10562_13_gram6_run32_eq)

def box10562_13_gram6 : Tree 12 := .close 39 0x43214280213032104283218321303210218332402130423142a0324021304210a0b5b0a5326042502130a087b0435082506260323260a097b08690a4b3849084608487438143a043804370434031
private theorem box10562_13_gram6_checked : box10562_13_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram6_run (by decide +kernel)

def box10562_13_gram4 : Tree 12 := .split 15 0x85baba8585baba8585baba8585baba8585baba85a041a8b5ba94a9749874 3 4 (72373856580236) box10562_13_gram5 box10562_13_gram6
private theorem box10562_13_gram4_checked : box10562_13_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_13_gram4_run box10562_13_gram4_left_eq box10562_13_gram4_right_eq box10562_13_gram5_checked box10562_13_gram6_checked

def box10562_13_gram2 : Tree 12 := .split 13 0x6032438032606084804340314380804360324031438032604031 4 7 (-144958591417598) box10562_13_gram3 box10562_13_gram4
private theorem box10562_13_gram2_checked : box10562_13_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_13_gram2_run box10562_13_gram2_left_eq box10562_13_gram2_right_eq box10562_13_gram3_checked box10562_13_gram4_checked

private def box10562_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram1_right.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_13_gram7_run0 : Option (Grid 12) := box10562_13_gram7_run0Rows.map Grid.ofRows
private theorem box10562_13_gram7_run0_eq : (box10562_13_gram1_right.bind (run row10562Orientation.signs 1 0x7043)) = box10562_13_gram7_run0 := by decide +kernel

private theorem box10562_13_gram7_run : box10562_13_gram1_right.bind (run row10562Orientation.signs 1 0x7043) = box10562_13_gram7_run0 :=
  box10562_13_gram7_run0_eq

def box10562_13_gram7 : Tree 12 := .close 1 0x7043
private theorem box10562_13_gram7_checked : box10562_13_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram7_run (by decide +kernel)

def box10562_13_gram1 : Tree 12 := .split 1 0x6487 3 4 (89427205032371) box10562_13_gram2 box10562_13_gram7
private theorem box10562_13_gram1_checked : box10562_13_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_13_gram1_run box10562_13_gram1_left_eq box10562_13_gram1_right_eq box10562_13_gram2_checked box10562_13_gram7_checked

private def box10562_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram0_right.bind (run row10562Orientation.signs 19 0x40314380431065b885b640314380431065b885b6403143804310403143804310ba94a9744031))).map Grid.toRows)
private def box10562_13_gram8_run0 : Option (Grid 12) := box10562_13_gram8_run0Rows.map Grid.ofRows
private theorem box10562_13_gram8_run0_eq : (box10562_13_gram0_right.bind (run row10562Orientation.signs 19 0x40314380431065b885b640314380431065b885b6403143804310403143804310ba94a9744031)) = box10562_13_gram8_run0 := by decide +kernel

private theorem box10562_13_gram8_run : box10562_13_gram0_right.bind (run row10562Orientation.signs 19 0x40314380431065b885b640314380431065b885b6403143804310403143804310ba94a9744031) = box10562_13_gram8_run0 :=
  box10562_13_gram8_run0_eq

private def box10562_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram8_run0 0 0 3 4 (99131397433980) false).map Grid.toRows)
private def box10562_13_gram8_left : Option (Grid 12) := box10562_13_gram8_leftRows.map Grid.ofRows
private theorem box10562_13_gram8_left_eq : splitChild? row10562Orientation.signs box10562_13_gram8_run0 0 0 3 4 (99131397433980) false = box10562_13_gram8_left := by decide +kernel

private def box10562_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram8_run0 0 0 3 4 (99131397433980) true).map Grid.toRows)
private def box10562_13_gram8_right : Option (Grid 12) := box10562_13_gram8_rightRows.map Grid.ofRows
private theorem box10562_13_gram8_right_eq : splitChild? row10562Orientation.signs box10562_13_gram8_run0 0 0 3 4 (99131397433980) true = box10562_13_gram8_right := by decide +kernel

private def box10562_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6))).map Grid.toRows)
private def box10562_13_gram9_run0 : Option (Grid 12) := box10562_13_gram9_run0Rows.map Grid.ofRows
private theorem box10562_13_gram9_run0_eq : (box10562_13_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6)) = box10562_13_gram9_run0 := by decide +kernel

private theorem box10562_13_gram9_run : box10562_13_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6) = box10562_13_gram9_run0 :=
  box10562_13_gram9_run0_eq

private def box10562_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram9_run0 0 0 4 7 (-72582737545848) false).map Grid.toRows)
private def box10562_13_gram9_left : Option (Grid 12) := box10562_13_gram9_leftRows.map Grid.ofRows
private theorem box10562_13_gram9_left_eq : splitChild? row10562Orientation.signs box10562_13_gram9_run0 0 0 4 7 (-72582737545848) false = box10562_13_gram9_left := by decide +kernel

private def box10562_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram9_run0 0 0 4 7 (-72582737545848) true).map Grid.toRows)
private def box10562_13_gram9_right : Option (Grid 12) := box10562_13_gram9_rightRows.map Grid.ofRows
private theorem box10562_13_gram9_right_eq : splitChild? row10562Orientation.signs box10562_13_gram9_run0 0 0 4 7 (-72582737545848) true = box10562_13_gram9_right := by decide +kernel

private theorem box10562_13_gram10_run : box10562_13_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_13_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_13_gram9_left

private def box10562_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram9_left 0 0 3 4 (75475717222724) false).map Grid.toRows)
private def box10562_13_gram10_left : Option (Grid 12) := box10562_13_gram10_leftRows.map Grid.ofRows
private theorem box10562_13_gram10_left_eq : splitChild? row10562Orientation.signs box10562_13_gram9_left 0 0 3 4 (75475717222724) false = box10562_13_gram10_left := by decide +kernel

private def box10562_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram9_left 0 0 3 4 (75475717222724) true).map Grid.toRows)
private def box10562_13_gram10_right : Option (Grid 12) := box10562_13_gram10_rightRows.map Grid.ofRows
private theorem box10562_13_gram10_right_eq : splitChild? row10562Orientation.signs box10562_13_gram9_left 0 0 3 4 (75475717222724) true = box10562_13_gram10_right := by decide +kernel

private def box10562_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram10_left.bind (run row10562Orientation.signs 19 0x2180213032102183814332803240213042108043438032604250804350825062608464834083))).map Grid.toRows)
private def box10562_13_gram11_run0 : Option (Grid 12) := box10562_13_gram11_run0Rows.map Grid.ofRows
private theorem box10562_13_gram11_run0_eq : (box10562_13_gram10_left.bind (run row10562Orientation.signs 19 0x2180213032102183814332803240213042108043438032604250804350825062608464834083)) = box10562_13_gram11_run0 := by decide +kernel

private theorem box10562_13_gram11_run : box10562_13_gram10_left.bind (run row10562Orientation.signs 19 0x2180213032102183814332803240213042108043438032604250804350825062608464834083) = box10562_13_gram11_run0 :=
  box10562_13_gram11_run0_eq

def box10562_13_gram11 : Tree 12 := .close 19 0x2180213032102183814332803240213042108043438032604250804350825062608464834083
private theorem box10562_13_gram11_checked : box10562_13_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram11_run (by decide +kernel)

private theorem box10562_13_gram12_run : box10562_13_gram10_right.bind (run row10562Orientation.signs 0 0x0) = box10562_13_gram10_right :=
  run_from_zero row10562Orientation.signs 0 box10562_13_gram10_right

private def box10562_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram10_right 0 0 4 7 (-95032960267608) false).map Grid.toRows)
private def box10562_13_gram12_left : Option (Grid 12) := box10562_13_gram12_leftRows.map Grid.ofRows
private theorem box10562_13_gram12_left_eq : splitChild? row10562Orientation.signs box10562_13_gram10_right 0 0 4 7 (-95032960267608) false = box10562_13_gram12_left := by decide +kernel

private def box10562_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram10_right 0 0 4 7 (-95032960267608) true).map Grid.toRows)
private def box10562_13_gram12_right : Option (Grid 12) := box10562_13_gram12_rightRows.map Grid.ofRows
private theorem box10562_13_gram12_right_eq : splitChild? row10562Orientation.signs box10562_13_gram10_right 0 0 4 7 (-95032960267608) true = box10562_13_gram12_right := by decide +kernel

private theorem box10562_13_gram13_run : box10562_13_gram12_left.bind (run row10562Orientation.signs 0 0x0) = box10562_13_gram12_left :=
  run_from_zero row10562Orientation.signs 0 box10562_13_gram12_left

private def box10562_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram12_left 0 0 3 4 (87303557328352) false).map Grid.toRows)
private def box10562_13_gram13_left : Option (Grid 12) := box10562_13_gram13_leftRows.map Grid.ofRows
private theorem box10562_13_gram13_left_eq : splitChild? row10562Orientation.signs box10562_13_gram12_left 0 0 3 4 (87303557328352) false = box10562_13_gram13_left := by decide +kernel

private def box10562_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram12_left 0 0 3 4 (87303557328352) true).map Grid.toRows)
private def box10562_13_gram13_right : Option (Grid 12) := box10562_13_gram13_rightRows.map Grid.ofRows
private theorem box10562_13_gram13_right_eq : splitChild? row10562Orientation.signs box10562_13_gram12_left 0 0 3 4 (87303557328352) true = box10562_13_gram13_right := by decide +kernel

private def box10562_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram13_left.bind (run row10562Orientation.signs 21 0x428042636432423121304210321021833280324042104250213050825062326060846483814380434031))).map Grid.toRows)
private def box10562_13_gram14_run0 : Option (Grid 12) := box10562_13_gram14_run0Rows.map Grid.ofRows
private theorem box10562_13_gram14_run0_eq : (box10562_13_gram13_left.bind (run row10562Orientation.signs 21 0x428042636432423121304210321021833280324042104250213050825062326060846483814380434031)) = box10562_13_gram14_run0 := by decide +kernel

private theorem box10562_13_gram14_run : box10562_13_gram13_left.bind (run row10562Orientation.signs 21 0x428042636432423121304210321021833280324042104250213050825062326060846483814380434031) = box10562_13_gram14_run0 :=
  box10562_13_gram14_run0_eq

def box10562_13_gram14 : Tree 12 := .close 21 0x428042636432423121304210321021833280324042104250213050825062326060846483814380434031
private theorem box10562_13_gram14_checked : box10562_13_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram14_run (by decide +kernel)

private def box10562_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram13_right.bind (run row10562Orientation.signs 12 0x42313260213060433260421064838143a043804360434031))).map Grid.toRows)
private def box10562_13_gram15_run0 : Option (Grid 12) := box10562_13_gram15_run0Rows.map Grid.ofRows
private theorem box10562_13_gram15_run0_eq : (box10562_13_gram13_right.bind (run row10562Orientation.signs 12 0x42313260213060433260421064838143a043804360434031)) = box10562_13_gram15_run0 := by decide +kernel

private theorem box10562_13_gram15_run : box10562_13_gram13_right.bind (run row10562Orientation.signs 12 0x42313260213060433260421064838143a043804360434031) = box10562_13_gram15_run0 :=
  box10562_13_gram15_run0_eq

private def box10562_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram15_run0 0 0 4 7 (-106258071628488) false).map Grid.toRows)
private def box10562_13_gram15_left : Option (Grid 12) := box10562_13_gram15_leftRows.map Grid.ofRows
private theorem box10562_13_gram15_left_eq : splitChild? row10562Orientation.signs box10562_13_gram15_run0 0 0 4 7 (-106258071628488) false = box10562_13_gram15_left := by decide +kernel

private def box10562_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram15_run0 0 0 4 7 (-106258071628488) true).map Grid.toRows)
private def box10562_13_gram15_right : Option (Grid 12) := box10562_13_gram15_rightRows.map Grid.ofRows
private theorem box10562_13_gram15_right_eq : splitChild? row10562Orientation.signs box10562_13_gram15_run0 0 0 4 7 (-106258071628488) true = box10562_13_gram15_right := by decide +kernel

private def box10562_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram15_left.bind (run row10562Orientation.signs 11 0x432142802130421032102183324042a8a8b5ba94a974))).map Grid.toRows)
private def box10562_13_gram16_run0 : Option (Grid 12) := box10562_13_gram16_run0Rows.map Grid.ofRows
private theorem box10562_13_gram16_run0_eq : (box10562_13_gram15_left.bind (run row10562Orientation.signs 11 0x432142802130421032102183324042a8a8b5ba94a974)) = box10562_13_gram16_run0 := by decide +kernel

private theorem box10562_13_gram16_run : box10562_13_gram15_left.bind (run row10562Orientation.signs 11 0x432142802130421032102183324042a8a8b5ba94a974) = box10562_13_gram16_run0 :=
  box10562_13_gram16_run0_eq

def box10562_13_gram16 : Tree 12 := .close 11 0x432142802130421032102183324042a8a8b5ba94a974
private theorem box10562_13_gram16_checked : box10562_13_gram16.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram16_run (by decide +kernel)

private def box10562_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram15_right.bind (run row10562Orientation.signs 23 0x604264326032428032102183423142a0a280213032102183a04132402130a1744231324042a8a197a8b5ba94a974))).map Grid.toRows)
private def box10562_13_gram17_run0 : Option (Grid 12) := box10562_13_gram17_run0Rows.map Grid.ofRows
private theorem box10562_13_gram17_run0_eq : (box10562_13_gram15_right.bind (run row10562Orientation.signs 23 0x604264326032428032102183423142a0a280213032102183a04132402130a1744231324042a8a197a8b5ba94a974)) = box10562_13_gram17_run0 := by decide +kernel

private theorem box10562_13_gram17_run : box10562_13_gram15_right.bind (run row10562Orientation.signs 23 0x604264326032428032102183423142a0a280213032102183a04132402130a1744231324042a8a197a8b5ba94a974) = box10562_13_gram17_run0 :=
  box10562_13_gram17_run0_eq

def box10562_13_gram17 : Tree 12 := .close 23 0x604264326032428032102183423142a0a280213032102183a04132402130a1744231324042a8a197a8b5ba94a974
private theorem box10562_13_gram17_checked : box10562_13_gram17.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram17_run (by decide +kernel)

def box10562_13_gram15 : Tree 12 := .split 12 0x42313260213060433260421064838143a043804360434031 4 7 (-106258071628488) box10562_13_gram16 box10562_13_gram17
private theorem box10562_13_gram15_checked : box10562_13_gram15.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box10562_13_gram15_run box10562_13_gram15_left_eq box10562_13_gram15_right_eq box10562_13_gram16_checked box10562_13_gram17_checked

def box10562_13_gram13 : Tree 12 := .split 0 0x0 3 4 (87303557328352) box10562_13_gram14 box10562_13_gram15
private theorem box10562_13_gram13_checked : box10562_13_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box10562_13_gram13_run box10562_13_gram13_left_eq box10562_13_gram13_right_eq box10562_13_gram14_checked box10562_13_gram15_checked

private def box10562_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram12_right.bind (run row10562Orientation.signs 2 0xb794a974))).map Grid.toRows)
private def box10562_13_gram18_run0 : Option (Grid 12) := box10562_13_gram18_run0Rows.map Grid.ofRows
private theorem box10562_13_gram18_run0_eq : (box10562_13_gram12_right.bind (run row10562Orientation.signs 2 0xb794a974)) = box10562_13_gram18_run0 := by decide +kernel

private theorem box10562_13_gram18_run : box10562_13_gram12_right.bind (run row10562Orientation.signs 2 0xb794a974) = box10562_13_gram18_run0 :=
  box10562_13_gram18_run0_eq

private def box10562_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram18_run0 0 0 3 4 (87303557328352) false).map Grid.toRows)
private def box10562_13_gram18_left : Option (Grid 12) := box10562_13_gram18_leftRows.map Grid.ofRows
private theorem box10562_13_gram18_left_eq : splitChild? row10562Orientation.signs box10562_13_gram18_run0 0 0 3 4 (87303557328352) false = box10562_13_gram18_left := by decide +kernel

private def box10562_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_13_gram18_run0 0 0 3 4 (87303557328352) true).map Grid.toRows)
private def box10562_13_gram18_right : Option (Grid 12) := box10562_13_gram18_rightRows.map Grid.ofRows
private theorem box10562_13_gram18_right_eq : splitChild? row10562Orientation.signs box10562_13_gram18_run0 0 0 3 4 (87303557328352) true = box10562_13_gram18_right := by decide +kernel

private def box10562_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram18_left.bind (run row10562Orientation.signs 16 0x40a7a0b5b0a5b074b783b04350825062b086b3846084a0746483a07370434031))).map Grid.toRows)
private def box10562_13_gram19_run0 : Option (Grid 12) := box10562_13_gram19_run0Rows.map Grid.ofRows
private theorem box10562_13_gram19_run0_eq : (box10562_13_gram18_left.bind (run row10562Orientation.signs 16 0x40a7a0b5b0a5b074b783b04350825062b086b3846084a0746483a07370434031)) = box10562_13_gram19_run0 := by decide +kernel

private theorem box10562_13_gram19_run : box10562_13_gram18_left.bind (run row10562Orientation.signs 16 0x40a7a0b5b0a5b074b783b04350825062b086b3846084a0746483a07370434031) = box10562_13_gram19_run0 :=
  box10562_13_gram19_run0_eq

def box10562_13_gram19 : Tree 12 := .close 16 0x40a7a0b5b0a5b074b783b04350825062b086b3846084a0746483a07370434031
private theorem box10562_13_gram19_checked : box10562_13_gram19.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box10562_13_gram19_run (by decide +kernel)

private def box10562_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram18_right.bind (run row10562Orientation.signs 27 0x4082423121303210218342a0a280a8403240a041423142a032602130a1746043a04132604210a197648381437143a043804360434031))).map Grid.toRows)
private def box10562_13_gram20_run0 : Option (Grid 12) := box10562_13_gram20_run0Rows.map Grid.ofRows
private theorem box10562_13_gram20_run0_eq : (box10562_13_gram18_right.bind (run row10562Orientation.signs 27 0x4082423121303210218342a0a280a8403240a041423142a032602130a1746043a04132604210a197648381437143a043804360434031)) = box10562_13_gram20_run0 := by decide +kernel

private theorem box10562_13_gram20_run : box10562_13_gram18_right.bind (run row10562Orientation.signs 27 0x4082423121303210218342a0a280a8403240a041423142a032602130a1746043a04132604210a197648381437143a043804360434031) = box10562_13_gram20_run0 :=
  box10562_13_gram20_run0_eq

def box10562_13_gram20 : Tree 12 := .close 27 0x4082423121303210218342a0a280a8403240a041423142a032602130a1746043a04132604210a197648381437143a043804360434031
private theorem box10562_13_gram20_checked : box10562_13_gram20.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram20_run (by decide +kernel)

def box10562_13_gram18 : Tree 12 := .split 2 0xb794a974 3 4 (87303557328352) box10562_13_gram19 box10562_13_gram20
private theorem box10562_13_gram18_checked : box10562_13_gram18.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box10562_13_gram18_run box10562_13_gram18_left_eq box10562_13_gram18_right_eq box10562_13_gram19_checked box10562_13_gram20_checked

def box10562_13_gram12 : Tree 12 := .split 0 0x0 4 7 (-95032960267608) box10562_13_gram13 box10562_13_gram18
private theorem box10562_13_gram12_checked : box10562_13_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box10562_13_gram12_run box10562_13_gram12_left_eq box10562_13_gram12_right_eq box10562_13_gram13_checked box10562_13_gram18_checked

def box10562_13_gram10 : Tree 12 := .split 0 0x0 3 4 (75475717222724) box10562_13_gram11 box10562_13_gram12
private theorem box10562_13_gram10_checked : box10562_13_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_13_gram10_run box10562_13_gram10_left_eq box10562_13_gram10_right_eq box10562_13_gram11_checked box10562_13_gram12_checked

private def box10562_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box10562_13_gram21_run0 : Option (Grid 12) := box10562_13_gram21_run0Rows.map Grid.ofRows
private theorem box10562_13_gram21_run0_eq : (box10562_13_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974)) = box10562_13_gram21_run0 := by decide +kernel

private theorem box10562_13_gram21_run : box10562_13_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974) = box10562_13_gram21_run0 :=
  box10562_13_gram21_run0_eq

def box10562_13_gram21 : Tree 12 := .close 7 0xa97474a9a97474a9a97474a9a974
private theorem box10562_13_gram21_checked : box10562_13_gram21.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram21_run (by decide +kernel)

def box10562_13_gram9 : Tree 12 := .split 5 0x85b665b885b665b885b6 4 7 (-72582737545848) box10562_13_gram10 box10562_13_gram21
private theorem box10562_13_gram9_checked : box10562_13_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_13_gram9_run box10562_13_gram9_left_eq box10562_13_gram9_right_eq box10562_13_gram10_checked box10562_13_gram21_checked

private def box10562_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_13_gram8_right.bind (run row10562Orientation.signs 28 0x82312180213032102183814380434031324021304310423140313260213043104210608480436032403132604310608442a3649340314310))).map Grid.toRows)
private def box10562_13_gram22_run0 : Option (Grid 12) := box10562_13_gram22_run0Rows.map Grid.ofRows
private theorem box10562_13_gram22_run0_eq : (box10562_13_gram8_right.bind (run row10562Orientation.signs 28 0x82312180213032102183814380434031324021304310423140313260213043104210608480436032403132604310608442a3649340314310)) = box10562_13_gram22_run0 := by decide +kernel

private theorem box10562_13_gram22_run : box10562_13_gram8_right.bind (run row10562Orientation.signs 28 0x82312180213032102183814380434031324021304310423140313260213043104210608480436032403132604310608442a3649340314310) = box10562_13_gram22_run0 :=
  box10562_13_gram22_run0_eq

def box10562_13_gram22 : Tree 12 := .close 28 0x82312180213032102183814380434031324021304310423140313260213043104210608480436032403132604310608442a3649340314310
private theorem box10562_13_gram22_checked : box10562_13_gram22.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_13_gram22_run (by decide +kernel)

def box10562_13_gram8 : Tree 12 := .split 19 0x40314380431065b885b640314380431065b885b6403143804310403143804310ba94a9744031 3 4 (99131397433980) box10562_13_gram9 box10562_13_gram22
private theorem box10562_13_gram8_checked : box10562_13_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_13_gram8_run box10562_13_gram8_left_eq box10562_13_gram8_right_eq box10562_13_gram9_checked box10562_13_gram22_checked

def box10562_13_gram0 : Tree 12 := .split 8 0xa387213098b487a39063658260323260 4 7 (-117483182989367) box10562_13_gram1 box10562_13_gram8
private theorem box10562_13_gram0_checked : box10562_13_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_13_start = true :=
  Tree.checkToFrom_split_eq box10562_13_gram0_run box10562_13_gram0_left_eq box10562_13_gram0_right_eq box10562_13_gram1_checked box10562_13_gram8_checked

def box10562_13 : CoherenceTree 12 := .box box10562_13_gram0

theorem box10562_13_checked : box10562_13.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10562_13_gram0)
    box10562_13_start_eq box10562_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
