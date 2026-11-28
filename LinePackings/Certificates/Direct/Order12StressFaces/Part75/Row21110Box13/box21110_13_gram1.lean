module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.Bounds

/-! # Gram checks for row 21110 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram0_left.bind (run row21110Orientation.signs 18 0x732032102153213032108475215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21110_13_gram1_run0 : Option (Grid 12) := box21110_13_gram1_run0Rows.map Grid.ofRows
private theorem box21110_13_gram1_run0_eq : (box21110_13_gram0_left.bind (run row21110Orientation.signs 18 0x732032102153213032108475215321303210215321303210215321303210215321303210)) = box21110_13_gram1_run0 := by decide +kernel

private theorem box21110_13_gram1_run : box21110_13_gram0_left.bind (run row21110Orientation.signs 18 0x732032102153213032108475215321303210215321303210215321303210215321303210) = box21110_13_gram1_run0 :=
  box21110_13_gram1_run0_eq

private def box21110_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram1_run0 0 0 0 7 (89578413708400) false).map Grid.toRows)
private def box21110_13_gram1_left : Option (Grid 12) := box21110_13_gram1_leftRows.map Grid.ofRows
private theorem box21110_13_gram1_left_eq : splitChild? row21110Orientation.signs box21110_13_gram1_run0 0 0 0 7 (89578413708400) false = box21110_13_gram1_left := by decide +kernel

private def box21110_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram1_run0 0 0 0 7 (89578413708400) true).map Grid.toRows)
private def box21110_13_gram1_right : Option (Grid 12) := box21110_13_gram1_rightRows.map Grid.ofRows
private theorem box21110_13_gram1_right_eq : splitChild? row21110Orientation.signs box21110_13_gram1_run0 0 0 0 7 (89578413708400) true = box21110_13_gram1_right := by decide +kernel

private def box21110_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box21110_13_gram2_run0 : Option (Grid 12) := box21110_13_gram2_run0Rows.map Grid.ofRows
private theorem box21110_13_gram2_run0_eq : (box21110_13_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320)) = box21110_13_gram2_run0 := by decide +kernel

private theorem box21110_13_gram2_run : box21110_13_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320) = box21110_13_gram2_run0 :=
  box21110_13_gram2_run0_eq

def box21110_13_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box21110_13_gram2_checked : box21110_13_gram2.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box21110_13_gram2_run (by decide +kernel)

private def box21110_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram1_right.bind (run row21110Orientation.signs 32 0x73417490739093707130719490547054957374537351534190415041547075407130748593549154705495737453857173515341504154707540713074855073845371537532857153717351713054105073715375327351713073517130))).map Grid.toRows)
private def box21110_13_gram3_run0 : Option (Grid 12) := box21110_13_gram3_run0Rows.map Grid.ofRows
private theorem box21110_13_gram3_run0_eq : (box21110_13_gram1_right.bind (run row21110Orientation.signs 32 0x73417490739093707130719490547054957374537351534190415041547075407130748593549154705495737453857173515341504154707540713074855073845371537532857153717351713054105073715375327351713073517130)) = box21110_13_gram3_run0 := by decide +kernel

private def box21110_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram3_run0.bind (run row21110Orientation.signs 15 0x734174907390937071307194905470549573745373515341904150415470))).map Grid.toRows)
private def box21110_13_gram3_run32 : Option (Grid 12) := box21110_13_gram3_run32Rows.map Grid.ofRows
private theorem box21110_13_gram3_run32_eq : (box21110_13_gram3_run0.bind (run row21110Orientation.signs 15 0x734174907390937071307194905470549573745373515341904150415470)) = box21110_13_gram3_run32 := by decide +kernel

private theorem box21110_13_gram3_run : box21110_13_gram1_right.bind (run row21110Orientation.signs 47 0x73417490739093707130719490547054957374537351534190415041547075407130748593549154705495737453857173515341504154707540713074855073845371537532857153717351713054105073715375327351713073517130) = box21110_13_gram3_run32 :=
  run_from_eq row21110Orientation.signs 32 15 0x73417490739093707130719490547054957374537351534190415041547075407130748593549154705495737453857173515341504154707540713074855073845371537532857153717351713054105073715375327351713073517130 box21110_13_gram3_run0_eq (box21110_13_gram3_run32_eq)

def box21110_13_gram3 : Tree 12 := .close 47 0x73417490739093707130719490547054957374537351534190415041547075407130748593549154705495737453857173515341504154707540713074855073845371537532857153717351713054105073715375327351713073517130
private theorem box21110_13_gram3_checked : box21110_13_gram3.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box21110_13_gram3_run (by decide +kernel)

def box21110_13_gram1 : Tree 12 := .split 18 0x732032102153213032108475215321303210215321303210215321303210215321303210 0 7 (89578413708400) box21110_13_gram2 box21110_13_gram3
theorem box21110_13_gram1_checked : box21110_13_gram1.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram1_run box21110_13_gram1_left_eq box21110_13_gram1_right_eq box21110_13_gram2_checked box21110_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
