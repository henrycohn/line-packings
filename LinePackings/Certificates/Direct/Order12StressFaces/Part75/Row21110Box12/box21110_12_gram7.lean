module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.Bounds

/-! # Gram checks for row 21110 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_12_gram7_run : box21110_12_gram6_left.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram6_left :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram6_left

private def box21110_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_left 0 0 1 2 (70784755447350) false).map Grid.toRows)
private def box21110_12_gram7_left : Option (Grid 12) := box21110_12_gram7_leftRows.map Grid.ofRows
private theorem box21110_12_gram7_left_eq : splitChild? row21110Orientation.signs box21110_12_gram6_left 0 0 1 2 (70784755447350) false = box21110_12_gram7_left := by decide +kernel

private def box21110_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_left 0 0 1 2 (70784755447350) true).map Grid.toRows)
private def box21110_12_gram7_right : Option (Grid 12) := box21110_12_gram7_rightRows.map Grid.ofRows
private theorem box21110_12_gram7_right_eq : splitChild? row21110Orientation.signs box21110_12_gram6_left 0 0 1 2 (70784755447350) true = box21110_12_gram7_right := by decide +kernel

private def box21110_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram7_left.bind (run row21110Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21110_12_gram8_run0 : Option (Grid 12) := box21110_12_gram8_run0Rows.map Grid.ofRows
private theorem box21110_12_gram8_run0_eq : (box21110_12_gram7_left.bind (run row21110Orientation.signs 2 0x10323251)) = box21110_12_gram8_run0 := by decide +kernel

private theorem box21110_12_gram8_run : box21110_12_gram7_left.bind (run row21110Orientation.signs 2 0x10323251) = box21110_12_gram8_run0 :=
  box21110_12_gram8_run0_eq

def box21110_12_gram8 : Tree 12 := .close 2 0x10323251
private theorem box21110_12_gram8_checked : box21110_12_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box21110_12_gram8_run (by decide +kernel)

private def box21110_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram7_right.bind (run row21110Orientation.signs 32 0x9470748570949073904374907390937093407094857390737390934090747364762174907485719490747490854063407485907374538043605290429041915495739273845365438532827154318231423173215321634071203210))).map Grid.toRows)
private def box21110_12_gram9_run0 : Option (Grid 12) := box21110_12_gram9_run0Rows.map Grid.ofRows
private theorem box21110_12_gram9_run0_eq : (box21110_12_gram7_right.bind (run row21110Orientation.signs 32 0x9470748570949073904374907390937093407094857390737390934090747364762174907485719490747490854063407485907374538043605290429041915495739273845365438532827154318231423173215321634071203210)) = box21110_12_gram9_run0 := by decide +kernel

private def box21110_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram9_run0.bind (run row21110Orientation.signs 14 0x94707485709490739043749073909370934070948573907373909340))).map Grid.toRows)
private def box21110_12_gram9_run32 : Option (Grid 12) := box21110_12_gram9_run32Rows.map Grid.ofRows
private theorem box21110_12_gram9_run32_eq : (box21110_12_gram9_run0.bind (run row21110Orientation.signs 14 0x94707485709490739043749073909370934070948573907373909340)) = box21110_12_gram9_run32 := by decide +kernel

private theorem box21110_12_gram9_run : box21110_12_gram7_right.bind (run row21110Orientation.signs 46 0x9470748570949073904374907390937093407094857390737390934090747364762174907485719490747490854063407485907374538043605290429041915495739273845365438532827154318231423173215321634071203210) = box21110_12_gram9_run32 :=
  run_from_eq row21110Orientation.signs 32 14 0x9470748570949073904374907390937093407094857390737390934090747364762174907485719490747490854063407485907374538043605290429041915495739273845365438532827154318231423173215321634071203210 box21110_12_gram9_run0_eq (box21110_12_gram9_run32_eq)

def box21110_12_gram9 : Tree 12 := .close 46 0x9470748570949073904374907390937093407094857390737390934090747364762174907485719490747490854063407485907374538043605290429041915495739273845365438532827154318231423173215321634071203210
private theorem box21110_12_gram9_checked : box21110_12_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box21110_12_gram9_run (by decide +kernel)

def box21110_12_gram7 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21110_12_gram8 box21110_12_gram9
theorem box21110_12_gram7_checked : box21110_12_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box21110_12_gram7_run box21110_12_gram7_left_eq box21110_12_gram7_right_eq box21110_12_gram8_checked box21110_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
