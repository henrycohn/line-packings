module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_3_gram65_run : box27034_3_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram7_right

private def box27034_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram7_right 0 0 0 6 (85181993922612) false).map Grid.toRows)
private def box27034_3_gram65_left : Option (Grid 12) := box27034_3_gram65_leftRows.map Grid.ofRows
private theorem box27034_3_gram65_left_eq : splitChild? row27034Orientation.signs box27034_3_gram7_right 0 0 0 6 (85181993922612) false = box27034_3_gram65_left := by decide +kernel

private def box27034_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram7_right 0 0 0 6 (85181993922612) true).map Grid.toRows)
private def box27034_3_gram65_right : Option (Grid 12) := box27034_3_gram65_rightRows.map Grid.ofRows
private theorem box27034_3_gram65_right_eq : splitChild? row27034Orientation.signs box27034_3_gram7_right 0 0 0 6 (85181993922612) true = box27034_3_gram65_right := by decide +kernel

private def box27034_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram65_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_3_gram66_run0 : Option (Grid 12) := box27034_3_gram66_run0Rows.map Grid.ofRows
private theorem box27034_3_gram66_run0_eq : (box27034_3_gram65_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_3_gram66_run0 := by decide +kernel

private theorem box27034_3_gram66_run : box27034_3_gram65_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_3_gram66_run0 :=
  box27034_3_gram66_run0_eq

private def box27034_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram66_run0 0 0 0 11 (-32721792207815) false).map Grid.toRows)
private def box27034_3_gram66_left : Option (Grid 12) := box27034_3_gram66_leftRows.map Grid.ofRows
private theorem box27034_3_gram66_left_eq : splitChild? row27034Orientation.signs box27034_3_gram66_run0 0 0 0 11 (-32721792207815) false = box27034_3_gram66_left := by decide +kernel

private def box27034_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram66_run0 0 0 0 11 (-32721792207815) true).map Grid.toRows)
private def box27034_3_gram66_right : Option (Grid 12) := box27034_3_gram66_rightRows.map Grid.ofRows
private theorem box27034_3_gram66_right_eq : splitChild? row27034Orientation.signs box27034_3_gram66_run0 0 0 0 11 (-32721792207815) true = box27034_3_gram66_right := by decide +kernel

private def box27034_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram66_left.bind (run row27034Orientation.signs 10 0x423032102130321021306310321061b021b0b410))).map Grid.toRows)
private def box27034_3_gram67_run0 : Option (Grid 12) := box27034_3_gram67_run0Rows.map Grid.ofRows
private theorem box27034_3_gram67_run0_eq : (box27034_3_gram66_left.bind (run row27034Orientation.signs 10 0x423032102130321021306310321061b021b0b410)) = box27034_3_gram67_run0 := by decide +kernel

private theorem box27034_3_gram67_run : box27034_3_gram66_left.bind (run row27034Orientation.signs 10 0x423032102130321021306310321061b021b0b410) = box27034_3_gram67_run0 :=
  box27034_3_gram67_run0_eq

private def box27034_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram67_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram67_left : Option (Grid 12) := box27034_3_gram67_leftRows.map Grid.ofRows
private theorem box27034_3_gram67_left_eq : splitChild? row27034Orientation.signs box27034_3_gram67_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram67_left := by decide +kernel

private def box27034_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram67_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram67_right : Option (Grid 12) := box27034_3_gram67_rightRows.map Grid.ofRows
private theorem box27034_3_gram67_right_eq : splitChild? row27034Orientation.signs box27034_3_gram67_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram67_right := by decide +kernel

private def box27034_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram67_left.bind (run row27034Orientation.signs 4 0x6310429661436340))).map Grid.toRows)
private def box27034_3_gram68_run0 : Option (Grid 12) := box27034_3_gram68_run0Rows.map Grid.ofRows
private theorem box27034_3_gram68_run0_eq : (box27034_3_gram67_left.bind (run row27034Orientation.signs 4 0x6310429661436340)) = box27034_3_gram68_run0 := by decide +kernel

private theorem box27034_3_gram68_run : box27034_3_gram67_left.bind (run row27034Orientation.signs 4 0x6310429661436340) = box27034_3_gram68_run0 :=
  box27034_3_gram68_run0_eq

private def box27034_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram68_run0 0 0 0 6 (51005129539627) false).map Grid.toRows)
private def box27034_3_gram68_left : Option (Grid 12) := box27034_3_gram68_leftRows.map Grid.ofRows
private theorem box27034_3_gram68_left_eq : splitChild? row27034Orientation.signs box27034_3_gram68_run0 0 0 0 6 (51005129539627) false = box27034_3_gram68_left := by decide +kernel

private def box27034_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram68_run0 0 0 0 6 (51005129539627) true).map Grid.toRows)
private def box27034_3_gram68_right : Option (Grid 12) := box27034_3_gram68_rightRows.map Grid.ofRows
private theorem box27034_3_gram68_right_eq : splitChild? row27034Orientation.signs box27034_3_gram68_run0 0 0 0 6 (51005129539627) true = box27034_3_gram68_right := by decide +kernel

private def box27034_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram68_left.bind (run row27034Orientation.signs 15 0x421042966432923142312130632032109143213032109364216063406140))).map Grid.toRows)
private def box27034_3_gram69_run0 : Option (Grid 12) := box27034_3_gram69_run0Rows.map Grid.ofRows
private theorem box27034_3_gram69_run0_eq : (box27034_3_gram68_left.bind (run row27034Orientation.signs 15 0x421042966432923142312130632032109143213032109364216063406140)) = box27034_3_gram69_run0 := by decide +kernel

private theorem box27034_3_gram69_run : box27034_3_gram68_left.bind (run row27034Orientation.signs 15 0x421042966432923142312130632032109143213032109364216063406140) = box27034_3_gram69_run0 :=
  box27034_3_gram69_run0_eq

def box27034_3_gram69 : Tree 12 := .close 15 0x421042966432923142312130632032109143213032109364216063406140
private theorem box27034_3_gram69_checked : box27034_3_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram69_run (by decide +kernel)

private def box27034_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram68_right.bind (run row27034Orientation.signs 14 0x8043b320321084b342602130b320321093644231b460216063406140))).map Grid.toRows)
private def box27034_3_gram70_run0 : Option (Grid 12) := box27034_3_gram70_run0Rows.map Grid.ofRows
private theorem box27034_3_gram70_run0_eq : (box27034_3_gram68_right.bind (run row27034Orientation.signs 14 0x8043b320321084b342602130b320321093644231b460216063406140)) = box27034_3_gram70_run0 := by decide +kernel

private theorem box27034_3_gram70_run : box27034_3_gram68_right.bind (run row27034Orientation.signs 14 0x8043b320321084b342602130b320321093644231b460216063406140) = box27034_3_gram70_run0 :=
  box27034_3_gram70_run0_eq

private def box27034_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram70_run0 0 0 0 11 (-56520534105221) false).map Grid.toRows)
private def box27034_3_gram70_left : Option (Grid 12) := box27034_3_gram70_leftRows.map Grid.ofRows
private theorem box27034_3_gram70_left_eq : splitChild? row27034Orientation.signs box27034_3_gram70_run0 0 0 0 11 (-56520534105221) false = box27034_3_gram70_left := by decide +kernel

private def box27034_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram70_run0 0 0 0 11 (-56520534105221) true).map Grid.toRows)
private def box27034_3_gram70_right : Option (Grid 12) := box27034_3_gram70_rightRows.map Grid.ofRows
private theorem box27034_3_gram70_right_eq : splitChild? row27034Orientation.signs box27034_3_gram70_run0 0 0 0 11 (-56520534105221) true = box27034_3_gram70_right := by decide +kernel

private def box27034_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram70_left.bind (run row27034Orientation.signs 12 0x6420429692b4b964b48384b0b34092b6b964b483b260b320))).map Grid.toRows)
private def box27034_3_gram71_run0 : Option (Grid 12) := box27034_3_gram71_run0Rows.map Grid.ofRows
private theorem box27034_3_gram71_run0_eq : (box27034_3_gram70_left.bind (run row27034Orientation.signs 12 0x6420429692b4b964b48384b0b34092b6b964b483b260b320)) = box27034_3_gram71_run0 := by decide +kernel

private theorem box27034_3_gram71_run : box27034_3_gram70_left.bind (run row27034Orientation.signs 12 0x6420429692b4b964b48384b0b34092b6b964b483b260b320) = box27034_3_gram71_run0 :=
  box27034_3_gram71_run0_eq

def box27034_3_gram71 : Tree 12 := .close 12 0x6420429692b4b964b48384b0b34092b6b964b483b260b320
private theorem box27034_3_gram71_checked : box27034_3_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram71_run (by decide +kernel)

private def box27034_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram70_right.bind (run row27034Orientation.signs 26 0x21402130429692b3b35032404296b96492b3504154b0b450b350b964b451504154b05460506165b050b1b340b140b460b260b130))).map Grid.toRows)
private def box27034_3_gram72_run0 : Option (Grid 12) := box27034_3_gram72_run0Rows.map Grid.ofRows
private theorem box27034_3_gram72_run0_eq : (box27034_3_gram70_right.bind (run row27034Orientation.signs 26 0x21402130429692b3b35032404296b96492b3504154b0b450b350b964b451504154b05460506165b050b1b340b140b460b260b130)) = box27034_3_gram72_run0 := by decide +kernel

private theorem box27034_3_gram72_run : box27034_3_gram70_right.bind (run row27034Orientation.signs 26 0x21402130429692b3b35032404296b96492b3504154b0b450b350b964b451504154b05460506165b050b1b340b140b460b260b130) = box27034_3_gram72_run0 :=
  box27034_3_gram72_run0_eq

def box27034_3_gram72 : Tree 12 := .close 26 0x21402130429692b3b35032404296b96492b3504154b0b450b350b964b451504154b05460506165b050b1b340b140b460b260b130
private theorem box27034_3_gram72_checked : box27034_3_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram72_run (by decide +kernel)

def box27034_3_gram70 : Tree 12 := .split 14 0x8043b320321084b342602130b320321093644231b460216063406140 0 11 (-56520534105221) box27034_3_gram71 box27034_3_gram72
private theorem box27034_3_gram70_checked : box27034_3_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram70_run box27034_3_gram70_left_eq box27034_3_gram70_right_eq box27034_3_gram71_checked box27034_3_gram72_checked

def box27034_3_gram68 : Tree 12 := .split 4 0x6310429661436340 0 6 (51005129539627) box27034_3_gram69 box27034_3_gram70
private theorem box27034_3_gram68_checked : box27034_3_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram67_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram68_run box27034_3_gram68_left_eq box27034_3_gram68_right_eq box27034_3_gram69_checked box27034_3_gram70_checked

private def box27034_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram67_right.bind (run row27034Orientation.signs 24 0x904393419143934121303210914393412130321091439341903191439341914393419041914321606140936461436340))).map Grid.toRows)
private def box27034_3_gram73_run0 : Option (Grid 12) := box27034_3_gram73_run0Rows.map Grid.ofRows
private theorem box27034_3_gram73_run0_eq : (box27034_3_gram67_right.bind (run row27034Orientation.signs 24 0x904393419143934121303210914393412130321091439341903191439341914393419041914321606140936461436340)) = box27034_3_gram73_run0 := by decide +kernel

private theorem box27034_3_gram73_run : box27034_3_gram67_right.bind (run row27034Orientation.signs 24 0x904393419143934121303210914393412130321091439341903191439341914393419041914321606140936461436340) = box27034_3_gram73_run0 :=
  box27034_3_gram73_run0_eq

private def box27034_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram73_run0 0 0 0 6 (51005129539627) false).map Grid.toRows)
private def box27034_3_gram73_left : Option (Grid 12) := box27034_3_gram73_leftRows.map Grid.ofRows
private theorem box27034_3_gram73_left_eq : splitChild? row27034Orientation.signs box27034_3_gram73_run0 0 0 0 6 (51005129539627) false = box27034_3_gram73_left := by decide +kernel

private def box27034_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram73_run0 0 0 0 6 (51005129539627) true).map Grid.toRows)
private def box27034_3_gram73_right : Option (Grid 12) := box27034_3_gram73_rightRows.map Grid.ofRows
private theorem box27034_3_gram73_right_eq : splitChild? row27034Orientation.signs box27034_3_gram73_run0 0 0 0 6 (51005129539627) true = box27034_3_gram73_right := by decide +kernel

private def box27034_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram73_left.bind (run row27034Orientation.signs 5 0x60416021216061406120))).map Grid.toRows)
private def box27034_3_gram74_run0 : Option (Grid 12) := box27034_3_gram74_run0Rows.map Grid.ofRows
private theorem box27034_3_gram74_run0_eq : (box27034_3_gram73_left.bind (run row27034Orientation.signs 5 0x60416021216061406120)) = box27034_3_gram74_run0 := by decide +kernel

private theorem box27034_3_gram74_run : box27034_3_gram73_left.bind (run row27034Orientation.signs 5 0x60416021216061406120) = box27034_3_gram74_run0 :=
  box27034_3_gram74_run0_eq

def box27034_3_gram74 : Tree 12 := .close 5 0x60416021216061406120
private theorem box27034_3_gram74_checked : box27034_3_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram73_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram74_run (by decide +kernel)

private def box27034_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram73_right.bind (run row27034Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box27034_3_gram75_run0 : Option (Grid 12) := box27034_3_gram75_run0Rows.map Grid.ofRows
private theorem box27034_3_gram75_run0_eq : (box27034_3_gram73_right.bind (run row27034Orientation.signs 2 0x90629231)) = box27034_3_gram75_run0 := by decide +kernel

private theorem box27034_3_gram75_run : box27034_3_gram73_right.bind (run row27034Orientation.signs 2 0x90629231) = box27034_3_gram75_run0 :=
  box27034_3_gram75_run0_eq

def box27034_3_gram75 : Tree 12 := .close 2 0x90629231
private theorem box27034_3_gram75_checked : box27034_3_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram73_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram75_run (by decide +kernel)

def box27034_3_gram73 : Tree 12 := .split 24 0x904393419143934121303210914393412130321091439341903191439341914393419041914321606140936461436340 0 6 (51005129539627) box27034_3_gram74 box27034_3_gram75
private theorem box27034_3_gram73_checked : box27034_3_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram67_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram73_run box27034_3_gram73_left_eq box27034_3_gram73_right_eq box27034_3_gram74_checked box27034_3_gram75_checked

def box27034_3_gram67 : Tree 12 := .split 10 0x423032102130321021306310321061b021b0b410 4 6 (-63937605559043) box27034_3_gram68 box27034_3_gram73
private theorem box27034_3_gram67_checked : box27034_3_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram66_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram67_run box27034_3_gram67_left_eq box27034_3_gram67_right_eq box27034_3_gram68_checked box27034_3_gram73_checked

private def box27034_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram66_right.bind (run row27034Orientation.signs 3 0x65b050b1b410))).map Grid.toRows)
private def box27034_3_gram76_run0 : Option (Grid 12) := box27034_3_gram76_run0Rows.map Grid.ofRows
private theorem box27034_3_gram76_run0_eq : (box27034_3_gram66_right.bind (run row27034Orientation.signs 3 0x65b050b1b410)) = box27034_3_gram76_run0 := by decide +kernel

private theorem box27034_3_gram76_run : box27034_3_gram66_right.bind (run row27034Orientation.signs 3 0x65b050b1b410) = box27034_3_gram76_run0 :=
  box27034_3_gram76_run0_eq

private def box27034_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram76_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram76_left : Option (Grid 12) := box27034_3_gram76_leftRows.map Grid.ofRows
private theorem box27034_3_gram76_left_eq : splitChild? row27034Orientation.signs box27034_3_gram76_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram76_left := by decide +kernel

private def box27034_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram76_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram76_right : Option (Grid 12) := box27034_3_gram76_rightRows.map Grid.ofRows
private theorem box27034_3_gram76_right_eq : splitChild? row27034Orientation.signs box27034_3_gram76_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram76_right := by decide +kernel

private def box27034_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram76_left.bind (run row27034Orientation.signs 32 0xb92092b690b4b964b264b064423164b042b0b460b2602160b45061402130321061b560b5504154b021b0b4506540b14021303210b451504154b0546042302130321050b121b0b140b496b460))).map Grid.toRows)
private def box27034_3_gram77_run0 : Option (Grid 12) := box27034_3_gram77_run0Rows.map Grid.ofRows
private theorem box27034_3_gram77_run0_eq : (box27034_3_gram76_left.bind (run row27034Orientation.signs 32 0xb92092b690b4b964b264b064423164b042b0b460b2602160b45061402130321061b560b5504154b021b0b4506540b14021303210b451504154b0546042302130321050b121b0b140b496b460)) = box27034_3_gram77_run0 := by decide +kernel

private def box27034_3_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram77_run0.bind (run row27034Orientation.signs 6 0xb92092b690b4b964b264b064))).map Grid.toRows)
private def box27034_3_gram77_run32 : Option (Grid 12) := box27034_3_gram77_run32Rows.map Grid.ofRows
private theorem box27034_3_gram77_run32_eq : (box27034_3_gram77_run0.bind (run row27034Orientation.signs 6 0xb92092b690b4b964b264b064)) = box27034_3_gram77_run32 := by decide +kernel

private theorem box27034_3_gram77_run : box27034_3_gram76_left.bind (run row27034Orientation.signs 38 0xb92092b690b4b964b264b064423164b042b0b460b2602160b45061402130321061b560b5504154b021b0b4506540b14021303210b451504154b0546042302130321050b121b0b140b496b460) = box27034_3_gram77_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0xb92092b690b4b964b264b064423164b042b0b460b2602160b45061402130321061b560b5504154b021b0b4506540b14021303210b451504154b0546042302130321050b121b0b140b496b460 box27034_3_gram77_run0_eq (box27034_3_gram77_run32_eq)

def box27034_3_gram77 : Tree 12 := .close 38 0xb92092b690b4b964b264b064423164b042b0b460b2602160b45061402130321061b560b5504154b021b0b4506540b14021303210b451504154b0546042302130321050b121b0b140b496b460
private theorem box27034_3_gram77_checked : box27034_3_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram77_run (by decide +kernel)

private def box27034_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram76_right.bind (run row27034Orientation.signs 10 0xb05450b3b483504154b05460b3405041b4605460))).map Grid.toRows)
private def box27034_3_gram78_run0 : Option (Grid 12) := box27034_3_gram78_run0Rows.map Grid.ofRows
private theorem box27034_3_gram78_run0_eq : (box27034_3_gram76_right.bind (run row27034Orientation.signs 10 0xb05450b3b483504154b05460b3405041b4605460)) = box27034_3_gram78_run0 := by decide +kernel

private theorem box27034_3_gram78_run : box27034_3_gram76_right.bind (run row27034Orientation.signs 10 0xb05450b3b483504154b05460b3405041b4605460) = box27034_3_gram78_run0 :=
  box27034_3_gram78_run0_eq

def box27034_3_gram78 : Tree 12 := .close 10 0xb05450b3b483504154b05460b3405041b4605460
private theorem box27034_3_gram78_checked : box27034_3_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram76_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram78_run (by decide +kernel)

def box27034_3_gram76 : Tree 12 := .split 3 0x65b050b1b410 4 6 (-63937605559043) box27034_3_gram77 box27034_3_gram78
private theorem box27034_3_gram76_checked : box27034_3_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram66_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram76_run box27034_3_gram76_left_eq box27034_3_gram76_right_eq box27034_3_gram77_checked box27034_3_gram78_checked

def box27034_3_gram66 : Tree 12 := .split 1 0x6140 0 11 (-32721792207815) box27034_3_gram67 box27034_3_gram76
private theorem box27034_3_gram66_checked : box27034_3_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram66_run box27034_3_gram66_left_eq box27034_3_gram66_right_eq box27034_3_gram67_checked box27034_3_gram76_checked

private theorem box27034_3_gram79_run : box27034_3_gram65_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram65_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram65_right

private def box27034_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram65_right 0 0 0 11 (-32721792207815) false).map Grid.toRows)
private def box27034_3_gram79_left : Option (Grid 12) := box27034_3_gram79_leftRows.map Grid.ofRows
private theorem box27034_3_gram79_left_eq : splitChild? row27034Orientation.signs box27034_3_gram65_right 0 0 0 11 (-32721792207815) false = box27034_3_gram79_left := by decide +kernel

private def box27034_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram65_right 0 0 0 11 (-32721792207815) true).map Grid.toRows)
private def box27034_3_gram79_right : Option (Grid 12) := box27034_3_gram79_rightRows.map Grid.ofRows
private theorem box27034_3_gram79_right_eq : splitChild? row27034Orientation.signs box27034_3_gram65_right 0 0 0 11 (-32721792207815) true = box27034_3_gram79_right := by decide +kernel

private def box27034_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram79_left.bind (run row27034Orientation.signs 8 0x60b2b26021306310321060b261b021b0))).map Grid.toRows)
private def box27034_3_gram80_run0 : Option (Grid 12) := box27034_3_gram80_run0Rows.map Grid.ofRows
private theorem box27034_3_gram80_run0_eq : (box27034_3_gram79_left.bind (run row27034Orientation.signs 8 0x60b2b26021306310321060b261b021b0)) = box27034_3_gram80_run0 := by decide +kernel

private theorem box27034_3_gram80_run : box27034_3_gram79_left.bind (run row27034Orientation.signs 8 0x60b2b26021306310321060b261b021b0) = box27034_3_gram80_run0 :=
  box27034_3_gram80_run0_eq

private def box27034_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram80_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram80_left : Option (Grid 12) := box27034_3_gram80_leftRows.map Grid.ofRows
private theorem box27034_3_gram80_left_eq : splitChild? row27034Orientation.signs box27034_3_gram80_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram80_left := by decide +kernel

private def box27034_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram80_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram80_right : Option (Grid 12) := box27034_3_gram80_rightRows.map Grid.ofRows
private theorem box27034_3_gram80_right_eq : splitChild? row27034Orientation.signs box27034_3_gram80_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram80_right := by decide +kernel

private def box27034_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram80_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram81_run0 : Option (Grid 12) := box27034_3_gram81_run0Rows.map Grid.ofRows
private theorem box27034_3_gram81_run0_eq : (box27034_3_gram80_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram81_run0 := by decide +kernel

private theorem box27034_3_gram81_run : box27034_3_gram80_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram81_run0 :=
  box27034_3_gram81_run0_eq

private def box27034_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram81_run0 0 0 0 11 (-56520534105221) false).map Grid.toRows)
private def box27034_3_gram81_left : Option (Grid 12) := box27034_3_gram81_leftRows.map Grid.ofRows
private theorem box27034_3_gram81_left_eq : splitChild? row27034Orientation.signs box27034_3_gram81_run0 0 0 0 11 (-56520534105221) false = box27034_3_gram81_left := by decide +kernel

private def box27034_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram81_run0 0 0 0 11 (-56520534105221) true).map Grid.toRows)
private def box27034_3_gram81_right : Option (Grid 12) := box27034_3_gram81_rightRows.map Grid.ofRows
private theorem box27034_3_gram81_right_eq : splitChild? row27034Orientation.signs box27034_3_gram81_run0 0 0 0 11 (-56520534105221) true = box27034_3_gram81_right := by decide +kernel

private def box27034_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram81_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b340642042969264b48380434260b3404296926484b3b48360b2b2604260b340b48360b24231b260b3404230321060b221b0b460b260b410))).map Grid.toRows)
private def box27034_3_gram82_run0 : Option (Grid 12) := box27034_3_gram82_run0Rows.map Grid.ofRows
private theorem box27034_3_gram82_run0_eq : (box27034_3_gram81_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b340642042969264b48380434260b3404296926484b3b48360b2b2604260b340b48360b24231b260b3404230321060b221b0b460b260b410)) = box27034_3_gram82_run0 := by decide +kernel

private theorem box27034_3_gram82_run : box27034_3_gram81_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b340642042969264b48380434260b3404296926484b3b48360b2b2604260b340b48360b24231b260b3404230321060b221b0b460b260b410) = box27034_3_gram82_run0 :=
  box27034_3_gram82_run0_eq

def box27034_3_gram82 : Tree 12 := .close 31 0xb48384b0b460b340642042969264b48380434260b3404296926484b3b48360b2b2604260b340b48360b24231b260b3404230321060b221b0b460b260b410
private theorem box27034_3_gram82_checked : box27034_3_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram82_run (by decide +kernel)

private def box27034_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram81_right.bind (run row27034Orientation.signs 7 0x42b0b460b2604230321021b0b410))).map Grid.toRows)
private def box27034_3_gram83_run0 : Option (Grid 12) := box27034_3_gram83_run0Rows.map Grid.ofRows
private theorem box27034_3_gram83_run0_eq : (box27034_3_gram81_right.bind (run row27034Orientation.signs 7 0x42b0b460b2604230321021b0b410)) = box27034_3_gram83_run0 := by decide +kernel

private theorem box27034_3_gram83_run : box27034_3_gram81_right.bind (run row27034Orientation.signs 7 0x42b0b460b2604230321021b0b410) = box27034_3_gram83_run0 :=
  box27034_3_gram83_run0_eq

private def box27034_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram83_run0 0 0 4 6 (-87492275760244) false).map Grid.toRows)
private def box27034_3_gram83_left : Option (Grid 12) := box27034_3_gram83_leftRows.map Grid.ofRows
private theorem box27034_3_gram83_left_eq : splitChild? row27034Orientation.signs box27034_3_gram83_run0 0 0 4 6 (-87492275760244) false = box27034_3_gram83_left := by decide +kernel

private def box27034_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram83_run0 0 0 4 6 (-87492275760244) true).map Grid.toRows)
private def box27034_3_gram83_right : Option (Grid 12) := box27034_3_gram83_rightRows.map Grid.ofRows
private theorem box27034_3_gram83_right_eq : splitChild? row27034Orientation.signs box27034_3_gram83_run0 0 0 4 6 (-87492275760244) true = box27034_3_gram83_right := by decide +kernel

private def box27034_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram83_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_3_gram84_run0 : Option (Grid 12) := box27034_3_gram84_run0Rows.map Grid.ofRows
private theorem box27034_3_gram84_run0_eq : (box27034_3_gram83_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_3_gram84_run0 := by decide +kernel

private theorem box27034_3_gram84_run : box27034_3_gram83_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_3_gram84_run0 :=
  box27034_3_gram84_run0_eq

def box27034_3_gram84 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_3_gram84_checked : box27034_3_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram83_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram84_run (by decide +kernel)

private def box27034_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram83_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_3_gram85_run0 : Option (Grid 12) := box27034_3_gram85_run0Rows.map Grid.ofRows
private theorem box27034_3_gram85_run0_eq : (box27034_3_gram83_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_3_gram85_run0 := by decide +kernel

private theorem box27034_3_gram85_run : box27034_3_gram83_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_3_gram85_run0 :=
  box27034_3_gram85_run0_eq

def box27034_3_gram85 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_3_gram85_checked : box27034_3_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram83_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram85_run (by decide +kernel)

def box27034_3_gram83 : Tree 12 := .split 7 0x42b0b460b2604230321021b0b410 4 6 (-87492275760244) box27034_3_gram84 box27034_3_gram85
private theorem box27034_3_gram83_checked : box27034_3_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram83_run box27034_3_gram83_left_eq box27034_3_gram83_right_eq box27034_3_gram84_checked box27034_3_gram85_checked

def box27034_3_gram81 : Tree 12 := .split 1 0x4296 0 11 (-56520534105221) box27034_3_gram82 box27034_3_gram83
private theorem box27034_3_gram81_checked : box27034_3_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram81_run box27034_3_gram81_left_eq box27034_3_gram81_right_eq box27034_3_gram82_checked box27034_3_gram83_checked

private def box27034_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram80_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram86_run0 : Option (Grid 12) := box27034_3_gram86_run0Rows.map Grid.ofRows
private theorem box27034_3_gram86_run0_eq : (box27034_3_gram80_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram86_run0 := by decide +kernel

private theorem box27034_3_gram86_run : box27034_3_gram80_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram86_run0 :=
  box27034_3_gram86_run0_eq

private def box27034_3_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram86_run0 0 0 0 11 (-56520534105221) false).map Grid.toRows)
private def box27034_3_gram86_left : Option (Grid 12) := box27034_3_gram86_leftRows.map Grid.ofRows
private theorem box27034_3_gram86_left_eq : splitChild? row27034Orientation.signs box27034_3_gram86_run0 0 0 0 11 (-56520534105221) false = box27034_3_gram86_left := by decide +kernel

private def box27034_3_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram86_run0 0 0 0 11 (-56520534105221) true).map Grid.toRows)
private def box27034_3_gram86_right : Option (Grid 12) := box27034_3_gram86_rightRows.map Grid.ofRows
private theorem box27034_3_gram86_right_eq : splitChild? row27034Orientation.signs box27034_3_gram86_run0 0 0 0 11 (-56520534105221) true = box27034_3_gram86_right := by decide +kernel

private def box27034_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram86_left.bind (run row27034Orientation.signs 30 0xb084b064b4838463804360b2804184b0634086b484b3b4838043b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b410))).map Grid.toRows)
private def box27034_3_gram87_run0 : Option (Grid 12) := box27034_3_gram87_run0Rows.map Grid.ofRows
private theorem box27034_3_gram87_run0_eq : (box27034_3_gram86_left.bind (run row27034Orientation.signs 30 0xb084b064b4838463804360b2804184b0634086b484b3b4838043b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b410)) = box27034_3_gram87_run0 := by decide +kernel

private theorem box27034_3_gram87_run : box27034_3_gram86_left.bind (run row27034Orientation.signs 30 0xb084b064b4838463804360b2804184b0634086b484b3b4838043b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b410) = box27034_3_gram87_run0 :=
  box27034_3_gram87_run0_eq

def box27034_3_gram87 : Tree 12 := .close 30 0xb084b064b4838463804360b2804184b0634086b484b3b4838043b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b410
private theorem box27034_3_gram87_checked : box27034_3_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram86_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram87_run (by decide +kernel)

private def box27034_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram86_right.bind (run row27034Orientation.signs 11 0x32b0b34060b242b0b460b2604230b32060b2b260b410))).map Grid.toRows)
private def box27034_3_gram88_run0 : Option (Grid 12) := box27034_3_gram88_run0Rows.map Grid.ofRows
private theorem box27034_3_gram88_run0_eq : (box27034_3_gram86_right.bind (run row27034Orientation.signs 11 0x32b0b34060b242b0b460b2604230b32060b2b260b410)) = box27034_3_gram88_run0 := by decide +kernel

private theorem box27034_3_gram88_run : box27034_3_gram86_right.bind (run row27034Orientation.signs 11 0x32b0b34060b242b0b460b2604230b32060b2b260b410) = box27034_3_gram88_run0 :=
  box27034_3_gram88_run0_eq

private def box27034_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram88_run0 0 0 4 6 (-40382935357843) false).map Grid.toRows)
private def box27034_3_gram88_left : Option (Grid 12) := box27034_3_gram88_leftRows.map Grid.ofRows
private theorem box27034_3_gram88_left_eq : splitChild? row27034Orientation.signs box27034_3_gram88_run0 0 0 4 6 (-40382935357843) false = box27034_3_gram88_left := by decide +kernel

private def box27034_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram88_run0 0 0 4 6 (-40382935357843) true).map Grid.toRows)
private def box27034_3_gram88_right : Option (Grid 12) := box27034_3_gram88_rightRows.map Grid.ofRows
private theorem box27034_3_gram88_right_eq : splitChild? row27034Orientation.signs box27034_3_gram88_run0 0 0 4 6 (-40382935357843) true = box27034_3_gram88_right := by decide +kernel

private def box27034_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram88_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_3_gram89_run0 : Option (Grid 12) := box27034_3_gram89_run0Rows.map Grid.ofRows
private theorem box27034_3_gram89_run0_eq : (box27034_3_gram88_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_3_gram89_run0 := by decide +kernel

private theorem box27034_3_gram89_run : box27034_3_gram88_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_3_gram89_run0 :=
  box27034_3_gram89_run0_eq

def box27034_3_gram89 : Tree 12 := .close 3 0x429692644260
private theorem box27034_3_gram89_checked : box27034_3_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram88_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram89_run (by decide +kernel)

private def box27034_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram88_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340))).map Grid.toRows)
private def box27034_3_gram90_run0 : Option (Grid 12) := box27034_3_gram90_run0Rows.map Grid.ofRows
private theorem box27034_3_gram90_run0_eq : (box27034_3_gram88_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340)) = box27034_3_gram90_run0 := by decide +kernel

private theorem box27034_3_gram90_run : box27034_3_gram88_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340) = box27034_3_gram90_run0 :=
  box27034_3_gram90_run0_eq

def box27034_3_gram90 : Tree 12 := .close 7 0x3194936232404296926442606340
private theorem box27034_3_gram90_checked : box27034_3_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram90_run (by decide +kernel)

def box27034_3_gram88 : Tree 12 := .split 11 0x32b0b34060b242b0b460b2604230b32060b2b260b410 4 6 (-40382935357843) box27034_3_gram89 box27034_3_gram90
private theorem box27034_3_gram88_checked : box27034_3_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram88_run box27034_3_gram88_left_eq box27034_3_gram88_right_eq box27034_3_gram89_checked box27034_3_gram90_checked

def box27034_3_gram86 : Tree 12 := .split 1 0x4296 0 11 (-56520534105221) box27034_3_gram87 box27034_3_gram88
private theorem box27034_3_gram86_checked : box27034_3_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram80_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram86_run box27034_3_gram86_left_eq box27034_3_gram86_right_eq box27034_3_gram87_checked box27034_3_gram88_checked

def box27034_3_gram80 : Tree 12 := .split 8 0x60b2b26021306310321060b261b021b0 4 6 (-63937605559043) box27034_3_gram81 box27034_3_gram86
private theorem box27034_3_gram80_checked : box27034_3_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram80_run box27034_3_gram80_left_eq box27034_3_gram80_right_eq box27034_3_gram81_checked box27034_3_gram86_checked

private def box27034_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram79_right.bind (run row27034Orientation.signs 4 0x60b250b161b0b410))).map Grid.toRows)
private def box27034_3_gram91_run0 : Option (Grid 12) := box27034_3_gram91_run0Rows.map Grid.ofRows
private theorem box27034_3_gram91_run0_eq : (box27034_3_gram79_right.bind (run row27034Orientation.signs 4 0x60b250b161b0b410)) = box27034_3_gram91_run0 := by decide +kernel

private theorem box27034_3_gram91_run : box27034_3_gram79_right.bind (run row27034Orientation.signs 4 0x60b250b161b0b410) = box27034_3_gram91_run0 :=
  box27034_3_gram91_run0_eq

private def box27034_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram91_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram91_left : Option (Grid 12) := box27034_3_gram91_leftRows.map Grid.ofRows
private theorem box27034_3_gram91_left_eq : splitChild? row27034Orientation.signs box27034_3_gram91_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram91_left := by decide +kernel

private def box27034_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram91_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram91_right : Option (Grid 12) := box27034_3_gram91_rightRows.map Grid.ofRows
private theorem box27034_3_gram91_right_eq : splitChild? row27034Orientation.signs box27034_3_gram91_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram91_right := by decide +kernel

private def box27034_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram91_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_3_gram92_run0 : Option (Grid 12) := box27034_3_gram92_run0Rows.map Grid.ofRows
private theorem box27034_3_gram92_run0_eq : (box27034_3_gram91_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_3_gram92_run0 := by decide +kernel

private theorem box27034_3_gram92_run : box27034_3_gram91_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_3_gram92_run0 :=
  box27034_3_gram92_run0_eq

private def box27034_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram92_run0 0 0 0 6 (118647205940265) false).map Grid.toRows)
private def box27034_3_gram92_left : Option (Grid 12) := box27034_3_gram92_leftRows.map Grid.ofRows
private theorem box27034_3_gram92_left_eq : splitChild? row27034Orientation.signs box27034_3_gram92_run0 0 0 0 6 (118647205940265) false = box27034_3_gram92_left := by decide +kernel

private def box27034_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram92_run0 0 0 0 6 (118647205940265) true).map Grid.toRows)
private def box27034_3_gram92_right : Option (Grid 12) := box27034_3_gram92_rightRows.map Grid.ofRows
private theorem box27034_3_gram92_right_eq : splitChild? row27034Orientation.signs box27034_3_gram92_run0 0 0 0 6 (118647205940265) true = box27034_3_gram92_right := by decide +kernel

private def box27034_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram92_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310))).map Grid.toRows)
private def box27034_3_gram93_run0 : Option (Grid 12) := box27034_3_gram93_run0Rows.map Grid.ofRows
private theorem box27034_3_gram93_run0_eq : (box27034_3_gram92_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310)) = box27034_3_gram93_run0 := by decide +kernel

private theorem box27034_3_gram93_run : box27034_3_gram92_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310) = box27034_3_gram93_run0 :=
  box27034_3_gram93_run0_eq

private def box27034_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram93_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram93_left : Option (Grid 12) := box27034_3_gram93_leftRows.map Grid.ofRows
private theorem box27034_3_gram93_left_eq : splitChild? row27034Orientation.signs box27034_3_gram93_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram93_left := by decide +kernel

private def box27034_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram93_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram93_right : Option (Grid 12) := box27034_3_gram93_rightRows.map Grid.ofRows
private theorem box27034_3_gram93_right_eq : splitChild? row27034Orientation.signs box27034_3_gram93_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram93_right := by decide +kernel

private def box27034_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram93_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340))).map Grid.toRows)
private def box27034_3_gram94_run0 : Option (Grid 12) := box27034_3_gram94_run0Rows.map Grid.ofRows
private theorem box27034_3_gram94_run0_eq : (box27034_3_gram93_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340)) = box27034_3_gram94_run0 := by decide +kernel

private theorem box27034_3_gram94_run : box27034_3_gram93_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340) = box27034_3_gram94_run0 :=
  box27034_3_gram94_run0_eq

def box27034_3_gram94 : Tree 12 := .close 7 0x6420429692b3b96332b0b260b340
private theorem box27034_3_gram94_checked : box27034_3_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram94_run (by decide +kernel)

private def box27034_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram93_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340))).map Grid.toRows)
private def box27034_3_gram95_run0 : Option (Grid 12) := box27034_3_gram95_run0Rows.map Grid.ofRows
private theorem box27034_3_gram95_run0_eq : (box27034_3_gram93_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340)) = box27034_3_gram95_run0 := by decide +kernel

private theorem box27034_3_gram95_run : box27034_3_gram93_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340) = box27034_3_gram95_run0 :=
  box27034_3_gram95_run0_eq

def box27034_3_gram95 : Tree 12 := .close 6 0x6420429692b3b96332b0b340
private theorem box27034_3_gram95_checked : box27034_3_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram95_run (by decide +kernel)

def box27034_3_gram93 : Tree 12 := .split 6 0x936442b0b460b26063406310 0 11 (-8923050310409) box27034_3_gram94 box27034_3_gram95
private theorem box27034_3_gram93_checked : box27034_3_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram92_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram93_run box27034_3_gram93_left_eq box27034_3_gram93_right_eq box27034_3_gram94_checked box27034_3_gram95_checked

private def box27034_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram92_right.bind (run row27034Orientation.signs 16 0x6420429692644296926442604231421060b2b2602160614061436340631061b0))).map Grid.toRows)
private def box27034_3_gram96_run0 : Option (Grid 12) := box27034_3_gram96_run0Rows.map Grid.ofRows
private theorem box27034_3_gram96_run0_eq : (box27034_3_gram92_right.bind (run row27034Orientation.signs 16 0x6420429692644296926442604231421060b2b2602160614061436340631061b0)) = box27034_3_gram96_run0 := by decide +kernel

private theorem box27034_3_gram96_run : box27034_3_gram92_right.bind (run row27034Orientation.signs 16 0x6420429692644296926442604231421060b2b2602160614061436340631061b0) = box27034_3_gram96_run0 :=
  box27034_3_gram96_run0_eq

def box27034_3_gram96 : Tree 12 := .close 16 0x6420429692644296926442604231421060b2b2602160614061436340631061b0
private theorem box27034_3_gram96_checked : box27034_3_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram92_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram96_run (by decide +kernel)

def box27034_3_gram92 : Tree 12 := .split 2 0x42966140 0 6 (118647205940265) box27034_3_gram93 box27034_3_gram96
private theorem box27034_3_gram92_checked : box27034_3_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram91_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram92_run box27034_3_gram92_left_eq box27034_3_gram92_right_eq box27034_3_gram93_checked box27034_3_gram96_checked

private theorem box27034_3_gram97_run : box27034_3_gram91_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram91_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram91_right

private def box27034_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram91_right 0 0 0 6 (118647205940265) false).map Grid.toRows)
private def box27034_3_gram97_left : Option (Grid 12) := box27034_3_gram97_leftRows.map Grid.ofRows
private theorem box27034_3_gram97_left_eq : splitChild? row27034Orientation.signs box27034_3_gram91_right 0 0 0 6 (118647205940265) false = box27034_3_gram97_left := by decide +kernel

private def box27034_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram91_right 0 0 0 6 (118647205940265) true).map Grid.toRows)
private def box27034_3_gram97_right : Option (Grid 12) := box27034_3_gram97_rightRows.map Grid.ofRows
private theorem box27034_3_gram97_right_eq : splitChild? row27034Orientation.signs box27034_3_gram91_right 0 0 0 6 (118647205940265) true = box27034_3_gram97_right := by decide +kernel

private def box27034_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram97_left.bind (run row27034Orientation.signs 19 0x40b5b451504154b0b150b1405061b45165b0b46054606540b4105061b1606140614363406310))).map Grid.toRows)
private def box27034_3_gram98_run0 : Option (Grid 12) := box27034_3_gram98_run0Rows.map Grid.ofRows
private theorem box27034_3_gram98_run0_eq : (box27034_3_gram97_left.bind (run row27034Orientation.signs 19 0x40b5b451504154b0b150b1405061b45165b0b46054606540b4105061b1606140614363406310)) = box27034_3_gram98_run0 := by decide +kernel

private theorem box27034_3_gram98_run : box27034_3_gram97_left.bind (run row27034Orientation.signs 19 0x40b5b451504154b0b150b1405061b45165b0b46054606540b4105061b1606140614363406310) = box27034_3_gram98_run0 :=
  box27034_3_gram98_run0_eq

def box27034_3_gram98 : Tree 12 := .close 19 0x40b5b451504154b0b150b1405061b45165b0b46054606540b4105061b1606140614363406310
private theorem box27034_3_gram98_checked : box27034_3_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram98_run (by decide +kernel)

private def box27034_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram97_right.bind (run row27034Orientation.signs 10 0x421021606140614360b263406310906461b0b260))).map Grid.toRows)
private def box27034_3_gram99_run0 : Option (Grid 12) := box27034_3_gram99_run0Rows.map Grid.ofRows
private theorem box27034_3_gram99_run0_eq : (box27034_3_gram97_right.bind (run row27034Orientation.signs 10 0x421021606140614360b263406310906461b0b260)) = box27034_3_gram99_run0 := by decide +kernel

private theorem box27034_3_gram99_run : box27034_3_gram97_right.bind (run row27034Orientation.signs 10 0x421021606140614360b263406310906461b0b260) = box27034_3_gram99_run0 :=
  box27034_3_gram99_run0_eq

private def box27034_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram99_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram99_left : Option (Grid 12) := box27034_3_gram99_leftRows.map Grid.ofRows
private theorem box27034_3_gram99_left_eq : splitChild? row27034Orientation.signs box27034_3_gram99_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram99_left := by decide +kernel

private def box27034_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram99_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram99_right : Option (Grid 12) := box27034_3_gram99_rightRows.map Grid.ofRows
private theorem box27034_3_gram99_right_eq : splitChild? row27034Orientation.signs box27034_3_gram99_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram99_right := by decide +kernel

private def box27034_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram99_left.bind (run row27034Orientation.signs 25 0x904393629062934190316340926491439362934132b0b2604260b34093649264916460b242b0b460b2606340614060b2b410))).map Grid.toRows)
private def box27034_3_gram100_run0 : Option (Grid 12) := box27034_3_gram100_run0Rows.map Grid.ofRows
private theorem box27034_3_gram100_run0_eq : (box27034_3_gram99_left.bind (run row27034Orientation.signs 25 0x904393629062934190316340926491439362934132b0b2604260b34093649264916460b242b0b460b2606340614060b2b410)) = box27034_3_gram100_run0 := by decide +kernel

private theorem box27034_3_gram100_run : box27034_3_gram99_left.bind (run row27034Orientation.signs 25 0x904393629062934190316340926491439362934132b0b2604260b34093649264916460b242b0b460b2606340614060b2b410) = box27034_3_gram100_run0 :=
  box27034_3_gram100_run0_eq

def box27034_3_gram100 : Tree 12 := .close 25 0x904393629062934190316340926491439362934132b0b2604260b34093649264916460b242b0b460b2606340614060b2b410
private theorem box27034_3_gram100_checked : box27034_3_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram100_run (by decide +kernel)

private def box27034_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram99_right.bind (run row27034Orientation.signs 22 0xb094b9649064906264b092b0b450b9649062504154b0b460b4109264546360b2506165b042b0b260b160b430))).map Grid.toRows)
private def box27034_3_gram101_run0 : Option (Grid 12) := box27034_3_gram101_run0Rows.map Grid.ofRows
private theorem box27034_3_gram101_run0_eq : (box27034_3_gram99_right.bind (run row27034Orientation.signs 22 0xb094b9649064906264b092b0b450b9649062504154b0b460b4109264546360b2506165b042b0b260b160b430)) = box27034_3_gram101_run0 := by decide +kernel

private theorem box27034_3_gram101_run : box27034_3_gram99_right.bind (run row27034Orientation.signs 22 0xb094b9649064906264b092b0b450b9649062504154b0b460b4109264546360b2506165b042b0b260b160b430) = box27034_3_gram101_run0 :=
  box27034_3_gram101_run0_eq

def box27034_3_gram101 : Tree 12 := .close 22 0xb094b9649064906264b092b0b450b9649062504154b0b460b4109264546360b2506165b042b0b260b160b430
private theorem box27034_3_gram101_checked : box27034_3_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram99_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram101_run (by decide +kernel)

def box27034_3_gram99 : Tree 12 := .split 10 0x421021606140614360b263406310906461b0b260 0 11 (-8923050310409) box27034_3_gram100 box27034_3_gram101
private theorem box27034_3_gram99_checked : box27034_3_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram99_run box27034_3_gram99_left_eq box27034_3_gram99_right_eq box27034_3_gram100_checked box27034_3_gram101_checked

def box27034_3_gram97 : Tree 12 := .split 0 0x0 0 6 (118647205940265) box27034_3_gram98 box27034_3_gram99
private theorem box27034_3_gram97_checked : box27034_3_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram97_run box27034_3_gram97_left_eq box27034_3_gram97_right_eq box27034_3_gram98_checked box27034_3_gram99_checked

def box27034_3_gram91 : Tree 12 := .split 4 0x60b250b161b0b410 4 6 (-63937605559043) box27034_3_gram92 box27034_3_gram97
private theorem box27034_3_gram91_checked : box27034_3_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram79_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram91_run box27034_3_gram91_left_eq box27034_3_gram91_right_eq box27034_3_gram92_checked box27034_3_gram97_checked

def box27034_3_gram79 : Tree 12 := .split 0 0x0 0 11 (-32721792207815) box27034_3_gram80 box27034_3_gram91
private theorem box27034_3_gram79_checked : box27034_3_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram79_run box27034_3_gram79_left_eq box27034_3_gram79_right_eq box27034_3_gram80_checked box27034_3_gram91_checked

def box27034_3_gram65 : Tree 12 := .split 0 0x0 0 6 (85181993922612) box27034_3_gram66 box27034_3_gram79
theorem box27034_3_gram65_checked : box27034_3_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram65_run box27034_3_gram65_left_eq box27034_3_gram65_right_eq box27034_3_gram66_checked box27034_3_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
