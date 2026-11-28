module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_17_gram60_run0 : Option (Grid 12) := box30328_17_gram60_run0Rows.map Grid.ofRows
private theorem box30328_17_gram60_run0_eq : (box30328_17_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_17_gram60_run0 := by decide +kernel

private theorem box30328_17_gram60_run : box30328_17_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_17_gram60_run0 :=
  box30328_17_gram60_run0_eq

private def box30328_17_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram60_run0 0 0 0 5 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram60_left : Option (Grid 12) := box30328_17_gram60_leftRows.map Grid.ofRows
private theorem box30328_17_gram60_left_eq : splitChild? row30328Orientation.signs box30328_17_gram60_run0 0 0 0 5 (91901038730146) false = box30328_17_gram60_left := by decide +kernel

private def box30328_17_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram60_run0 0 0 0 5 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram60_right : Option (Grid 12) := box30328_17_gram60_rightRows.map Grid.ofRows
private theorem box30328_17_gram60_right_eq : splitChild? row30328Orientation.signs box30328_17_gram60_run0 0 0 0 5 (91901038730146) true = box30328_17_gram60_right := by decide +kernel

private def box30328_17_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram60_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram61_run0 : Option (Grid 12) := box30328_17_gram61_run0Rows.map Grid.ofRows
private theorem box30328_17_gram61_run0_eq : (box30328_17_gram60_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram61_run0 := by decide +kernel

private theorem box30328_17_gram61_run : box30328_17_gram60_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram61_run0 :=
  box30328_17_gram61_run0_eq

private def box30328_17_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram61_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram61_left : Option (Grid 12) := box30328_17_gram61_leftRows.map Grid.ofRows
private theorem box30328_17_gram61_left_eq : splitChild? row30328Orientation.signs box30328_17_gram61_run0 0 0 0 7 (137985745758451) false = box30328_17_gram61_left := by decide +kernel

private def box30328_17_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram61_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram61_right : Option (Grid 12) := box30328_17_gram61_rightRows.map Grid.ofRows
private theorem box30328_17_gram61_right_eq : splitChild? row30328Orientation.signs box30328_17_gram61_run0 0 0 0 7 (137985745758451) true = box30328_17_gram61_right := by decide +kernel

private theorem box30328_17_gram62_run : box30328_17_gram61_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram61_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram61_left

private def box30328_17_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram61_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram62_left : Option (Grid 12) := box30328_17_gram62_leftRows.map Grid.ofRows
private theorem box30328_17_gram62_left_eq : splitChild? row30328Orientation.signs box30328_17_gram61_left 0 0 5 7 (-185622415560506) false = box30328_17_gram62_left := by decide +kernel

private def box30328_17_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram61_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram62_right : Option (Grid 12) := box30328_17_gram62_rightRows.map Grid.ofRows
private theorem box30328_17_gram62_right_eq : splitChild? row30328Orientation.signs box30328_17_gram61_left 0 0 5 7 (-185622415560506) true = box30328_17_gram62_right := by decide +kernel

private def box30328_17_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram62_left.bind (run row30328Orientation.signs 32 0x63203276607363727632321063b872b531a58653a372637265b0a1b0b3a0b2505320b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram63_run0 : Option (Grid 12) := box30328_17_gram63_run0Rows.map Grid.ofRows
private theorem box30328_17_gram63_run0_eq : (box30328_17_gram62_left.bind (run row30328Orientation.signs 32 0x63203276607363727632321063b872b531a58653a372637265b0a1b0b3a0b2505320b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_17_gram63_run0 := by decide +kernel

private def box30328_17_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram63_run0.bind (run row30328Orientation.signs 11 0x63203276607363727632321063b872b531a58653a372))).map Grid.toRows)
private def box30328_17_gram63_run32 : Option (Grid 12) := box30328_17_gram63_run32Rows.map Grid.ofRows
private theorem box30328_17_gram63_run32_eq : (box30328_17_gram63_run0.bind (run row30328Orientation.signs 11 0x63203276607363727632321063b872b531a58653a372)) = box30328_17_gram63_run32 := by decide +kernel

private theorem box30328_17_gram63_run : box30328_17_gram62_left.bind (run row30328Orientation.signs 43 0x63203276607363727632321063b872b531a58653a372637265b0a1b0b3a0b2505320b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_17_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x63203276607363727632321063b872b531a58653a372637265b0a1b0b3a0b2505320b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_17_gram63_run0_eq (box30328_17_gram63_run32_eq)

def box30328_17_gram63 : Tree 12 := .close 43 0x63203276607363727632321063b872b531a58653a372637265b0a1b0b3a0b2505320b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_17_gram63_checked : box30328_17_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram63_run (by decide +kernel)

private def box30328_17_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram62_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072327072b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram64_run0 : Option (Grid 12) := box30328_17_gram64_run0Rows.map Grid.ofRows
private theorem box30328_17_gram64_run0_eq : (box30328_17_gram62_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072327072b5b2a5ba75)) = box30328_17_gram64_run0 := by decide +kernel

private theorem box30328_17_gram64_run : box30328_17_gram62_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072327072b5b2a5ba75) = box30328_17_gram64_run0 :=
  box30328_17_gram64_run0_eq

private def box30328_17_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram64_run0 0 0 0 5 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram64_left : Option (Grid 12) := box30328_17_gram64_leftRows.map Grid.ofRows
private theorem box30328_17_gram64_left_eq : splitChild? row30328Orientation.signs box30328_17_gram64_run0 0 0 0 5 (80379861973070) false = box30328_17_gram64_left := by decide +kernel

private def box30328_17_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram64_run0 0 0 0 5 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram64_right : Option (Grid 12) := box30328_17_gram64_rightRows.map Grid.ofRows
private theorem box30328_17_gram64_right_eq : splitChild? row30328Orientation.signs box30328_17_gram64_run0 0 0 0 5 (80379861973070) true = box30328_17_gram64_right := by decide +kernel

private theorem box30328_17_gram65_run : box30328_17_gram64_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram64_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram64_left

private def box30328_17_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram64_left 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram65_left : Option (Grid 12) := box30328_17_gram65_leftRows.map Grid.ofRows
private theorem box30328_17_gram65_left_eq : splitChild? row30328Orientation.signs box30328_17_gram64_left 0 0 0 7 (126464569001375) false = box30328_17_gram65_left := by decide +kernel

private def box30328_17_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram64_left 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram65_right : Option (Grid 12) := box30328_17_gram65_rightRows.map Grid.ofRows
private theorem box30328_17_gram65_right_eq : splitChild? row30328Orientation.signs box30328_17_gram64_left 0 0 0 7 (126464569001375) true = box30328_17_gram65_right := by decide +kernel

private def box30328_17_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250))).map Grid.toRows)
private def box30328_17_gram66_run0 : Option (Grid 12) := box30328_17_gram66_run0Rows.map Grid.ofRows
private theorem box30328_17_gram66_run0_eq : (box30328_17_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250)) = box30328_17_gram66_run0 := by decide +kernel

private theorem box30328_17_gram66_run : box30328_17_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250) = box30328_17_gram66_run0 :=
  box30328_17_gram66_run0_eq

def box30328_17_gram66 : Tree 12 := .close 7 0xb0a5b075b073b3a2a07232707250
private theorem box30328_17_gram66_checked : box30328_17_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram66_run (by decide +kernel)

private def box30328_17_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram65_right.bind (run row30328Orientation.signs 11 0xb75050b7b0a5a075b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_17_gram67_run0 : Option (Grid 12) := box30328_17_gram67_run0Rows.map Grid.ofRows
private theorem box30328_17_gram67_run0_eq : (box30328_17_gram65_right.bind (run row30328Orientation.signs 11 0xb75050b7b0a5a075b073b3a2a372a072327072507230)) = box30328_17_gram67_run0 := by decide +kernel

private theorem box30328_17_gram67_run : box30328_17_gram65_right.bind (run row30328Orientation.signs 11 0xb75050b7b0a5a075b073b3a2a372a072327072507230) = box30328_17_gram67_run0 :=
  box30328_17_gram67_run0_eq

def box30328_17_gram67 : Tree 12 := .close 11 0xb75050b7b0a5a075b073b3a2a372a072327072507230
private theorem box30328_17_gram67_checked : box30328_17_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram67_run (by decide +kernel)

def box30328_17_gram65 : Tree 12 := .split 0 0x0 0 7 (126464569001375) box30328_17_gram66 box30328_17_gram67
private theorem box30328_17_gram65_checked : box30328_17_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram64_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram65_run box30328_17_gram65_left_eq box30328_17_gram65_right_eq box30328_17_gram66_checked box30328_17_gram67_checked

private def box30328_17_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram64_right.bind (run row30328Orientation.signs 32 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073b052b3a0b210b073b3a0b073b0522150))).map Grid.toRows)
private def box30328_17_gram68_run0 : Option (Grid 12) := box30328_17_gram68_run0Rows.map Grid.ofRows
private theorem box30328_17_gram68_run0_eq : (box30328_17_gram64_right.bind (run row30328Orientation.signs 32 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073b052b3a0b210b073b3a0b073b0522150)) = box30328_17_gram68_run0 := by decide +kernel

private def box30328_17_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram68_run0.bind (run row30328Orientation.signs 20 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073))).map Grid.toRows)
private def box30328_17_gram68_run32 : Option (Grid 12) := box30328_17_gram68_run32Rows.map Grid.ofRows
private theorem box30328_17_gram68_run32_eq : (box30328_17_gram68_run0.bind (run row30328Orientation.signs 20 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073)) = box30328_17_gram68_run32 := by decide +kernel

private theorem box30328_17_gram68_run : box30328_17_gram64_right.bind (run row30328Orientation.signs 52 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073b052b3a0b210b073b3a0b073b0522150) = box30328_17_gram68_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073b052b3a0b210b073b3a0b073b0522150 box30328_17_gram68_run0_eq (box30328_17_gram68_run32_eq)

def box30328_17_gram68 : Tree 12 := .close 52 0x50313120321053b7b35231505320321053b731b771a5a132b3a0325053207120312053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073b052b3a0b210b073b3a0b073b0522150
private theorem box30328_17_gram68_checked : box30328_17_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram68_run (by decide +kernel)

def box30328_17_gram64 : Tree 12 := .split 7 0xb3a7a372a072327072b5b2a5ba75 0 5 (80379861973070) box30328_17_gram65 box30328_17_gram68
private theorem box30328_17_gram64_checked : box30328_17_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram64_run box30328_17_gram64_left_eq box30328_17_gram64_right_eq box30328_17_gram65_checked box30328_17_gram68_checked

def box30328_17_gram62 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram63 box30328_17_gram64
private theorem box30328_17_gram62_checked : box30328_17_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram62_run box30328_17_gram62_left_eq box30328_17_gram62_right_eq box30328_17_gram63_checked box30328_17_gram64_checked

private def box30328_17_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_17_gram69_run0 : Option (Grid 12) := box30328_17_gram69_run0Rows.map Grid.ofRows
private theorem box30328_17_gram69_run0_eq : (box30328_17_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230)) = box30328_17_gram69_run0 := by decide +kernel

private theorem box30328_17_gram69_run : box30328_17_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230) = box30328_17_gram69_run0 :=
  box30328_17_gram69_run0_eq

def box30328_17_gram69 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230
private theorem box30328_17_gram69_checked : box30328_17_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram69_run (by decide +kernel)

def box30328_17_gram61 : Tree 12 := .split 1 0x2150 0 7 (137985745758451) box30328_17_gram62 box30328_17_gram69
private theorem box30328_17_gram61_checked : box30328_17_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram61_run box30328_17_gram61_left_eq box30328_17_gram61_right_eq box30328_17_gram62_checked box30328_17_gram69_checked

private def box30328_17_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram60_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_17_gram70_run0 : Option (Grid 12) := box30328_17_gram70_run0Rows.map Grid.ofRows
private theorem box30328_17_gram70_run0_eq : (box30328_17_gram60_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_17_gram70_run0 := by decide +kernel

private theorem box30328_17_gram70_run : box30328_17_gram60_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_17_gram70_run0 :=
  box30328_17_gram70_run0_eq

private def box30328_17_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram70_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram70_left : Option (Grid 12) := box30328_17_gram70_leftRows.map Grid.ofRows
private theorem box30328_17_gram70_left_eq : splitChild? row30328Orientation.signs box30328_17_gram70_run0 0 0 0 7 (137985745758451) false = box30328_17_gram70_left := by decide +kernel

private def box30328_17_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram70_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram70_right : Option (Grid 12) := box30328_17_gram70_rightRows.map Grid.ofRows
private theorem box30328_17_gram70_right_eq : splitChild? row30328Orientation.signs box30328_17_gram70_run0 0 0 0 7 (137985745758451) true = box30328_17_gram70_right := by decide +kernel

private theorem box30328_17_gram71_run : box30328_17_gram70_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram70_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram70_left

private def box30328_17_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram70_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram71_left : Option (Grid 12) := box30328_17_gram71_leftRows.map Grid.ofRows
private theorem box30328_17_gram71_left_eq : splitChild? row30328Orientation.signs box30328_17_gram70_left 0 0 5 7 (-185622415560506) false = box30328_17_gram71_left := by decide +kernel

private def box30328_17_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram70_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram71_right : Option (Grid 12) := box30328_17_gram71_rightRows.map Grid.ofRows
private theorem box30328_17_gram71_right_eq : splitChild? row30328Orientation.signs box30328_17_gram70_left 0 0 5 7 (-185622415560506) true = box30328_17_gram71_right := by decide +kernel

private def box30328_17_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram71_left.bind (run row30328Orientation.signs 32 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320321031a5a372a072a1b05320321053b772b531a5b052a051a1b0b3a05320b21053b7b073a372b3a032a0b073b3a2a672a372a072b0523270a8b572b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram72_run0 : Option (Grid 12) := box30328_17_gram72_run0Rows.map Grid.ofRows
private theorem box30328_17_gram72_run0_eq : (box30328_17_gram71_left.bind (run row30328Orientation.signs 32 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320321031a5a372a072a1b05320321053b772b531a5b052a051a1b0b3a05320b21053b7b073a372b3a032a0b073b3a2a672a372a072b0523270a8b572b5b2a5ba75)) = box30328_17_gram72_run0 := by decide +kernel

private def box30328_17_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram72_run0.bind (run row30328Orientation.signs 32 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320))).map Grid.toRows)
private def box30328_17_gram72_run32 : Option (Grid 12) := box30328_17_gram72_run32Rows.map Grid.ofRows
private theorem box30328_17_gram72_run32_eq : (box30328_17_gram72_run0.bind (run row30328Orientation.signs 32 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320)) = box30328_17_gram72_run32 := by decide +kernel

private def box30328_17_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram72_run32.bind (run row30328Orientation.signs 13 0x706363726052763063b8658360738672637260528732321063b8))).map Grid.toRows)
private def box30328_17_gram72_run64 : Option (Grid 12) := box30328_17_gram72_run64Rows.map Grid.ofRows
private theorem box30328_17_gram72_run64_eq : (box30328_17_gram72_run32.bind (run row30328Orientation.signs 13 0x706363726052763063b8658360738672637260528732321063b8)) = box30328_17_gram72_run64 := by decide +kernel

private theorem box30328_17_gram72_run : box30328_17_gram71_left.bind (run row30328Orientation.signs 77 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320321031a5a372a072a1b05320321053b772b531a5b052a051a1b0b3a05320b21053b7b073a372b3a032a0b073b3a2a672a372a072b0523270a8b572b5b2a5ba75) = box30328_17_gram72_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320321031a5a372a072a1b05320321053b772b531a5b052a051a1b0b3a05320b21053b7b073a372b3a032a0b073b3a2a672a372a072b0523270a8b572b5b2a5ba75 box30328_17_gram72_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320 box30328_17_gram72_run32_eq (box30328_17_gram72_run64_eq))

def box30328_17_gram72 : Tree 12 := .close 77 0x706363726052763063b8658360738672637260528732321063b882b631a5658382538672a3726372865286a05320321063b882b631a587a3a8538253a37286a05320321031a5a853a372605282305320321031a56572a3725320321031a5a372a072a1b05320321053b772b531a5b052a051a1b0b3a05320b21053b7b073a372b3a032a0b073b3a2a672a372a072b0523270a8b572b5b2a5ba75
private theorem box30328_17_gram72_checked : box30328_17_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram72_run (by decide +kernel)

private def box30328_17_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram73_run0 : Option (Grid 12) := box30328_17_gram73_run0Rows.map Grid.ofRows
private theorem box30328_17_gram73_run0_eq : (box30328_17_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_17_gram73_run0 := by decide +kernel

private theorem box30328_17_gram73_run : box30328_17_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_17_gram73_run0 :=
  box30328_17_gram73_run0_eq

private def box30328_17_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram73_run0 0 0 0 5 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram73_left : Option (Grid 12) := box30328_17_gram73_leftRows.map Grid.ofRows
private theorem box30328_17_gram73_left_eq : splitChild? row30328Orientation.signs box30328_17_gram73_run0 0 0 0 5 (103422215487222) false = box30328_17_gram73_left := by decide +kernel

private def box30328_17_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram73_run0 0 0 0 5 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram73_right : Option (Grid 12) := box30328_17_gram73_rightRows.map Grid.ofRows
private theorem box30328_17_gram73_right_eq : splitChild? row30328Orientation.signs box30328_17_gram73_run0 0 0 0 5 (103422215487222) true = box30328_17_gram73_right := by decide +kernel

private def box30328_17_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram73_left.bind (run row30328Orientation.signs 32 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150))).map Grid.toRows)
private def box30328_17_gram74_run0 : Option (Grid 12) := box30328_17_gram74_run0Rows.map Grid.ofRows
private theorem box30328_17_gram74_run0_eq : (box30328_17_gram73_left.bind (run row30328Orientation.signs 32 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150)) = box30328_17_gram74_run0 := by decide +kernel

private def box30328_17_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram74_run0.bind (run row30328Orientation.signs 32 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310))).map Grid.toRows)
private def box30328_17_gram74_run32 : Option (Grid 12) := box30328_17_gram74_run32Rows.map Grid.ofRows
private theorem box30328_17_gram74_run32_eq : (box30328_17_gram74_run0.bind (run row30328Orientation.signs 32 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310)) = box30328_17_gram74_run32 := by decide +kernel

private def box30328_17_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram74_run32.bind (run row30328Orientation.signs 9 0x852082b680b66085b2656583b07386538053))).map Grid.toRows)
private def box30328_17_gram74_run64 : Option (Grid 12) := box30328_17_gram74_run64Rows.map Grid.ofRows
private theorem box30328_17_gram74_run64_eq : (box30328_17_gram74_run32.bind (run row30328Orientation.signs 9 0x852082b680b66085b2656583b07386538053)) = box30328_17_gram74_run64 := by decide +kernel

private theorem box30328_17_gram74_run : box30328_17_gram73_left.bind (run row30328Orientation.signs 73 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150) = box30328_17_gram74_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150 box30328_17_gram74_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310 box30328_17_gram74_run32_eq (box30328_17_gram74_run64_eq))

def box30328_17_gram74 : Tree 12 := .close 73 0x852082b680b66085b2656583b0738653805363726072b35265325320321063b853b772b5b3a531a5a3726372a1328650b2505320321053b731b772b571a5b07380536572a372a1726072b3a0712031205310b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150
private theorem box30328_17_gram74_checked : box30328_17_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram74_run (by decide +kernel)

private def box30328_17_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram73_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052a051b3a03270b250b21072b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a071203120b210b0522150))).map Grid.toRows)
private def box30328_17_gram75_run0 : Option (Grid 12) := box30328_17_gram75_run0Rows.map Grid.ofRows
private theorem box30328_17_gram75_run0_eq : (box30328_17_gram73_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052a051b3a03270b250b21072b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a071203120b210b0522150)) = box30328_17_gram75_run0 := by decide +kernel

private def box30328_17_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram75_run0.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052))).map Grid.toRows)
private def box30328_17_gram75_run32 : Option (Grid 12) := box30328_17_gram75_run32Rows.map Grid.ofRows
private theorem box30328_17_gram75_run32_eq : (box30328_17_gram75_run0.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052)) = box30328_17_gram75_run32 := by decide +kernel

private def box30328_17_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram75_run32.bind (run row30328Orientation.signs 11 0x7632321063b88653637265b0865031505320321063b8))).map Grid.toRows)
private def box30328_17_gram75_run64 : Option (Grid 12) := box30328_17_gram75_run64Rows.map Grid.ofRows
private theorem box30328_17_gram75_run64_eq : (box30328_17_gram75_run32.bind (run row30328Orientation.signs 11 0x7632321063b88653637265b0865031505320321063b8)) = box30328_17_gram75_run64 := by decide +kernel

private theorem box30328_17_gram75_run : box30328_17_gram73_right.bind (run row30328Orientation.signs 75 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052a051b3a03270b250b21072b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a071203120b210b0522150) = box30328_17_gram75_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052a051b3a03270b250b21072b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a071203120b210b0522150 box30328_17_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052 box30328_17_gram75_run32_eq (box30328_17_gram75_run64_eq))

def box30328_17_gram75 : Tree 12 := .close 75 0x7632321063b88653637265b0865031505320321063b853b731a5b0738053a3726072a132b3a086505320321053b731b772b571a5a372a172a0726072a051b3a0b210321031b772b571a5b0736572a372a172a072b052a051b3a03270b250b21072b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a071203120b210b0522150
private theorem box30328_17_gram75_checked : box30328_17_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram75_run (by decide +kernel)

def box30328_17_gram73 : Tree 12 := .split 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (103422215487222) box30328_17_gram74 box30328_17_gram75
private theorem box30328_17_gram73_checked : box30328_17_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram73_run box30328_17_gram73_left_eq box30328_17_gram73_right_eq box30328_17_gram74_checked box30328_17_gram75_checked

def box30328_17_gram71 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram72 box30328_17_gram73
private theorem box30328_17_gram71_checked : box30328_17_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram71_run box30328_17_gram71_left_eq box30328_17_gram71_right_eq box30328_17_gram72_checked box30328_17_gram73_checked

private def box30328_17_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_17_gram76_run0 : Option (Grid 12) := box30328_17_gram76_run0Rows.map Grid.ofRows
private theorem box30328_17_gram76_run0_eq : (box30328_17_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_17_gram76_run0 := by decide +kernel

private theorem box30328_17_gram76_run : box30328_17_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_17_gram76_run0 :=
  box30328_17_gram76_run0_eq

def box30328_17_gram76 : Tree 12 := .close 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_17_gram76_checked : box30328_17_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram76_run (by decide +kernel)

def box30328_17_gram70 : Tree 12 := .split 2 0x31202150 0 7 (137985745758451) box30328_17_gram71 box30328_17_gram76
private theorem box30328_17_gram70_checked : box30328_17_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram70_run box30328_17_gram70_left_eq box30328_17_gram70_right_eq box30328_17_gram71_checked box30328_17_gram76_checked

def box30328_17_gram60 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (91901038730146) box30328_17_gram61 box30328_17_gram70
theorem box30328_17_gram60_checked : box30328_17_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram60_run box30328_17_gram60_left_eq box30328_17_gram60_right_eq box30328_17_gram61_checked box30328_17_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
