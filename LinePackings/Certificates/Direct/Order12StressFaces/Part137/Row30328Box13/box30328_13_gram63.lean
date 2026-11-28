module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_13_gram63_run : box30328_13_gram55_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram55_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram55_right

private def box30328_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram55_right 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram63_left : Option (Grid 12) := box30328_13_gram63_leftRows.map Grid.ofRows
private theorem box30328_13_gram63_left_eq : splitChild? row30328Orientation.signs box30328_13_gram55_right 0 0 5 7 (-162498837854569) false = box30328_13_gram63_left := by decide +kernel

private def box30328_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram55_right 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram63_right : Option (Grid 12) := box30328_13_gram63_rightRows.map Grid.ofRows
private theorem box30328_13_gram63_right_eq : splitChild? row30328Orientation.signs box30328_13_gram55_right 0 0 5 7 (-162498837854569) true = box30328_13_gram63_right := by decide +kernel

private def box30328_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram63_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_13_gram64_run0 : Option (Grid 12) := box30328_13_gram64_run0Rows.map Grid.ofRows
private theorem box30328_13_gram64_run0_eq : (box30328_13_gram63_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_13_gram64_run0 := by decide +kernel

private theorem box30328_13_gram64_run : box30328_13_gram63_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_13_gram64_run0 :=
  box30328_13_gram64_run0_eq

private def box30328_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram64_run0 0 0 0 5 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram64_left : Option (Grid 12) := box30328_13_gram64_leftRows.map Grid.ofRows
private theorem box30328_13_gram64_left_eq : splitChild? row30328Orientation.signs box30328_13_gram64_run0 0 0 0 5 (90268420643304) false = box30328_13_gram64_left := by decide +kernel

private def box30328_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram64_run0 0 0 0 5 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram64_right : Option (Grid 12) := box30328_13_gram64_rightRows.map Grid.ofRows
private theorem box30328_13_gram64_right_eq : splitChild? row30328Orientation.signs box30328_13_gram64_run0 0 0 0 5 (90268420643304) true = box30328_13_gram64_right := by decide +kernel

private def box30328_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram64_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_13_gram65_run0 : Option (Grid 12) := box30328_13_gram65_run0Rows.map Grid.ofRows
private theorem box30328_13_gram65_run0_eq : (box30328_13_gram64_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_13_gram65_run0 := by decide +kernel

private theorem box30328_13_gram65_run : box30328_13_gram64_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_13_gram65_run0 :=
  box30328_13_gram65_run0_eq

private def box30328_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram65_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram65_left : Option (Grid 12) := box30328_13_gram65_leftRows.map Grid.ofRows
private theorem box30328_13_gram65_left_eq : splitChild? row30328Orientation.signs box30328_13_gram65_run0 0 0 0 7 (136710626180799) false = box30328_13_gram65_left := by decide +kernel

private def box30328_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram65_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram65_right : Option (Grid 12) := box30328_13_gram65_rightRows.map Grid.ofRows
private theorem box30328_13_gram65_right_eq : splitChild? row30328Orientation.signs box30328_13_gram65_run0 0 0 0 7 (136710626180799) true = box30328_13_gram65_right := by decide +kernel

private theorem box30328_13_gram66_run : box30328_13_gram65_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram65_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram65_left

private def box30328_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram65_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram66_left : Option (Grid 12) := box30328_13_gram66_leftRows.map Grid.ofRows
private theorem box30328_13_gram66_left_eq : splitChild? row30328Orientation.signs box30328_13_gram65_left 0 0 5 7 (-184436386170806) false = box30328_13_gram66_left := by decide +kernel

private def box30328_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram65_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram66_right : Option (Grid 12) := box30328_13_gram66_rightRows.map Grid.ofRows
private theorem box30328_13_gram66_right_eq : splitChild? row30328Orientation.signs box30328_13_gram65_left 0 0 5 7 (-184436386170806) true = box30328_13_gram66_right := by decide +kernel

private def box30328_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram66_left.bind (run row30328Orientation.signs 32 0x87638653637287628732763282305320321063b882b672b531a586538053a372637265b0a1b05320b210321063b853b731b771a5b073b3a08650a1203120b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram67_run0 : Option (Grid 12) := box30328_13_gram67_run0Rows.map Grid.ofRows
private theorem box30328_13_gram67_run0_eq : (box30328_13_gram66_left.bind (run row30328Orientation.signs 32 0x87638653637287628732763282305320321063b882b672b531a586538053a372637265b0a1b05320b210321063b853b731b771a5b073b3a08650a1203120b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_13_gram67_run0 := by decide +kernel

private def box30328_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram67_run0.bind (run row30328Orientation.signs 11 0x87638653637287628732763282305320321063b882b6))).map Grid.toRows)
private def box30328_13_gram67_run32 : Option (Grid 12) := box30328_13_gram67_run32Rows.map Grid.ofRows
private theorem box30328_13_gram67_run32_eq : (box30328_13_gram67_run0.bind (run row30328Orientation.signs 11 0x87638653637287628732763282305320321063b882b6)) = box30328_13_gram67_run32 := by decide +kernel

private theorem box30328_13_gram67_run : box30328_13_gram66_left.bind (run row30328Orientation.signs 43 0x87638653637287628732763282305320321063b882b672b531a586538053a372637265b0a1b05320b210321063b853b731b771a5b073b3a08650a1203120b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_13_gram67_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x87638653637287628732763282305320321063b882b672b531a586538053a372637265b0a1b05320b210321063b853b731b771a5b073b3a08650a1203120b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_13_gram67_run0_eq (box30328_13_gram67_run32_eq)

def box30328_13_gram67 : Tree 12 := .close 43 0x87638653637287628732763282305320321063b882b672b531a586538053a372637265b0a1b05320b210321063b853b731b771a5b073b3a08650a1203120b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_13_gram67_checked : box30328_13_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram67_run (by decide +kernel)

private def box30328_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram66_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram68_run0 : Option (Grid 12) := box30328_13_gram68_run0Rows.map Grid.ofRows
private theorem box30328_13_gram68_run0_eq : (box30328_13_gram66_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_13_gram68_run0 := by decide +kernel

private theorem box30328_13_gram68_run : box30328_13_gram66_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_13_gram68_run0 :=
  box30328_13_gram68_run0_eq

private def box30328_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram68_run0 0 0 0 5 (78657869258930) false).map Grid.toRows)
private def box30328_13_gram68_left : Option (Grid 12) := box30328_13_gram68_leftRows.map Grid.ofRows
private theorem box30328_13_gram68_left_eq : splitChild? row30328Orientation.signs box30328_13_gram68_run0 0 0 0 5 (78657869258930) false = box30328_13_gram68_left := by decide +kernel

private def box30328_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram68_run0 0 0 0 5 (78657869258930) true).map Grid.toRows)
private def box30328_13_gram68_right : Option (Grid 12) := box30328_13_gram68_rightRows.map Grid.ofRows
private theorem box30328_13_gram68_right_eq : splitChild? row30328Orientation.signs box30328_13_gram68_run0 0 0 0 5 (78657869258930) true = box30328_13_gram68_right := by decide +kernel

private def box30328_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram68_left.bind (run row30328Orientation.signs 28 0x315053203120321053b731b7b3a5a3723250532053b772b5b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_13_gram69_run0 : Option (Grid 12) := box30328_13_gram69_run0Rows.map Grid.ofRows
private theorem box30328_13_gram69_run0_eq : (box30328_13_gram68_left.bind (run row30328Orientation.signs 28 0x315053203120321053b731b7b3a5a3723250532053b772b5b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150)) = box30328_13_gram69_run0 := by decide +kernel

private theorem box30328_13_gram69_run : box30328_13_gram68_left.bind (run row30328Orientation.signs 28 0x315053203120321053b731b7b3a5a3723250532053b772b5b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150) = box30328_13_gram69_run0 :=
  box30328_13_gram69_run0_eq

def box30328_13_gram69 : Tree 12 := .close 28 0x315053203120321053b731b7b3a5a3723250532053b772b5b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150
private theorem box30328_13_gram69_checked : box30328_13_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram69_run (by decide +kernel)

private def box30328_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram68_right.bind (run row30328Orientation.signs 32 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b210321053b731b772b5b07380536572a372b052b3a03250532071203120b21053b772b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b052a0512150))).map Grid.toRows)
private def box30328_13_gram70_run0 : Option (Grid 12) := box30328_13_gram70_run0Rows.map Grid.ofRows
private theorem box30328_13_gram70_run0_eq : (box30328_13_gram68_right.bind (run row30328Orientation.signs 32 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b210321053b731b772b5b07380536572a372b052b3a03250532071203120b21053b772b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b052a0512150)) = box30328_13_gram70_run0 := by decide +kernel

private def box30328_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram70_run0.bind (run row30328Orientation.signs 32 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b2103210))).map Grid.toRows)
private def box30328_13_gram70_run32 : Option (Grid 12) := box30328_13_gram70_run32Rows.map Grid.ofRows
private theorem box30328_13_gram70_run32_eq : (box30328_13_gram70_run0.bind (run row30328Orientation.signs 32 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b2103210)) = box30328_13_gram70_run32 := by decide +kernel

private def box30328_13_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram70_run32.bind (run row30328Orientation.signs 3 0x508660b56583))).map Grid.toRows)
private def box30328_13_gram70_run64 : Option (Grid 12) := box30328_13_gram70_run64Rows.map Grid.ofRows
private theorem box30328_13_gram70_run64_eq : (box30328_13_gram70_run32.bind (run row30328Orientation.signs 3 0x508660b56583)) = box30328_13_gram70_run64 := by decide +kernel

private theorem box30328_13_gram70_run : box30328_13_gram68_right.bind (run row30328Orientation.signs 67 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b210321053b731b772b5b07380536572a372b052b3a03250532071203120b21053b772b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b052a0512150) = box30328_13_gram70_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b210321053b731b772b5b07380536572a372b052b3a03250532071203120b21053b772b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b052a0512150 box30328_13_gram70_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b2103210 box30328_13_gram70_run32_eq (box30328_13_gram70_run64_eq))

def box30328_13_gram70 : Tree 12 := .close 67 0x508660b56583b07386538053705363726072b352503165b03250315053203120321063b853b731b772b5b3a571a5b073a3726072a132b3a08650b250325053203120b210321053b731b772b5b07380536572a372b052b3a03250532071203120b21053b772b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b052a0512150
private theorem box30328_13_gram70_checked : box30328_13_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram70_run (by decide +kernel)

def box30328_13_gram68 : Tree 12 := .split 17 0xb073b3a0b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 0 5 (78657869258930) box30328_13_gram69 box30328_13_gram70
private theorem box30328_13_gram68_checked : box30328_13_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram68_run box30328_13_gram68_left_eq box30328_13_gram68_right_eq box30328_13_gram69_checked box30328_13_gram70_checked

def box30328_13_gram66 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram67 box30328_13_gram68
private theorem box30328_13_gram66_checked : box30328_13_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram66_run box30328_13_gram66_left_eq box30328_13_gram66_right_eq box30328_13_gram67_checked box30328_13_gram68_checked

private def box30328_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram65_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372a0726072b0525320b21063b853b7b073b052b3a072a032708650b210b0736572a372a072b052b3a072a0b2a7b073a0738073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_13_gram71_run0 : Option (Grid 12) := box30328_13_gram71_run0Rows.map Grid.ofRows
private theorem box30328_13_gram71_run0_eq : (box30328_13_gram65_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372a0726072b0525320b21063b853b7b073b052b3a072a032708650b210b0736572a372a072b052b3a072a0b2a7b073a0738073b3a2a3726372a072607232707230)) = box30328_13_gram71_run0 := by decide +kernel

private def box30328_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram71_run0.bind (run row30328Orientation.signs 32 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372))).map Grid.toRows)
private def box30328_13_gram71_run32 : Option (Grid 12) := box30328_13_gram71_run32Rows.map Grid.ofRows
private theorem box30328_13_gram71_run32_eq : (box30328_13_gram71_run0.bind (run row30328Orientation.signs 32 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372)) = box30328_13_gram71_run32 := by decide +kernel

private def box30328_13_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram71_run32.bind (run row30328Orientation.signs 2 0x53203210))).map Grid.toRows)
private def box30328_13_gram71_run64 : Option (Grid 12) := box30328_13_gram71_run64Rows.map Grid.ofRows
private theorem box30328_13_gram71_run64_eq : (box30328_13_gram71_run32.bind (run row30328Orientation.signs 2 0x53203210)) = box30328_13_gram71_run64 := by decide +kernel

private theorem box30328_13_gram71_run : box30328_13_gram65_right.bind (run row30328Orientation.signs 66 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372a0726072b0525320b21063b853b7b073b052b3a072a032708650b210b0736572a372a072b052b3a072a0b2a7b073a0738073b3a2a3726372a072607232707230) = box30328_13_gram71_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372a0726072b0525320b21063b853b7b073b052b3a072a032708650b210b0736572a372a072b052b3a072a0b2a7b073a0738073b3a2a3726372a072607232707230 box30328_13_gram71_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372 box30328_13_gram71_run32_eq (box30328_13_gram71_run64_eq))

def box30328_13_gram71 : Tree 12 := .close 66 0x5320321053b731b7327672b571a57163637275626152a13265b0b3a032a0b25071203120b21063b8b073a372a0726072b052b3a0327086506520b21072b560738053a372a0726072b0525320b21063b853b7b073b052b3a072a032708650b210b0736572a372a072b052b3a072a0b2a7b073a0738073b3a2a3726372a072607232707230
private theorem box30328_13_gram71_checked : box30328_13_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram71_run (by decide +kernel)

def box30328_13_gram65 : Tree 12 := .split 2 0xb0522150 0 7 (136710626180799) box30328_13_gram66 box30328_13_gram71
private theorem box30328_13_gram65_checked : box30328_13_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram65_run box30328_13_gram65_left_eq box30328_13_gram65_right_eq box30328_13_gram66_checked box30328_13_gram71_checked

private def box30328_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram64_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_13_gram72_run0 : Option (Grid 12) := box30328_13_gram72_run0Rows.map Grid.ofRows
private theorem box30328_13_gram72_run0_eq : (box30328_13_gram64_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_13_gram72_run0 := by decide +kernel

private theorem box30328_13_gram72_run : box30328_13_gram64_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_13_gram72_run0 :=
  box30328_13_gram72_run0_eq

private def box30328_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram72_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram72_left : Option (Grid 12) := box30328_13_gram72_leftRows.map Grid.ofRows
private theorem box30328_13_gram72_left_eq : splitChild? row30328Orientation.signs box30328_13_gram72_run0 0 0 0 7 (136710626180799) false = box30328_13_gram72_left := by decide +kernel

private def box30328_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram72_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram72_right : Option (Grid 12) := box30328_13_gram72_rightRows.map Grid.ofRows
private theorem box30328_13_gram72_right_eq : splitChild? row30328Orientation.signs box30328_13_gram72_run0 0 0 0 7 (136710626180799) true = box30328_13_gram72_right := by decide +kernel

private def box30328_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram72_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_13_gram73_run0 : Option (Grid 12) := box30328_13_gram73_run0Rows.map Grid.ofRows
private theorem box30328_13_gram73_run0_eq : (box30328_13_gram72_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_13_gram73_run0 := by decide +kernel

private theorem box30328_13_gram73_run : box30328_13_gram72_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_13_gram73_run0 :=
  box30328_13_gram73_run0_eq

private def box30328_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram73_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram73_left : Option (Grid 12) := box30328_13_gram73_leftRows.map Grid.ofRows
private theorem box30328_13_gram73_left_eq : splitChild? row30328Orientation.signs box30328_13_gram73_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram73_left := by decide +kernel

private def box30328_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram73_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram73_right : Option (Grid 12) := box30328_13_gram73_rightRows.map Grid.ofRows
private theorem box30328_13_gram73_right_eq : splitChild? row30328Orientation.signs box30328_13_gram73_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram73_right := by decide +kernel

private def box30328_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram73_left.bind (run row30328Orientation.signs 32 0x63203276607372636372321063b831a58653a372637265b05320321072b531a5a3726072a1b05320b210321063b853b731b772b571a5b073b052b3a08650b210b073b3a26572a372a0726072b052a0513270a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_13_gram74_run0 : Option (Grid 12) := box30328_13_gram74_run0Rows.map Grid.ofRows
private theorem box30328_13_gram74_run0_eq : (box30328_13_gram73_left.bind (run row30328Orientation.signs 32 0x63203276607372636372321063b831a58653a372637265b05320321072b531a5a3726072a1b05320b210321063b853b731b772b571a5b073b052b3a08650b210b073b3a26572a372a0726072b052a0513270a1b5b2a572a5ba75)) = box30328_13_gram74_run0 := by decide +kernel

private def box30328_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram74_run0.bind (run row30328Orientation.signs 13 0x63203276607372636372321063b831a58653a372637265b05320))).map Grid.toRows)
private def box30328_13_gram74_run32 : Option (Grid 12) := box30328_13_gram74_run32Rows.map Grid.ofRows
private theorem box30328_13_gram74_run32_eq : (box30328_13_gram74_run0.bind (run row30328Orientation.signs 13 0x63203276607372636372321063b831a58653a372637265b05320)) = box30328_13_gram74_run32 := by decide +kernel

private theorem box30328_13_gram74_run : box30328_13_gram73_left.bind (run row30328Orientation.signs 45 0x63203276607372636372321063b831a58653a372637265b05320321072b531a5a3726072a1b05320b210321063b853b731b772b571a5b073b052b3a08650b210b073b3a26572a372a0726072b052a0513270a1b5b2a572a5ba75) = box30328_13_gram74_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x63203276607372636372321063b831a58653a372637265b05320321072b531a5a3726072a1b05320b210321063b853b731b772b571a5b073b052b3a08650b210b073b3a26572a372a0726072b052a0513270a1b5b2a572a5ba75 box30328_13_gram74_run0_eq (box30328_13_gram74_run32_eq)

def box30328_13_gram74 : Tree 12 := .close 45 0x63203276607372636372321063b831a58653a372637265b05320321072b531a5a3726072a1b05320b210321063b853b731b772b571a5b073b052b3a08650b210b073b3a26572a372a0726072b052a0513270a1b5b2a572a5ba75
private theorem box30328_13_gram74_checked : box30328_13_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram74_run (by decide +kernel)

private def box30328_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram73_right.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram75_run0 : Option (Grid 12) := box30328_13_gram75_run0Rows.map Grid.ofRows
private theorem box30328_13_gram75_run0_eq : (box30328_13_gram73_right.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_13_gram75_run0 := by decide +kernel

private def box30328_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram75_run0.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b210))).map Grid.toRows)
private def box30328_13_gram75_run32 : Option (Grid 12) := box30328_13_gram75_run32Rows.map Grid.ofRows
private theorem box30328_13_gram75_run32_eq : (box30328_13_gram75_run0.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b210)) = box30328_13_gram75_run32 := by decide +kernel

private def box30328_13_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram75_run32.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073))).map Grid.toRows)
private def box30328_13_gram75_run64 : Option (Grid 12) := box30328_13_gram75_run64Rows.map Grid.ofRows
private theorem box30328_13_gram75_run64_eq : (box30328_13_gram75_run32.bind (run row30328Orientation.signs 32 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073)) = box30328_13_gram75_run64 := by decide +kernel

private def box30328_13_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram75_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_13_gram75_run96 : Option (Grid 12) := box30328_13_gram75_run96Rows.map Grid.ofRows
private theorem box30328_13_gram75_run96_eq : (box30328_13_gram75_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_13_gram75_run96 := by decide +kernel

private theorem box30328_13_gram75_run : box30328_13_gram73_right.bind (run row30328Orientation.signs 97 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_13_gram75_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_13_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b210 box30328_13_gram75_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073 box30328_13_gram75_run64_eq (box30328_13_gram75_run96_eq)))

private def box30328_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram75_run96 0 0 0 5 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram75_left : Option (Grid 12) := box30328_13_gram75_leftRows.map Grid.ofRows
private theorem box30328_13_gram75_left_eq : splitChild? row30328Orientation.signs box30328_13_gram75_run96 0 0 0 5 (101878972027678) false = box30328_13_gram75_left := by decide +kernel

private def box30328_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram75_run96 0 0 0 5 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram75_right : Option (Grid 12) := box30328_13_gram75_rightRows.map Grid.ofRows
private theorem box30328_13_gram75_right_eq : splitChild? row30328Orientation.signs box30328_13_gram75_run96 0 0 0 5 (101878972027678) true = box30328_13_gram75_right := by decide +kernel

private def box30328_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram75_left.bind (run row30328Orientation.signs 15 0x728676b572b5b2656583875386538253637287326532b250825053203210))).map Grid.toRows)
private def box30328_13_gram76_run0 : Option (Grid 12) := box30328_13_gram76_run0Rows.map Grid.ofRows
private theorem box30328_13_gram76_run0_eq : (box30328_13_gram75_left.bind (run row30328Orientation.signs 15 0x728676b572b5b2656583875386538253637287326532b250825053203210)) = box30328_13_gram76_run0 := by decide +kernel

private theorem box30328_13_gram76_run : box30328_13_gram75_left.bind (run row30328Orientation.signs 15 0x728676b572b5b2656583875386538253637287326532b250825053203210) = box30328_13_gram76_run0 :=
  box30328_13_gram76_run0_eq

def box30328_13_gram76 : Tree 12 := .close 15 0x728676b572b5b2656583875386538253637287326532b250825053203210
private theorem box30328_13_gram76_checked : box30328_13_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram76_run (by decide +kernel)

private def box30328_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram75_right.bind (run row30328Orientation.signs 15 0x3210327676b572b56385b265658372638653637265323150215053203210))).map Grid.toRows)
private def box30328_13_gram77_run0 : Option (Grid 12) := box30328_13_gram77_run0Rows.map Grid.ofRows
private theorem box30328_13_gram77_run0_eq : (box30328_13_gram75_right.bind (run row30328Orientation.signs 15 0x3210327676b572b56385b265658372638653637265323150215053203210)) = box30328_13_gram77_run0 := by decide +kernel

private theorem box30328_13_gram77_run : box30328_13_gram75_right.bind (run row30328Orientation.signs 15 0x3210327676b572b56385b265658372638653637265323150215053203210) = box30328_13_gram77_run0 :=
  box30328_13_gram77_run0_eq

def box30328_13_gram77 : Tree 12 := .close 15 0x3210327676b572b56385b265658372638653637265323150215053203210
private theorem box30328_13_gram77_checked : box30328_13_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram77_run (by decide +kernel)

def box30328_13_gram75 : Tree 12 := .split 97 0x63b853b782b672b531a5a3726372a1b0b3a0865082305320b210321053b772b531a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 0 5 (101878972027678) box30328_13_gram76 box30328_13_gram77
private theorem box30328_13_gram75_checked : box30328_13_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram75_run box30328_13_gram75_left_eq box30328_13_gram75_right_eq box30328_13_gram76_checked box30328_13_gram77_checked

def box30328_13_gram73 : Tree 12 := .split 1 0x7120 5 7 (-184436386170806) box30328_13_gram74 box30328_13_gram75
private theorem box30328_13_gram73_checked : box30328_13_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram73_run box30328_13_gram73_left_eq box30328_13_gram73_right_eq box30328_13_gram74_checked box30328_13_gram75_checked

private def box30328_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram72_right.bind (run row30328Orientation.signs 32 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b0526052b3a08650b21063b880b6b073a372a072b052b3a072a08650b210b0736572a372a072b0526052b3a072a0b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_13_gram78_run0 : Option (Grid 12) := box30328_13_gram78_run0Rows.map Grid.ofRows
private theorem box30328_13_gram78_run0_eq : (box30328_13_gram72_right.bind (run row30328Orientation.signs 32 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b0526052b3a08650b21063b880b6b073a372a072b052b3a072a08650b210b0736572a372a072b0526052b3a072a0b2a7b0a5a07380736572a3726372a07232707230)) = box30328_13_gram78_run0 := by decide +kernel

private def box30328_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram78_run0.bind (run row30328Orientation.signs 25 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b052))).map Grid.toRows)
private def box30328_13_gram78_run32 : Option (Grid 12) := box30328_13_gram78_run32Rows.map Grid.ofRows
private theorem box30328_13_gram78_run32_eq : (box30328_13_gram78_run0.bind (run row30328Orientation.signs 25 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b052)) = box30328_13_gram78_run32 := by decide +kernel

private theorem box30328_13_gram78_run : box30328_13_gram72_right.bind (run row30328Orientation.signs 57 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b0526052b3a08650b21063b880b6b073a372a072b052b3a072a08650b210b0736572a372a072b0526052b3a072a0b2a7b0a5a07380736572a3726372a07232707230) = box30328_13_gram78_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b0526052b3a08650b21063b880b6b073a372a072b052b3a072a08650b210b0736572a372a072b0526052b3a072a0b2a7b0a5a07380736572a3726372a07232707230 box30328_13_gram78_run0_eq (box30328_13_gram78_run32_eq)

def box30328_13_gram78 : Tree 12 := .close 57 0x852080b682768765b0738073607386727562b05287b0b3a0726082508730823076206520b21063b882b680b6b0736073b0526052b3a08650b21063b880b6b073a372a072b052b3a072a08650b210b0736572a372a072b0526052b3a072a0b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_13_gram78_checked : box30328_13_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram78_run (by decide +kernel)

def box30328_13_gram72 : Tree 12 := .split 3 0x3120b0522150 0 7 (136710626180799) box30328_13_gram73 box30328_13_gram78
private theorem box30328_13_gram72_checked : box30328_13_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram72_run box30328_13_gram72_left_eq box30328_13_gram72_right_eq box30328_13_gram73_checked box30328_13_gram78_checked

def box30328_13_gram64 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (90268420643304) box30328_13_gram65 box30328_13_gram72
private theorem box30328_13_gram64_checked : box30328_13_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram64_run box30328_13_gram64_left_eq box30328_13_gram64_right_eq box30328_13_gram65_checked box30328_13_gram72_checked

private def box30328_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram63_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_13_gram79_run0 : Option (Grid 12) := box30328_13_gram79_run0Rows.map Grid.ofRows
private theorem box30328_13_gram79_run0_eq : (box30328_13_gram63_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_13_gram79_run0 := by decide +kernel

private theorem box30328_13_gram79_run : box30328_13_gram63_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_13_gram79_run0 :=
  box30328_13_gram79_run0_eq

private def box30328_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram79_run0 0 0 0 5 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram79_left : Option (Grid 12) := box30328_13_gram79_leftRows.map Grid.ofRows
private theorem box30328_13_gram79_left_eq : splitChild? row30328Orientation.signs box30328_13_gram79_run0 0 0 0 5 (90268420643304) false = box30328_13_gram79_left := by decide +kernel

private def box30328_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram79_run0 0 0 0 5 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram79_right : Option (Grid 12) := box30328_13_gram79_rightRows.map Grid.ofRows
private theorem box30328_13_gram79_right_eq : splitChild? row30328Orientation.signs box30328_13_gram79_run0 0 0 0 5 (90268420643304) true = box30328_13_gram79_right := by decide +kernel

private def box30328_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram79_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_13_gram80_run0 : Option (Grid 12) := box30328_13_gram80_run0Rows.map Grid.ofRows
private theorem box30328_13_gram80_run0_eq : (box30328_13_gram79_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_13_gram80_run0 := by decide +kernel

private theorem box30328_13_gram80_run : box30328_13_gram79_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_13_gram80_run0 :=
  box30328_13_gram80_run0_eq

private def box30328_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram80_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram80_left : Option (Grid 12) := box30328_13_gram80_leftRows.map Grid.ofRows
private theorem box30328_13_gram80_left_eq : splitChild? row30328Orientation.signs box30328_13_gram80_run0 0 0 0 7 (136710626180799) false = box30328_13_gram80_left := by decide +kernel

private def box30328_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram80_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram80_right : Option (Grid 12) := box30328_13_gram80_rightRows.map Grid.ofRows
private theorem box30328_13_gram80_right_eq : splitChild? row30328Orientation.signs box30328_13_gram80_run0 0 0 0 7 (136710626180799) true = box30328_13_gram80_right := by decide +kernel

private def box30328_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram80_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a03270a07272a07120a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_13_gram81_run0 : Option (Grid 12) := box30328_13_gram81_run0Rows.map Grid.ofRows
private theorem box30328_13_gram81_run0_eq : (box30328_13_gram80_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a03270a07272a07120a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_13_gram81_run0 := by decide +kernel

private theorem box30328_13_gram81_run : box30328_13_gram80_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a03270a07272a07120a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_13_gram81_run0 :=
  box30328_13_gram81_run0_eq

private def box30328_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram81_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram81_left : Option (Grid 12) := box30328_13_gram81_leftRows.map Grid.ofRows
private theorem box30328_13_gram81_left_eq : splitChild? row30328Orientation.signs box30328_13_gram81_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram81_left := by decide +kernel

private def box30328_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram81_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram81_right : Option (Grid 12) := box30328_13_gram81_rightRows.map Grid.ofRows
private theorem box30328_13_gram81_right_eq : splitChild? row30328Orientation.signs box30328_13_gram81_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram81_right := by decide +kernel

private def box30328_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram81_left.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a5a175a372327071203120721053b7b3a571a5a37272a05320a1b771a5ba75a0723270))).map Grid.toRows)
private def box30328_13_gram82_run0 : Option (Grid 12) := box30328_13_gram82_run0Rows.map Grid.ofRows
private theorem box30328_13_gram82_run0_eq : (box30328_13_gram81_left.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a5a175a372327071203120721053b7b3a571a5a37272a05320a1b771a5ba75a0723270)) = box30328_13_gram82_run0 := by decide +kernel

private theorem box30328_13_gram82_run : box30328_13_gram81_left.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a5a175a372327071203120721053b7b3a571a5a37272a05320a1b771a5ba75a0723270) = box30328_13_gram82_run0 :=
  box30328_13_gram82_run0_eq

def box30328_13_gram82 : Tree 12 := .close 23 0x5320321053b731b7b3a5b1a5a175a372327071203120721053b7b3a571a5a37272a05320a1b771a5ba75a0723270
private theorem box30328_13_gram82_checked : box30328_13_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram82_run (by decide +kernel)

private def box30328_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram81_right.bind (run row30328Orientation.signs 3 0x705353705320))).map Grid.toRows)
private def box30328_13_gram83_run0 : Option (Grid 12) := box30328_13_gram83_run0Rows.map Grid.ofRows
private theorem box30328_13_gram83_run0_eq : (box30328_13_gram81_right.bind (run row30328Orientation.signs 3 0x705353705320)) = box30328_13_gram83_run0 := by decide +kernel

private theorem box30328_13_gram83_run : box30328_13_gram81_right.bind (run row30328Orientation.signs 3 0x705353705320) = box30328_13_gram83_run0 :=
  box30328_13_gram83_run0_eq

def box30328_13_gram83 : Tree 12 := .close 3 0x705353705320
private theorem box30328_13_gram83_checked : box30328_13_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram83_run (by decide +kernel)

def box30328_13_gram81 : Tree 12 := .split 19 0xa1b753a771a5a37272a03270a07272a07120a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-140561289538332) box30328_13_gram82 box30328_13_gram83
private theorem box30328_13_gram81_checked : box30328_13_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram81_run box30328_13_gram81_left_eq box30328_13_gram81_right_eq box30328_13_gram82_checked box30328_13_gram83_checked

private def box30328_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram80_right.bind (run row30328Orientation.signs 32 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372a0726072a13272a03270865053207120312053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a073a07272507230))).map Grid.toRows)
private def box30328_13_gram84_run0 : Option (Grid 12) := box30328_13_gram84_run0Rows.map Grid.ofRows
private theorem box30328_13_gram84_run0_eq : (box30328_13_gram80_right.bind (run row30328Orientation.signs 32 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372a0726072a13272a03270865053207120312053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a073a07272507230)) = box30328_13_gram84_run0 := by decide +kernel

private def box30328_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram84_run0.bind (run row30328Orientation.signs 32 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372))).map Grid.toRows)
private def box30328_13_gram84_run32 : Option (Grid 12) := box30328_13_gram84_run32Rows.map Grid.ofRows
private theorem box30328_13_gram84_run32_eq : (box30328_13_gram84_run0.bind (run row30328Orientation.signs 32 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372)) = box30328_13_gram84_run32 := by decide +kernel

private def box30328_13_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram84_run32.bind (run row30328Orientation.signs 7 0x5320321053b73276b3a531a57263))).map Grid.toRows)
private def box30328_13_gram84_run64 : Option (Grid 12) := box30328_13_gram84_run64Rows.map Grid.ofRows
private theorem box30328_13_gram84_run64_eq : (box30328_13_gram84_run32.bind (run row30328Orientation.signs 7 0x5320321053b73276b3a531a57263)) = box30328_13_gram84_run64 := by decide +kernel

private theorem box30328_13_gram84_run : box30328_13_gram80_right.bind (run row30328Orientation.signs 71 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372a0726072a13272a03270865053207120312053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a073a07272507230) = box30328_13_gram84_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372a0726072a13272a03270865053207120312053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a073a07272507230 box30328_13_gram84_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372 box30328_13_gram84_run32_eq (box30328_13_gram84_run64_eq))

def box30328_13_gram84 : Tree 12 := .close 71 0x5320321053b73276b3a531a57263a372a13272607530762053203120321063b853b731b7b3a571a56073a3726372a13272a086503250532071203120321063b853b731b7b3a571a580536572a372a0726072a13272a03270865053207120312053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a073a07272507230
private theorem box30328_13_gram84_checked : box30328_13_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram84_run (by decide +kernel)

def box30328_13_gram80 : Tree 12 := .split 1 0x2150 0 7 (136710626180799) box30328_13_gram81 box30328_13_gram84
private theorem box30328_13_gram80_checked : box30328_13_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram80_run box30328_13_gram80_left_eq box30328_13_gram80_right_eq box30328_13_gram81_checked box30328_13_gram84_checked

private def box30328_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram79_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_13_gram85_run0 : Option (Grid 12) := box30328_13_gram85_run0Rows.map Grid.ofRows
private theorem box30328_13_gram85_run0_eq : (box30328_13_gram79_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_13_gram85_run0 := by decide +kernel

private theorem box30328_13_gram85_run : box30328_13_gram79_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_13_gram85_run0 :=
  box30328_13_gram85_run0_eq

private def box30328_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram85_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram85_left : Option (Grid 12) := box30328_13_gram85_leftRows.map Grid.ofRows
private theorem box30328_13_gram85_left_eq : splitChild? row30328Orientation.signs box30328_13_gram85_run0 0 0 0 7 (136710626180799) false = box30328_13_gram85_left := by decide +kernel

private def box30328_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram85_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram85_right : Option (Grid 12) := box30328_13_gram85_rightRows.map Grid.ofRows
private theorem box30328_13_gram85_right_eq : splitChild? row30328Orientation.signs box30328_13_gram85_run0 0 0 0 7 (136710626180799) true = box30328_13_gram85_right := by decide +kernel

private def box30328_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram85_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0))).map Grid.toRows)
private def box30328_13_gram86_run0 : Option (Grid 12) := box30328_13_gram86_run0Rows.map Grid.ofRows
private theorem box30328_13_gram86_run0_eq : (box30328_13_gram85_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0)) = box30328_13_gram86_run0 := by decide +kernel

private theorem box30328_13_gram86_run : box30328_13_gram85_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0) = box30328_13_gram86_run0 :=
  box30328_13_gram86_run0_eq

private def box30328_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram86_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram86_left : Option (Grid 12) := box30328_13_gram86_leftRows.map Grid.ofRows
private theorem box30328_13_gram86_left_eq : splitChild? row30328Orientation.signs box30328_13_gram86_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram86_left := by decide +kernel

private def box30328_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram86_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram86_right : Option (Grid 12) := box30328_13_gram86_rightRows.map Grid.ofRows
private theorem box30328_13_gram86_right_eq : splitChild? row30328Orientation.signs box30328_13_gram86_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram86_right := by decide +kernel

private def box30328_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram86_left.bind (run row30328Orientation.signs 32 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b0738053a3725320321053b731b7b3a0b073a372b052b3a032a0b210b073a372b3a032a0b073b3a26572a372a07260723270721071a5b052a051a1b7b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram87_run0 : Option (Grid 12) := box30328_13_gram87_run0Rows.map Grid.ofRows
private theorem box30328_13_gram87_run0_eq : (box30328_13_gram86_left.bind (run row30328Orientation.signs 32 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b0738053a3725320321053b731b7b3a0b073a372b052b3a032a0b210b073a372b3a032a0b073b3a26572a372a07260723270721071a5b052a051a1b7b2a571a5ba75)) = box30328_13_gram87_run0 := by decide +kernel

private def box30328_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram87_run0.bind (run row30328Orientation.signs 24 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b073))).map Grid.toRows)
private def box30328_13_gram87_run32 : Option (Grid 12) := box30328_13_gram87_run32Rows.map Grid.ofRows
private theorem box30328_13_gram87_run32_eq : (box30328_13_gram87_run0.bind (run row30328Orientation.signs 24 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b073)) = box30328_13_gram87_run32 := by decide +kernel

private theorem box30328_13_gram87_run : box30328_13_gram86_left.bind (run row30328Orientation.signs 56 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b0738053a3725320321053b731b7b3a0b073a372b052b3a032a0b210b073a372b3a032a0b073b3a26572a372a07260723270721071a5b052a051a1b7b2a571a5ba75) = box30328_13_gram87_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b0738053a3725320321053b731b7b3a0b073a372b052b3a032a0b210b073a372b3a032a0b073b3a26572a372a07260723270721071a5b052a051a1b7b2a571a5ba75 box30328_13_gram87_run0_eq (box30328_13_gram87_run32_eq)

def box30328_13_gram87 : Tree 12 := .close 56 0x875387627632853272a082305320321063b853b782b6b375a253a0538053865031505320b210321053b731b7b3a5b0738053a3725320321053b731b7b3a0b073a372b052b3a032a0b210b073a372b3a032a0b073b3a26572a372a07260723270721071a5b052a051a1b7b2a571a5ba75
private theorem box30328_13_gram87_checked : box30328_13_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram87_run (by decide +kernel)

private def box30328_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram86_right.bind (run row30328Orientation.signs 20 0x75305320321053b731b7b3a52175a37232705320721053a7b1a571a5a3723270a1b7b3a7ba7572a0))).map Grid.toRows)
private def box30328_13_gram88_run0 : Option (Grid 12) := box30328_13_gram88_run0Rows.map Grid.ofRows
private theorem box30328_13_gram88_run0_eq : (box30328_13_gram86_right.bind (run row30328Orientation.signs 20 0x75305320321053b731b7b3a52175a37232705320721053a7b1a571a5a3723270a1b7b3a7ba7572a0)) = box30328_13_gram88_run0 := by decide +kernel

private theorem box30328_13_gram88_run : box30328_13_gram86_right.bind (run row30328Orientation.signs 20 0x75305320321053b731b7b3a52175a37232705320721053a7b1a571a5a3723270a1b7b3a7ba7572a0) = box30328_13_gram88_run0 :=
  box30328_13_gram88_run0_eq

def box30328_13_gram88 : Tree 12 := .close 20 0x75305320321053b731b7b3a52175a37232705320721053a7b1a571a5a3723270a1b7b3a7ba7572a0
private theorem box30328_13_gram88_checked : box30328_13_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram88_run (by decide +kernel)

def box30328_13_gram86 : Tree 12 := .split 13 0xa07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0 5 7 (-140561289538332) box30328_13_gram87 box30328_13_gram88
private theorem box30328_13_gram86_checked : box30328_13_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram86_run box30328_13_gram86_left_eq box30328_13_gram86_right_eq box30328_13_gram87_checked box30328_13_gram88_checked

private def box30328_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram85_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a0727230))).map Grid.toRows)
private def box30328_13_gram89_run0 : Option (Grid 12) := box30328_13_gram89_run0Rows.map Grid.ofRows
private theorem box30328_13_gram89_run0_eq : (box30328_13_gram85_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a0727230)) = box30328_13_gram89_run0 := by decide +kernel

private theorem box30328_13_gram89_run : box30328_13_gram85_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a0727230) = box30328_13_gram89_run0 :=
  box30328_13_gram89_run0_eq

private def box30328_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram89_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram89_left : Option (Grid 12) := box30328_13_gram89_leftRows.map Grid.ofRows
private theorem box30328_13_gram89_left_eq : splitChild? row30328Orientation.signs box30328_13_gram89_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram89_left := by decide +kernel

private def box30328_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram89_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram89_right : Option (Grid 12) := box30328_13_gram89_rightRows.map Grid.ofRows
private theorem box30328_13_gram89_right_eq : splitChild? row30328Orientation.signs box30328_13_gram89_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram89_right := by decide +kernel

private def box30328_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram89_left.bind (run row30328Orientation.signs 24 0x7620607363b8b3a086506520b073607380536572b052637063b853b7b2a7b3a5b2a5ba75a372a072607272a086505320))).map Grid.toRows)
private def box30328_13_gram90_run0 : Option (Grid 12) := box30328_13_gram90_run0Rows.map Grid.ofRows
private theorem box30328_13_gram90_run0_eq : (box30328_13_gram89_left.bind (run row30328Orientation.signs 24 0x7620607363b8b3a086506520b073607380536572b052637063b853b7b2a7b3a5b2a5ba75a372a072607272a086505320)) = box30328_13_gram90_run0 := by decide +kernel

private theorem box30328_13_gram90_run : box30328_13_gram89_left.bind (run row30328Orientation.signs 24 0x7620607363b8b3a086506520b073607380536572b052637063b853b7b2a7b3a5b2a5ba75a372a072607272a086505320) = box30328_13_gram90_run0 :=
  box30328_13_gram90_run0_eq

def box30328_13_gram90 : Tree 12 := .close 24 0x7620607363b8b3a086506520b073607380536572b052637063b853b7b2a7b3a5b2a5ba75a372a072607272a086505320
private theorem box30328_13_gram90_checked : box30328_13_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram90_run (by decide +kernel)

private def box30328_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram89_right.bind (run row30328Orientation.signs 15 0x1053503131505320321053b731b7b3a7b3a571a5ba75a37272a05320a120))).map Grid.toRows)
private def box30328_13_gram91_run0 : Option (Grid 12) := box30328_13_gram91_run0Rows.map Grid.ofRows
private theorem box30328_13_gram91_run0_eq : (box30328_13_gram89_right.bind (run row30328Orientation.signs 15 0x1053503131505320321053b731b7b3a7b3a571a5ba75a37272a05320a120)) = box30328_13_gram91_run0 := by decide +kernel

private theorem box30328_13_gram91_run : box30328_13_gram89_right.bind (run row30328Orientation.signs 15 0x1053503131505320321053b731b7b3a7b3a571a5ba75a37272a05320a120) = box30328_13_gram91_run0 :=
  box30328_13_gram91_run0_eq

def box30328_13_gram91 : Tree 12 := .close 15 0x1053503131505320321053b731b7b3a7b3a571a5ba75a37272a05320a120
private theorem box30328_13_gram91_checked : box30328_13_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram91_run (by decide +kernel)

def box30328_13_gram89 : Tree 12 := .split 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a0727230 5 7 (-140561289538332) box30328_13_gram90 box30328_13_gram91
private theorem box30328_13_gram89_checked : box30328_13_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram89_run box30328_13_gram89_left_eq box30328_13_gram89_right_eq box30328_13_gram90_checked box30328_13_gram91_checked

def box30328_13_gram85 : Tree 12 := .split 2 0x31202150 0 7 (136710626180799) box30328_13_gram86 box30328_13_gram89
private theorem box30328_13_gram85_checked : box30328_13_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram85_run box30328_13_gram85_left_eq box30328_13_gram85_right_eq box30328_13_gram86_checked box30328_13_gram89_checked

def box30328_13_gram79 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (90268420643304) box30328_13_gram80 box30328_13_gram85
private theorem box30328_13_gram79_checked : box30328_13_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram79_run box30328_13_gram79_left_eq box30328_13_gram79_right_eq box30328_13_gram80_checked box30328_13_gram85_checked

def box30328_13_gram63 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram64 box30328_13_gram79
theorem box30328_13_gram63_checked : box30328_13_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram63_run box30328_13_gram63_left_eq box30328_13_gram63_right_eq box30328_13_gram64_checked box30328_13_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
