module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram283_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_11_gram284_run0 : Option (Grid 12) := box30328_11_gram284_run0Rows.map Grid.ofRows
private theorem box30328_11_gram284_run0_eq : (box30328_11_gram283_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_11_gram284_run0 := by decide +kernel

private theorem box30328_11_gram284_run : box30328_11_gram283_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_11_gram284_run0 :=
  box30328_11_gram284_run0_eq

private def box30328_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram284_run0 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram284_left : Option (Grid 12) := box30328_11_gram284_leftRows.map Grid.ofRows
private theorem box30328_11_gram284_left_eq : splitChild? row30328Orientation.signs box30328_11_gram284_run0 0 0 0 5 (136074157382387) false = box30328_11_gram284_left := by decide +kernel

private def box30328_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram284_run0 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram284_right : Option (Grid 12) := box30328_11_gram284_rightRows.map Grid.ofRows
private theorem box30328_11_gram284_right_eq : splitChild? row30328Orientation.signs box30328_11_gram284_run0 0 0 0 5 (136074157382387) true = box30328_11_gram284_right := by decide +kernel

private def box30328_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram284_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_11_gram285_run0 : Option (Grid 12) := box30328_11_gram285_run0Rows.map Grid.ofRows
private theorem box30328_11_gram285_run0_eq : (box30328_11_gram284_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_11_gram285_run0 := by decide +kernel

private theorem box30328_11_gram285_run : box30328_11_gram284_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_11_gram285_run0 :=
  box30328_11_gram285_run0_eq

private def box30328_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram285_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram285_left : Option (Grid 12) := box30328_11_gram285_leftRows.map Grid.ofRows
private theorem box30328_11_gram285_left_eq : splitChild? row30328Orientation.signs box30328_11_gram285_run0 0 0 0 7 (136074157382387) false = box30328_11_gram285_left := by decide +kernel

private def box30328_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram285_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram285_right : Option (Grid 12) := box30328_11_gram285_rightRows.map Grid.ofRows
private theorem box30328_11_gram285_right_eq : splitChild? row30328Orientation.signs box30328_11_gram285_run0 0 0 0 7 (136074157382387) true = box30328_11_gram285_right := by decide +kernel

private theorem box30328_11_gram286_run : box30328_11_gram285_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram285_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram285_left

private def box30328_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram285_left 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram286_left : Option (Grid 12) := box30328_11_gram286_leftRows.map Grid.ofRows
private theorem box30328_11_gram286_left_eq : splitChild? row30328Orientation.signs box30328_11_gram285_left 0 0 5 7 (-183854079001750) false = box30328_11_gram286_left := by decide +kernel

private def box30328_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram285_left 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram286_right : Option (Grid 12) := box30328_11_gram286_rightRows.map Grid.ofRows
private theorem box30328_11_gram286_right_eq : splitChild? row30328Orientation.signs box30328_11_gram285_left 0 0 5 7 (-183854079001750) true = box30328_11_gram286_right := by decide +kernel

private def box30328_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram286_left.bind (run row30328Orientation.signs 32 0x8520821080b682768273b0738073607387637063865387b063708730763063b880b6865365b063b853b7865072b565a2a6b0b3706370b250b073b0526052b3a0b2a0b073b052b3a0b2a5b0a5ba756572a3726372a07232707250))).map Grid.toRows)
private def box30328_11_gram287_run0 : Option (Grid 12) := box30328_11_gram287_run0Rows.map Grid.ofRows
private theorem box30328_11_gram287_run0_eq : (box30328_11_gram286_left.bind (run row30328Orientation.signs 32 0x8520821080b682768273b0738073607387637063865387b063708730763063b880b6865365b063b853b7865072b565a2a6b0b3706370b250b073b0526052b3a0b2a0b073b052b3a0b2a5b0a5ba756572a3726372a07232707250)) = box30328_11_gram287_run0 := by decide +kernel

private def box30328_11_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram287_run0.bind (run row30328Orientation.signs 13 0x8520821080b682768273b0738073607387637063865387b06370))).map Grid.toRows)
private def box30328_11_gram287_run32 : Option (Grid 12) := box30328_11_gram287_run32Rows.map Grid.ofRows
private theorem box30328_11_gram287_run32_eq : (box30328_11_gram287_run0.bind (run row30328Orientation.signs 13 0x8520821080b682768273b0738073607387637063865387b06370)) = box30328_11_gram287_run32 := by decide +kernel

private theorem box30328_11_gram287_run : box30328_11_gram286_left.bind (run row30328Orientation.signs 45 0x8520821080b682768273b0738073607387637063865387b063708730763063b880b6865365b063b853b7865072b565a2a6b0b3706370b250b073b0526052b3a0b2a0b073b052b3a0b2a5b0a5ba756572a3726372a07232707250) = box30328_11_gram287_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8520821080b682768273b0738073607387637063865387b063708730763063b880b6865365b063b853b7865072b565a2a6b0b3706370b250b073b0526052b3a0b2a0b073b052b3a0b2a5b0a5ba756572a3726372a07232707250 box30328_11_gram287_run0_eq (box30328_11_gram287_run32_eq)

def box30328_11_gram287 : Tree 12 := .close 45 0x8520821080b682768273b0738073607387637063865387b063708730763063b880b6865365b063b853b7865072b565a2a6b0b3706370b250b073b0526052b3a0b2a0b073b052b3a0b2a5b0a5ba756572a3726372a07232707250
private theorem box30328_11_gram287_checked : box30328_11_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram286_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram287_run (by decide +kernel)

private def box30328_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram286_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073a0b5b3a2a372b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram288_run0 : Option (Grid 12) := box30328_11_gram288_run0Rows.map Grid.ofRows
private theorem box30328_11_gram288_run0_eq : (box30328_11_gram286_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073a0b5b3a2a372b052327072b5a1b5b2a5ba75)) = box30328_11_gram288_run0 := by decide +kernel

private theorem box30328_11_gram288_run : box30328_11_gram286_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073a0b5b3a2a372b052327072b5a1b5b2a5ba75) = box30328_11_gram288_run0 :=
  box30328_11_gram288_run0_eq

private def box30328_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram288_run0 0 0 0 5 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram288_left : Option (Grid 12) := box30328_11_gram288_leftRows.map Grid.ofRows
private theorem box30328_11_gram288_left_eq : splitChild? row30328Orientation.signs box30328_11_gram288_run0 0 0 0 5 (124419100516100) false = box30328_11_gram288_left := by decide +kernel

private def box30328_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram288_run0 0 0 0 5 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram288_right : Option (Grid 12) := box30328_11_gram288_rightRows.map Grid.ofRows
private theorem box30328_11_gram288_right_eq : splitChild? row30328Orientation.signs box30328_11_gram288_run0 0 0 0 5 (124419100516100) true = box30328_11_gram288_right := by decide +kernel

private def box30328_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram288_left.bind (run row30328Orientation.signs 32 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5a0b571a5b073a372a172b052a051a1b0b3a03270b21072b5a0b571a5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150))).map Grid.toRows)
private def box30328_11_gram289_run0 : Option (Grid 12) := box30328_11_gram289_run0Rows.map Grid.ofRows
private theorem box30328_11_gram289_run0_eq : (box30328_11_gram288_left.bind (run row30328Orientation.signs 32 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5a0b571a5b073a372a172b052a051a1b0b3a03270b21072b5a0b571a5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150)) = box30328_11_gram289_run0 := by decide +kernel

private def box30328_11_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram289_run0.bind (run row30328Orientation.signs 32 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5))).map Grid.toRows)
private def box30328_11_gram289_run32 : Option (Grid 12) := box30328_11_gram289_run32Rows.map Grid.ofRows
private theorem box30328_11_gram289_run32_eq : (box30328_11_gram289_run0.bind (run row30328Orientation.signs 32 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5)) = box30328_11_gram289_run32 := by decide +kernel

private def box30328_11_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram289_run32.bind (run row30328Orientation.signs 16 0xb28682b5b265658386538253637265b086505320321063b872b5805365b26072))).map Grid.toRows)
private def box30328_11_gram289_run64 : Option (Grid 12) := box30328_11_gram289_run64Rows.map Grid.ofRows
private theorem box30328_11_gram289_run64_eq : (box30328_11_gram289_run32.bind (run row30328Orientation.signs 16 0xb28682b5b265658386538253637265b086505320321063b872b5805365b26072)) = box30328_11_gram289_run64 := by decide +kernel

private theorem box30328_11_gram289_run : box30328_11_gram288_left.bind (run row30328Orientation.signs 80 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5a0b571a5b073a372a172b052a051a1b0b3a03270b21072b5a0b571a5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150) = box30328_11_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5a0b571a5b073a372a172b052a051a1b0b3a03270b21072b5a0b571a5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150 box30328_11_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 16 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5 box30328_11_gram289_run32_eq (box30328_11_gram289_run64_eq))

def box30328_11_gram289 : Tree 12 := .close 80 0xb28682b5b265658386538253637265b086505320321063b872b5805365b260728650b25031508230531053b772b531a5b0736572a372a1726072b3a071305310b210321053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b5a0b571a5b073a372a172b052a051a1b0b3a03270b21072b5a0b571a5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150
private theorem box30328_11_gram289_checked : box30328_11_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram289_run (by decide +kernel)

private def box30328_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram288_right.bind (run row30328Orientation.signs 32 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b05272502150))).map Grid.toRows)
private def box30328_11_gram290_run0 : Option (Grid 12) := box30328_11_gram290_run0Rows.map Grid.ofRows
private theorem box30328_11_gram290_run0_eq : (box30328_11_gram288_right.bind (run row30328Orientation.signs 32 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b05272502150)) = box30328_11_gram290_run0 := by decide +kernel

private def box30328_11_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram290_run0.bind (run row30328Orientation.signs 30 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b5))).map Grid.toRows)
private def box30328_11_gram290_run32 : Option (Grid 12) := box30328_11_gram290_run32Rows.map Grid.ofRows
private theorem box30328_11_gram290_run32_eq : (box30328_11_gram290_run0.bind (run row30328Orientation.signs 30 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b5)) = box30328_11_gram290_run32 := by decide +kernel

private theorem box30328_11_gram290_run : box30328_11_gram288_right.bind (run row30328Orientation.signs 62 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b05272502150) = box30328_11_gram290_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b05272502150 box30328_11_gram290_run0_eq (box30328_11_gram290_run32_eq)

def box30328_11_gram290 : Tree 12 := .close 62 0x763063b88653605265b065a063b86583605286506583531063b8a6b086503150807387536372317260525310321072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b05272502150
private theorem box30328_11_gram290_checked : box30328_11_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram290_run (by decide +kernel)

def box30328_11_gram288 : Tree 12 := .split 14 0xb073b3a0b073b3a0b073a0b5b3a2a372b052327072b5a1b5b2a5ba75 0 5 (124419100516100) box30328_11_gram289 box30328_11_gram290
private theorem box30328_11_gram288_checked : box30328_11_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram286_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram288_run box30328_11_gram288_left_eq box30328_11_gram288_right_eq box30328_11_gram289_checked box30328_11_gram290_checked

def box30328_11_gram286 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram287 box30328_11_gram288
private theorem box30328_11_gram286_checked : box30328_11_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram285_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram286_run box30328_11_gram286_left_eq box30328_11_gram286_right_eq box30328_11_gram287_checked box30328_11_gram288_checked

private def box30328_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram285_right.bind (run row30328Orientation.signs 32 0x80b6b073807360737063b05287b0b3a08650b21063b880b6b0736073b05265a0b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_11_gram291_run0 : Option (Grid 12) := box30328_11_gram291_run0Rows.map Grid.ofRows
private theorem box30328_11_gram291_run0_eq : (box30328_11_gram285_right.bind (run row30328Orientation.signs 32 0x80b6b073807360737063b05287b0b3a08650b21063b880b6b0736073b05265a0b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230)) = box30328_11_gram291_run0 := by decide +kernel

private def box30328_11_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram291_run0.bind (run row30328Orientation.signs 9 0x80b6b073807360737063b05287b0b3a08650))).map Grid.toRows)
private def box30328_11_gram291_run32 : Option (Grid 12) := box30328_11_gram291_run32Rows.map Grid.ofRows
private theorem box30328_11_gram291_run32_eq : (box30328_11_gram291_run0.bind (run row30328Orientation.signs 9 0x80b6b073807360737063b05287b0b3a08650)) = box30328_11_gram291_run32 := by decide +kernel

private theorem box30328_11_gram291_run : box30328_11_gram285_right.bind (run row30328Orientation.signs 41 0x80b6b073807360737063b05287b0b3a08650b21063b880b6b0736073b05265a0b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230) = box30328_11_gram291_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x80b6b073807360737063b05287b0b3a08650b21063b880b6b0736073b05265a0b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230 box30328_11_gram291_run0_eq (box30328_11_gram291_run32_eq)

def box30328_11_gram291 : Tree 12 := .close 41 0x80b6b073807360737063b05287b0b3a08650b21063b880b6b0736073b05265a0b3a0b2a0865063b880b6b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_11_gram291_checked : box30328_11_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram285_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram291_run (by decide +kernel)

def box30328_11_gram285 : Tree 12 := .split 2 0xb0522150 0 7 (136074157382387) box30328_11_gram286 box30328_11_gram291
private theorem box30328_11_gram285_checked : box30328_11_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram285_run box30328_11_gram285_left_eq box30328_11_gram285_right_eq box30328_11_gram286_checked box30328_11_gram291_checked

private def box30328_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram284_right.bind (run row30328Orientation.signs 2 0x327072b5))).map Grid.toRows)
private def box30328_11_gram292_run0 : Option (Grid 12) := box30328_11_gram292_run0Rows.map Grid.ofRows
private theorem box30328_11_gram292_run0_eq : (box30328_11_gram284_right.bind (run row30328Orientation.signs 2 0x327072b5)) = box30328_11_gram292_run0 := by decide +kernel

private theorem box30328_11_gram292_run : box30328_11_gram284_right.bind (run row30328Orientation.signs 2 0x327072b5) = box30328_11_gram292_run0 :=
  box30328_11_gram292_run0_eq

private def box30328_11_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram292_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram292_left : Option (Grid 12) := box30328_11_gram292_leftRows.map Grid.ofRows
private theorem box30328_11_gram292_left_eq : splitChild? row30328Orientation.signs box30328_11_gram292_run0 0 0 0 7 (136074157382387) false = box30328_11_gram292_left := by decide +kernel

private def box30328_11_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram292_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram292_right : Option (Grid 12) := box30328_11_gram292_rightRows.map Grid.ofRows
private theorem box30328_11_gram292_right_eq : splitChild? row30328Orientation.signs box30328_11_gram292_run0 0 0 0 7 (136074157382387) true = box30328_11_gram292_right := by decide +kernel

private def box30328_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram292_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_11_gram293_run0 : Option (Grid 12) := box30328_11_gram293_run0Rows.map Grid.ofRows
private theorem box30328_11_gram293_run0_eq : (box30328_11_gram292_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250)) = box30328_11_gram293_run0 := by decide +kernel

private theorem box30328_11_gram293_run : box30328_11_gram292_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250) = box30328_11_gram293_run0 :=
  box30328_11_gram293_run0_eq

private def box30328_11_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram293_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram293_left : Option (Grid 12) := box30328_11_gram293_leftRows.map Grid.ofRows
private theorem box30328_11_gram293_left_eq : splitChild? row30328Orientation.signs box30328_11_gram293_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram293_left := by decide +kernel

private def box30328_11_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram293_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram293_right : Option (Grid 12) := box30328_11_gram293_rightRows.map Grid.ofRows
private theorem box30328_11_gram293_right_eq : splitChild? row30328Orientation.signs box30328_11_gram293_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram293_right := by decide +kernel

private def box30328_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram293_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram294_run0 : Option (Grid 12) := box30328_11_gram294_run0Rows.map Grid.ofRows
private theorem box30328_11_gram294_run0_eq : (box30328_11_gram293_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram294_run0 := by decide +kernel

private theorem box30328_11_gram294_run : box30328_11_gram293_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram294_run0 :=
  box30328_11_gram294_run0_eq

def box30328_11_gram294 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram294_checked : box30328_11_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram293_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram294_run (by decide +kernel)

private def box30328_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram293_right.bind (run row30328Orientation.signs 21 0x53b76052b3a071a5657272b5a372b052a1b0b2a032a0b073b3a0a0b5a372b052b2a032a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram295_run0 : Option (Grid 12) := box30328_11_gram295_run0Rows.map Grid.ofRows
private theorem box30328_11_gram295_run0_eq : (box30328_11_gram293_right.bind (run row30328Orientation.signs 21 0x53b76052b3a071a5657272b5a372b052a1b0b2a032a0b073b3a0a0b5a372b052b2a032a0a0b5b0a5ba75)) = box30328_11_gram295_run0 := by decide +kernel

private theorem box30328_11_gram295_run : box30328_11_gram293_right.bind (run row30328Orientation.signs 21 0x53b76052b3a071a5657272b5a372b052a1b0b2a032a0b073b3a0a0b5a372b052b2a032a0a0b5b0a5ba75) = box30328_11_gram295_run0 :=
  box30328_11_gram295_run0_eq

private def box30328_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram295_run0 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram295_left : Option (Grid 12) := box30328_11_gram295_leftRows.map Grid.ofRows
private theorem box30328_11_gram295_left_eq : splitChild? row30328Orientation.signs box30328_11_gram295_run0 0 0 0 5 (147729214248674) false = box30328_11_gram295_left := by decide +kernel

private def box30328_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram295_run0 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram295_right : Option (Grid 12) := box30328_11_gram295_rightRows.map Grid.ofRows
private theorem box30328_11_gram295_right_eq : splitChild? row30328Orientation.signs box30328_11_gram295_run0 0 0 0 5 (147729214248674) true = box30328_11_gram295_right := by decide +kernel

private def box30328_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram295_left.bind (run row30328Orientation.signs 32 0x763063b88652605265838253531063b882b6317232a0865080738753a372637265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b5a3723172b052a05132a02150))).map Grid.toRows)
private def box30328_11_gram296_run0 : Option (Grid 12) := box30328_11_gram296_run0Rows.map Grid.ofRows
private theorem box30328_11_gram296_run0_eq : (box30328_11_gram295_left.bind (run row30328Orientation.signs 32 0x763063b88652605265838253531063b882b6317232a0865080738753a372637265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b5a3723172b052a05132a02150)) = box30328_11_gram296_run0 := by decide +kernel

private def box30328_11_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram296_run0.bind (run row30328Orientation.signs 5 0x763063b8865260526583))).map Grid.toRows)
private def box30328_11_gram296_run32 : Option (Grid 12) := box30328_11_gram296_run32Rows.map Grid.ofRows
private theorem box30328_11_gram296_run32_eq : (box30328_11_gram296_run0.bind (run row30328Orientation.signs 5 0x763063b8865260526583)) = box30328_11_gram296_run32 := by decide +kernel

private theorem box30328_11_gram296_run : box30328_11_gram295_left.bind (run row30328Orientation.signs 37 0x763063b88652605265838253531063b882b6317232a0865080738753a372637265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b5a3723172b052a05132a02150) = box30328_11_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b88652605265838253531063b882b6317232a0865080738753a372637265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b5a3723172b052a05132a02150 box30328_11_gram296_run0_eq (box30328_11_gram296_run32_eq)

def box30328_11_gram296 : Tree 12 := .close 37 0x763063b88652605265838253531063b882b6317232a0865080738753a372637265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b5a3723172b052a05132a02150
private theorem box30328_11_gram296_checked : box30328_11_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram295_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram296_run (by decide +kernel)

private def box30328_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram295_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram297_run0 : Option (Grid 12) := box30328_11_gram297_run0Rows.map Grid.ofRows
private theorem box30328_11_gram297_run0_eq : (box30328_11_gram295_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram297_run0 := by decide +kernel

private theorem box30328_11_gram297_run : box30328_11_gram295_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram297_run0 :=
  box30328_11_gram297_run0_eq

def box30328_11_gram297 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram297_checked : box30328_11_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram295_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram297_run (by decide +kernel)

def box30328_11_gram295 : Tree 12 := .split 21 0x53b76052b3a071a5657272b5a372b052a1b0b2a032a0b073b3a0a0b5a372b052b2a032a0a0b5b0a5ba75 0 5 (147729214248674) box30328_11_gram296 box30328_11_gram297
private theorem box30328_11_gram295_checked : box30328_11_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram293_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram295_run box30328_11_gram295_left_eq box30328_11_gram295_right_eq box30328_11_gram296_checked box30328_11_gram297_checked

def box30328_11_gram293 : Tree 12 := .split 8 0xa37232a0a37232a0a0b5a372b0527250 5 7 (-183854079001750) box30328_11_gram294 box30328_11_gram295
private theorem box30328_11_gram293_checked : box30328_11_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram293_run box30328_11_gram293_left_eq box30328_11_gram293_right_eq box30328_11_gram294_checked box30328_11_gram295_checked

private def box30328_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram292_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram298_run0 : Option (Grid 12) := box30328_11_gram298_run0Rows.map Grid.ofRows
private theorem box30328_11_gram298_run0_eq : (box30328_11_gram292_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram298_run0 := by decide +kernel

private theorem box30328_11_gram298_run : box30328_11_gram292_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram298_run0 :=
  box30328_11_gram298_run0_eq

def box30328_11_gram298 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram298_checked : box30328_11_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram292_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram298_run (by decide +kernel)

def box30328_11_gram292 : Tree 12 := .split 2 0x327072b5 0 7 (136074157382387) box30328_11_gram293 box30328_11_gram298
private theorem box30328_11_gram292_checked : box30328_11_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram284_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram292_run box30328_11_gram292_left_eq box30328_11_gram292_right_eq box30328_11_gram293_checked box30328_11_gram298_checked

def box30328_11_gram284 : Tree 12 := .split 2 0xb2a5ba75 0 5 (136074157382387) box30328_11_gram285 box30328_11_gram292
theorem box30328_11_gram284_checked : box30328_11_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram284_run box30328_11_gram284_left_eq box30328_11_gram284_right_eq box30328_11_gram285_checked box30328_11_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
