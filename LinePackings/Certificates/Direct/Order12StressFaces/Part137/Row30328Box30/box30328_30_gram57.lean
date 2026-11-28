module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram43_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram57_run0 : Option (Grid 12) := box30328_30_gram57_run0Rows.map Grid.ofRows
private theorem box30328_30_gram57_run0_eq : (box30328_30_gram43_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75)) = box30328_30_gram57_run0 := by decide +kernel

private theorem box30328_30_gram57_run : box30328_30_gram43_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75) = box30328_30_gram57_run0 :=
  box30328_30_gram57_run0_eq

private def box30328_30_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram57_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram57_left : Option (Grid 12) := box30328_30_gram57_leftRows.map Grid.ofRows
private theorem box30328_30_gram57_left_eq : splitChild? row30328Orientation.signs box30328_30_gram57_run0 0 0 0 7 (108467895340888) false = box30328_30_gram57_left := by decide +kernel

private def box30328_30_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram57_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram57_right : Option (Grid 12) := box30328_30_gram57_rightRows.map Grid.ofRows
private theorem box30328_30_gram57_right_eq : splitChild? row30328Orientation.signs box30328_30_gram57_run0 0 0 0 7 (108467895340888) true = box30328_30_gram57_right := by decide +kernel

private def box30328_30_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram57_left.bind (run row30328Orientation.signs 32 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b0715320b27132707120721053b771a5a175a051b3a0a120712071a5b073b3a2a372a072b052b271a0513270a120721071a5a072a051a12071207210a07271207210))).map Grid.toRows)
private def box30328_30_gram58_run0 : Option (Grid 12) := box30328_30_gram58_run0Rows.map Grid.ofRows
private theorem box30328_30_gram58_run0_eq : (box30328_30_gram57_left.bind (run row30328Orientation.signs 32 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b0715320b27132707120721053b771a5a175a051b3a0a120712071a5b073b3a2a372a072b052b271a0513270a120721071a5a072a051a12071207210a07271207210)) = box30328_30_gram58_run0 := by decide +kernel

private def box30328_30_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram58_run0.bind (run row30328Orientation.signs 32 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b071))).map Grid.toRows)
private def box30328_30_gram58_run32 : Option (Grid 12) := box30328_30_gram58_run32Rows.map Grid.ofRows
private theorem box30328_30_gram58_run32_eq : (box30328_30_gram58_run0.bind (run row30328Orientation.signs 32 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b071)) = box30328_30_gram58_run32 := by decide +kernel

private def box30328_30_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram58_run32.bind (run row30328Orientation.signs 5 0x317031b7b3a0a053a372))).map Grid.toRows)
private def box30328_30_gram58_run64 : Option (Grid 12) := box30328_30_gram58_run64Rows.map Grid.ofRows
private theorem box30328_30_gram58_run64_eq : (box30328_30_gram58_run32.bind (run row30328Orientation.signs 5 0x317031b7b3a0a053a372)) = box30328_30_gram58_run64 := by decide +kernel

private theorem box30328_30_gram58_run : box30328_30_gram57_left.bind (run row30328Orientation.signs 69 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b0715320b27132707120721053b771a5a175a051b3a0a120712071a5b073b3a2a372a072b052b271a0513270a120721071a5a072a051a12071207210a07271207210) = box30328_30_gram58_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b0715320b27132707120721053b771a5a175a051b3a0a120712071a5b073b3a2a372a072b052b271a0513270a120721071a5a072a051a12071207210a07271207210 box30328_30_gram58_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b071 box30328_30_gram58_run32_eq (box30328_30_gram58_run64_eq))

private def box30328_30_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram58_run64 0 0 0 5 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram58_left : Option (Grid 12) := box30328_30_gram58_leftRows.map Grid.ofRows
private theorem box30328_30_gram58_left_eq : splitChild? row30328Orientation.signs box30328_30_gram58_run64 0 0 0 5 (86013174373092) false = box30328_30_gram58_left := by decide +kernel

private def box30328_30_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram58_run64 0 0 0 5 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram58_right : Option (Grid 12) := box30328_30_gram58_rightRows.map Grid.ofRows
private theorem box30328_30_gram58_right_eq : splitChild? row30328Orientation.signs box30328_30_gram58_run64 0 0 0 5 (86013174373092) true = box30328_30_gram58_right := by decide +kernel

private def box30328_30_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram58_left.bind (run row30328Orientation.signs 5 0x71507530713053203210))).map Grid.toRows)
private def box30328_30_gram59_run0 : Option (Grid 12) := box30328_30_gram59_run0Rows.map Grid.ofRows
private theorem box30328_30_gram59_run0_eq : (box30328_30_gram58_left.bind (run row30328Orientation.signs 5 0x71507530713053203210)) = box30328_30_gram59_run0 := by decide +kernel

private theorem box30328_30_gram59_run : box30328_30_gram58_left.bind (run row30328Orientation.signs 5 0x71507530713053203210) = box30328_30_gram59_run0 :=
  box30328_30_gram59_run0_eq

def box30328_30_gram59 : Tree 12 := .close 5 0x71507530713053203210
private theorem box30328_30_gram59_checked : box30328_30_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram59_run (by decide +kernel)

private def box30328_30_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram58_right.bind (run row30328Orientation.signs 3 0x507171507130))).map Grid.toRows)
private def box30328_30_gram60_run0 : Option (Grid 12) := box30328_30_gram60_run0Rows.map Grid.ofRows
private theorem box30328_30_gram60_run0_eq : (box30328_30_gram58_right.bind (run row30328Orientation.signs 3 0x507171507130)) = box30328_30_gram60_run0 := by decide +kernel

private theorem box30328_30_gram60_run : box30328_30_gram58_right.bind (run row30328Orientation.signs 3 0x507171507130) = box30328_30_gram60_run0 :=
  box30328_30_gram60_run0_eq

def box30328_30_gram60 : Tree 12 := .close 3 0x507171507130
private theorem box30328_30_gram60_checked : box30328_30_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram60_run (by decide +kernel)

def box30328_30_gram58 : Tree 12 := .split 69 0x317031b7b3a0a053a3725320321053b731b7b052b3a03120b210b073a053a072b052b3a053207120b21053b7b3a5b073a053a372b052b3a03270b210721053b7b3a5a372a072b052b0715320b27132707120721053b771a5a175a051b3a0a120712071a5b073b3a2a372a072b052b271a0513270a120721071a5a072a051a12071207210a07271207210 0 5 (86013174373092) box30328_30_gram59 box30328_30_gram60
private theorem box30328_30_gram58_checked : box30328_30_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram58_run box30328_30_gram58_left_eq box30328_30_gram58_right_eq box30328_30_gram59_checked box30328_30_gram60_checked

private def box30328_30_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram57_right.bind (run row30328Orientation.signs 32 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5b073a372a072a0513270a12071207210b3a771a5a372a072a0513270a1207120721071a5a072a051a1207120721071a5a07272a0a1207120a0738073a0727230))).map Grid.toRows)
private def box30328_30_gram61_run0 : Option (Grid 12) := box30328_30_gram61_run0Rows.map Grid.ofRows
private theorem box30328_30_gram61_run0_eq : (box30328_30_gram57_right.bind (run row30328Orientation.signs 32 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5b073a372a072a0513270a12071207210b3a771a5a372a072a0513270a1207120721071a5a072a051a1207120721071a5a07272a0a1207120a0738073a0727230)) = box30328_30_gram61_run0 := by decide +kernel

private def box30328_30_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram61_run0.bind (run row30328Orientation.signs 32 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5))).map Grid.toRows)
private def box30328_30_gram61_run32 : Option (Grid 12) := box30328_30_gram61_run32Rows.map Grid.ofRows
private theorem box30328_30_gram61_run32_eq : (box30328_30_gram61_run0.bind (run row30328Orientation.signs 32 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5)) = box30328_30_gram61_run32 := by decide +kernel

private def box30328_30_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram61_run32.bind (run row30328Orientation.signs 26 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120))).map Grid.toRows)
private def box30328_30_gram61_run64 : Option (Grid 12) := box30328_30_gram61_run64Rows.map Grid.ofRows
private theorem box30328_30_gram61_run64_eq : (box30328_30_gram61_run32.bind (run row30328Orientation.signs 26 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120)) = box30328_30_gram61_run64 := by decide +kernel

private theorem box30328_30_gram61_run : box30328_30_gram57_right.bind (run row30328Orientation.signs 90 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5b073a372a072a0513270a12071207210b3a771a5a372a072a0513270a1207120721071a5a072a051a1207120721071a5a07272a0a1207120a0738073a0727230) = box30328_30_gram61_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5b073a372a072a0513270a12071207210b3a771a5a372a072a0513270a1207120721071a5a072a051a1207120721071a5a07272a0a1207120a0738073a0727230 box30328_30_gram61_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5 box30328_30_gram61_run32_eq (box30328_30_gram61_run64_eq))

private def box30328_30_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram61_run64 0 0 0 5 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram61_left : Option (Grid 12) := box30328_30_gram61_leftRows.map Grid.ofRows
private theorem box30328_30_gram61_left_eq : splitChild? row30328Orientation.signs box30328_30_gram61_run64 0 0 0 5 (86013174373092) false = box30328_30_gram61_left := by decide +kernel

private def box30328_30_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram61_run64 0 0 0 5 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram61_right : Option (Grid 12) := box30328_30_gram61_rightRows.map Grid.ofRows
private theorem box30328_30_gram61_right_eq : splitChild? row30328Orientation.signs box30328_30_gram61_run64 0 0 0 5 (86013174373092) true = box30328_30_gram61_right := by decide +kernel

private def box30328_30_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram61_left.bind (run row30328Orientation.signs 3 0x537053203210))).map Grid.toRows)
private def box30328_30_gram62_run0 : Option (Grid 12) := box30328_30_gram62_run0Rows.map Grid.ofRows
private theorem box30328_30_gram62_run0_eq : (box30328_30_gram61_left.bind (run row30328Orientation.signs 3 0x537053203210)) = box30328_30_gram62_run0 := by decide +kernel

private theorem box30328_30_gram62_run : box30328_30_gram61_left.bind (run row30328Orientation.signs 3 0x537053203210) = box30328_30_gram62_run0 :=
  box30328_30_gram62_run0_eq

def box30328_30_gram62 : Tree 12 := .close 3 0x537053203210
private theorem box30328_30_gram62_checked : box30328_30_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram61_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram62_run (by decide +kernel)

private def box30328_30_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram61_right.bind (run row30328Orientation.signs 27 0x607565736073607276326532637053705310321063b886b0b3a0315053203120321053b731b7b0526052a051b3a08650215031203210))).map Grid.toRows)
private def box30328_30_gram63_run0 : Option (Grid 12) := box30328_30_gram63_run0Rows.map Grid.ofRows
private theorem box30328_30_gram63_run0_eq : (box30328_30_gram61_right.bind (run row30328Orientation.signs 27 0x607565736073607276326532637053705310321063b886b0b3a0315053203120321053b731b7b0526052a051b3a08650215031203210)) = box30328_30_gram63_run0 := by decide +kernel

private theorem box30328_30_gram63_run : box30328_30_gram61_right.bind (run row30328Orientation.signs 27 0x607565736073607276326532637053705310321063b886b0b3a0315053203120321053b731b7b0526052a051b3a08650215031203210) = box30328_30_gram63_run0 :=
  box30328_30_gram63_run0_eq

def box30328_30_gram63 : Tree 12 := .close 27 0x607565736073607276326532637053705310321063b886b0b3a0315053203120321053b731b7b0526052a051b3a08650215031203210
private theorem box30328_30_gram63_checked : box30328_30_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram63_run (by decide +kernel)

def box30328_30_gram61 : Tree 12 := .split 90 0x31a5a0538053a372b05265b05320b210321053b731b7b073b052b3a0b210b073a053a372a0726072b052b3a03270532071203120b210721053b7b073b3a0b073a372b052b3a032707120b210b073a372a072b052b3a0b210721071a5b0a5b073a372a072a051b3a03270a1207120721071a5b0a5b073a372a072a0513270a12071207210b3a771a5a372a072a0513270a1207120721071a5a072a051a1207120721071a5a07272a0a1207120a0738073a0727230 0 5 (86013174373092) box30328_30_gram62 box30328_30_gram63
private theorem box30328_30_gram61_checked : box30328_30_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram57_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram61_run box30328_30_gram61_left_eq box30328_30_gram61_right_eq box30328_30_gram62_checked box30328_30_gram63_checked

def box30328_30_gram57 : Tree 12 := .split 6 0x71a5a05172b5a1b5b2a5ba75 0 7 (108467895340888) box30328_30_gram58 box30328_30_gram61
theorem box30328_30_gram57_checked : box30328_30_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram43_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram57_run box30328_30_gram57_left_eq box30328_30_gram57_right_eq box30328_30_gram58_checked box30328_30_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
