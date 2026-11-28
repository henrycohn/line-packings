module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram41_right.bind (run row30328Orientation.signs 7 0x71a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram55_run0 : Option (Grid 12) := box30328_29_gram55_run0Rows.map Grid.ofRows
private theorem box30328_29_gram55_run0_eq : (box30328_29_gram41_right.bind (run row30328Orientation.signs 7 0x71a5a051712072b5a1b5b2a5ba75)) = box30328_29_gram55_run0 := by decide +kernel

private theorem box30328_29_gram55_run : box30328_29_gram41_right.bind (run row30328Orientation.signs 7 0x71a5a051712072b5a1b5b2a5ba75) = box30328_29_gram55_run0 :=
  box30328_29_gram55_run0_eq

private def box30328_29_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram55_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram55_left : Option (Grid 12) := box30328_29_gram55_leftRows.map Grid.ofRows
private theorem box30328_29_gram55_left_eq : splitChild? row30328Orientation.signs box30328_29_gram55_run0 0 0 0 7 (108078129635756) false = box30328_29_gram55_left := by decide +kernel

private def box30328_29_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram55_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram55_right : Option (Grid 12) := box30328_29_gram55_rightRows.map Grid.ofRows
private theorem box30328_29_gram55_right_eq : splitChild? row30328Orientation.signs box30328_29_gram55_run0 0 0 0 7 (108078129635756) true = box30328_29_gram55_right := by decide +kernel

private def box30328_29_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram55_left.bind (run row30328Orientation.signs 32 0x50717150713031203210317031b7b3a55320712053b7b3a5a372327053203120721053b7b3a771a5a1753270a1207120721071a5a372a072a0513270a1207210a07271207210))).map Grid.toRows)
private def box30328_29_gram56_run0 : Option (Grid 12) := box30328_29_gram56_run0Rows.map Grid.ofRows
private theorem box30328_29_gram56_run0_eq : (box30328_29_gram55_left.bind (run row30328Orientation.signs 32 0x50717150713031203210317031b7b3a55320712053b7b3a5a372327053203120721053b7b3a771a5a1753270a1207120721071a5a372a072a0513270a1207210a07271207210)) = box30328_29_gram56_run0 := by decide +kernel

private def box30328_29_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram56_run0.bind (run row30328Orientation.signs 3 0x507171507130))).map Grid.toRows)
private def box30328_29_gram56_run32 : Option (Grid 12) := box30328_29_gram56_run32Rows.map Grid.ofRows
private theorem box30328_29_gram56_run32_eq : (box30328_29_gram56_run0.bind (run row30328Orientation.signs 3 0x507171507130)) = box30328_29_gram56_run32 := by decide +kernel

private theorem box30328_29_gram56_run : box30328_29_gram55_left.bind (run row30328Orientation.signs 35 0x50717150713031203210317031b7b3a55320712053b7b3a5a372327053203120721053b7b3a771a5a1753270a1207120721071a5a372a072a0513270a1207210a07271207210) = box30328_29_gram56_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x50717150713031203210317031b7b3a55320712053b7b3a5a372327053203120721053b7b3a771a5a1753270a1207120721071a5a372a072a0513270a1207210a07271207210 box30328_29_gram56_run0_eq (box30328_29_gram56_run32_eq)

def box30328_29_gram56 : Tree 12 := .close 35 0x50717150713031203210317031b7b3a55320712053b7b3a5a372327053203120721053b7b3a771a5a1753270a1207120721071a5a372a072a0513270a1207210a07271207210
private theorem box30328_29_gram56_checked : box30328_29_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram55_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram56_run (by decide +kernel)

private def box30328_29_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram55_right.bind (run row30328Orientation.signs 32 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051b3a03270a120721071a5b0a5b073a372a072a051a12071207210b3a771a5a372a072a0513270a120721071a5a07272a0a1207120a07380736372a07232707230))).map Grid.toRows)
private def box30328_29_gram57_run0 : Option (Grid 12) := box30328_29_gram57_run0Rows.map Grid.ofRows
private theorem box30328_29_gram57_run0_eq : (box30328_29_gram55_right.bind (run row30328Orientation.signs 32 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051b3a03270a120721071a5b0a5b073a372a072a051a12071207210b3a771a5a372a072a0513270a120721071a5a07272a0a1207120a07380736372a07232707230)) = box30328_29_gram57_run0 := by decide +kernel

private def box30328_29_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram57_run0.bind (run row30328Orientation.signs 32 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051))).map Grid.toRows)
private def box30328_29_gram57_run32 : Option (Grid 12) := box30328_29_gram57_run32Rows.map Grid.ofRows
private theorem box30328_29_gram57_run32_eq : (box30328_29_gram57_run0.bind (run row30328Orientation.signs 32 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051)) = box30328_29_gram57_run32 := by decide +kernel

private def box30328_29_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram57_run32.bind (run row30328Orientation.signs 27 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b073532031203210))).map Grid.toRows)
private def box30328_29_gram57_run64 : Option (Grid 12) := box30328_29_gram57_run64Rows.map Grid.ofRows
private theorem box30328_29_gram57_run64_eq : (box30328_29_gram57_run32.bind (run row30328Orientation.signs 27 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b073532031203210)) = box30328_29_gram57_run64 := by decide +kernel

private theorem box30328_29_gram57_run : box30328_29_gram55_right.bind (run row30328Orientation.signs 91 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051b3a03270a120721071a5b0a5b073a372a072a051a12071207210b3a771a5a372a072a0513270a120721071a5a07272a0a1207120a07380736372a07232707230) = box30328_29_gram57_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051b3a03270a120721071a5b0a5b073a372a072a051a12071207210b3a771a5a372a072a0513270a120721071a5a07272a0a1207120a07380736372a07232707230 box30328_29_gram57_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051 box30328_29_gram57_run32_eq (box30328_29_gram57_run64_eq))

def box30328_29_gram57 : Tree 12 := .close 91 0x607565736073507376537053637265b053705320321063b8b0738653607265b031505320321063b853b7b3a531a5b07353203120321053b731b7b3a5a37286505320321053b731b7b3a0a05380536572a372b052532071203120b21053b7b073b3a063703270721071a5b0a5b073a372a0726072a051b3a03270a120721071a5b0a5b073a372a072a051a12071207210b3a771a5a372a072a0513270a120721071a5a07272a0a1207120a07380736372a07232707230
private theorem box30328_29_gram57_checked : box30328_29_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram57_run (by decide +kernel)

def box30328_29_gram55 : Tree 12 := .split 7 0x71a5a051712072b5a1b5b2a5ba75 0 7 (108078129635756) box30328_29_gram56 box30328_29_gram57
theorem box30328_29_gram55_checked : box30328_29_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram41_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram55_run box30328_29_gram55_left_eq box30328_29_gram55_right_eq box30328_29_gram56_checked box30328_29_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
