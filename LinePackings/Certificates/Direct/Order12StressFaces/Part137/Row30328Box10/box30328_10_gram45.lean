module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram44_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_10_gram45_run0 : Option (Grid 12) := box30328_10_gram45_run0Rows.map Grid.ofRows
private theorem box30328_10_gram45_run0_eq : (box30328_10_gram44_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_10_gram45_run0 := by decide +kernel

private theorem box30328_10_gram45_run : box30328_10_gram44_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_10_gram45_run0 :=
  box30328_10_gram45_run0_eq

private def box30328_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram45_run0 0 0 0 5 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram45_left : Option (Grid 12) := box30328_10_gram45_leftRows.map Grid.ofRows
private theorem box30328_10_gram45_left_eq : splitChild? row30328Orientation.signs box30328_10_gram45_run0 0 0 0 5 (65692610834925) false = box30328_10_gram45_left := by decide +kernel

private def box30328_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram45_run0 0 0 0 5 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram45_right : Option (Grid 12) := box30328_10_gram45_rightRows.map Grid.ofRows
private theorem box30328_10_gram45_right_eq : splitChild? row30328Orientation.signs box30328_10_gram45_run0 0 0 0 5 (65692610834925) true = box30328_10_gram45_right := by decide +kernel

private def box30328_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram45_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_10_gram46_run0 : Option (Grid 12) := box30328_10_gram46_run0Rows.map Grid.ofRows
private theorem box30328_10_gram46_run0_eq : (box30328_10_gram45_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_10_gram46_run0 := by decide +kernel

private theorem box30328_10_gram46_run : box30328_10_gram45_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_10_gram46_run0 :=
  box30328_10_gram46_run0_eq

private def box30328_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram46_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram46_left : Option (Grid 12) := box30328_10_gram46_leftRows.map Grid.ofRows
private theorem box30328_10_gram46_left_eq : splitChild? row30328Orientation.signs box30328_10_gram46_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram46_left := by decide +kernel

private def box30328_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram46_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram46_right : Option (Grid 12) := box30328_10_gram46_rightRows.map Grid.ofRows
private theorem box30328_10_gram46_right_eq : splitChild? row30328Orientation.signs box30328_10_gram46_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram46_right := by decide +kernel

private def box30328_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram46_left.bind (run row30328Orientation.signs 19 0x215050212150502121505021215050212150502121505021215050212150b2a5ba7550212150))).map Grid.toRows)
private def box30328_10_gram47_run0 : Option (Grid 12) := box30328_10_gram47_run0Rows.map Grid.ofRows
private theorem box30328_10_gram47_run0_eq : (box30328_10_gram46_left.bind (run row30328Orientation.signs 19 0x215050212150502121505021215050212150502121505021215050212150b2a5ba7550212150)) = box30328_10_gram47_run0 := by decide +kernel

private theorem box30328_10_gram47_run : box30328_10_gram46_left.bind (run row30328Orientation.signs 19 0x215050212150502121505021215050212150502121505021215050212150b2a5ba7550212150) = box30328_10_gram47_run0 :=
  box30328_10_gram47_run0_eq

private def box30328_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram47_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram47_left : Option (Grid 12) := box30328_10_gram47_leftRows.map Grid.ofRows
private theorem box30328_10_gram47_left_eq : splitChild? row30328Orientation.signs box30328_10_gram47_run0 0 0 0 7 (135756195730783) false = box30328_10_gram47_left := by decide +kernel

private def box30328_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram47_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram47_right : Option (Grid 12) := box30328_10_gram47_rightRows.map Grid.ofRows
private theorem box30328_10_gram47_right_eq : splitChild? row30328Orientation.signs box30328_10_gram47_run0 0 0 0 7 (135756195730783) true = box30328_10_gram47_right := by decide +kernel

private def box30328_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram47_left.bind (run row30328Orientation.signs 24 0x53b7b352532132503150753053203120321053b731b771a5a132b3a032a071203120b3a7b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_10_gram48_run0 : Option (Grid 12) := box30328_10_gram48_run0Rows.map Grid.ofRows
private theorem box30328_10_gram48_run0_eq : (box30328_10_gram47_left.bind (run row30328Orientation.signs 24 0x53b7b352532132503150753053203120321053b731b771a5a132b3a032a071203120b3a7b073b3a2a372a07232707250)) = box30328_10_gram48_run0 := by decide +kernel

private theorem box30328_10_gram48_run : box30328_10_gram47_left.bind (run row30328Orientation.signs 24 0x53b7b352532132503150753053203120321053b731b771a5a132b3a032a071203120b3a7b073b3a2a372a07232707250) = box30328_10_gram48_run0 :=
  box30328_10_gram48_run0_eq

def box30328_10_gram48 : Tree 12 := .close 24 0x53b7b352532132503150753053203120321053b731b771a5a132b3a032a071203120b3a7b073b3a2a372a07232707250
private theorem box30328_10_gram48_checked : box30328_10_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram48_run (by decide +kernel)

private def box30328_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram47_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_10_gram49_run0 : Option (Grid 12) := box30328_10_gram49_run0Rows.map Grid.ofRows
private theorem box30328_10_gram49_run0_eq : (box30328_10_gram47_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230)) = box30328_10_gram49_run0 := by decide +kernel

private theorem box30328_10_gram49_run : box30328_10_gram47_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230) = box30328_10_gram49_run0 :=
  box30328_10_gram49_run0_eq

def box30328_10_gram49 : Tree 12 := .close 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230
private theorem box30328_10_gram49_checked : box30328_10_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram49_run (by decide +kernel)

def box30328_10_gram47 : Tree 12 := .split 19 0x215050212150502121505021215050212150502121505021215050212150b2a5ba7550212150 0 7 (135756195730783) box30328_10_gram48 box30328_10_gram49
private theorem box30328_10_gram47_checked : box30328_10_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram47_run box30328_10_gram47_left_eq box30328_10_gram47_right_eq box30328_10_gram48_checked box30328_10_gram49_checked

private def box30328_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram46_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box30328_10_gram50_run0 : Option (Grid 12) := box30328_10_gram50_run0Rows.map Grid.ofRows
private theorem box30328_10_gram50_run0_eq : (box30328_10_gram46_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150)) = box30328_10_gram50_run0 := by decide +kernel

private theorem box30328_10_gram50_run : box30328_10_gram46_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150) = box30328_10_gram50_run0 :=
  box30328_10_gram50_run0_eq

private def box30328_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram50_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram50_left : Option (Grid 12) := box30328_10_gram50_leftRows.map Grid.ofRows
private theorem box30328_10_gram50_left_eq : splitChild? row30328Orientation.signs box30328_10_gram50_run0 0 0 0 7 (135756195730783) false = box30328_10_gram50_left := by decide +kernel

private def box30328_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram50_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram50_right : Option (Grid 12) := box30328_10_gram50_rightRows.map Grid.ofRows
private theorem box30328_10_gram50_right_eq : splitChild? row30328Orientation.signs box30328_10_gram50_run0 0 0 0 7 (135756195730783) true = box30328_10_gram50_right := by decide +kernel

private def box30328_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram50_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_10_gram51_run0 : Option (Grid 12) := box30328_10_gram51_run0Rows.map Grid.ofRows
private theorem box30328_10_gram51_run0_eq : (box30328_10_gram50_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_10_gram51_run0 := by decide +kernel

private theorem box30328_10_gram51_run : box30328_10_gram50_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_10_gram51_run0 :=
  box30328_10_gram51_run0_eq

def box30328_10_gram51 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_10_gram51_checked : box30328_10_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram51_run (by decide +kernel)

private def box30328_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram50_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_10_gram52_run0 : Option (Grid 12) := box30328_10_gram52_run0Rows.map Grid.ofRows
private theorem box30328_10_gram52_run0_eq : (box30328_10_gram50_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_10_gram52_run0 := by decide +kernel

private theorem box30328_10_gram52_run : box30328_10_gram50_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_10_gram52_run0 :=
  box30328_10_gram52_run0_eq

def box30328_10_gram52 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_10_gram52_checked : box30328_10_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram52_run (by decide +kernel)

def box30328_10_gram50 : Tree 12 := .split 6 0x502121505021215050212150 0 7 (135756195730783) box30328_10_gram51 box30328_10_gram52
private theorem box30328_10_gram50_checked : box30328_10_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram50_run box30328_10_gram50_left_eq box30328_10_gram50_right_eq box30328_10_gram51_checked box30328_10_gram52_checked

def box30328_10_gram46 : Tree 12 := .split 2 0xa052b051 5 7 (-161311345794201) box30328_10_gram47 box30328_10_gram50
private theorem box30328_10_gram46_checked : box30328_10_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram46_run box30328_10_gram46_left_eq box30328_10_gram46_right_eq box30328_10_gram47_checked box30328_10_gram50_checked

private theorem box30328_10_gram53_run : box30328_10_gram45_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram45_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram45_right

private def box30328_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram45_right 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram53_left : Option (Grid 12) := box30328_10_gram53_leftRows.map Grid.ofRows
private theorem box30328_10_gram53_left_eq : splitChild? row30328Orientation.signs box30328_10_gram45_right 0 0 5 7 (-161311345794201) false = box30328_10_gram53_left := by decide +kernel

private def box30328_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram45_right 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram53_right : Option (Grid 12) := box30328_10_gram53_rightRows.map Grid.ofRows
private theorem box30328_10_gram53_right_eq : splitChild? row30328Orientation.signs box30328_10_gram45_right 0 0 5 7 (-161311345794201) true = box30328_10_gram53_right := by decide +kernel

private def box30328_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_10_gram54_run0 : Option (Grid 12) := box30328_10_gram54_run0Rows.map Grid.ofRows
private theorem box30328_10_gram54_run0_eq : (box30328_10_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_10_gram54_run0 := by decide +kernel

private theorem box30328_10_gram54_run : box30328_10_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_10_gram54_run0 :=
  box30328_10_gram54_run0_eq

private def box30328_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram54_run0 0 0 0 5 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram54_left : Option (Grid 12) := box30328_10_gram54_leftRows.map Grid.ofRows
private theorem box30328_10_gram54_left_eq : splitChild? row30328Orientation.signs box30328_10_gram54_run0 0 0 0 5 (89047139133544) false = box30328_10_gram54_left := by decide +kernel

private def box30328_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram54_run0 0 0 0 5 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram54_right : Option (Grid 12) := box30328_10_gram54_rightRows.map Grid.ofRows
private theorem box30328_10_gram54_right_eq : splitChild? row30328Orientation.signs box30328_10_gram54_run0 0 0 0 5 (89047139133544) true = box30328_10_gram54_right := by decide +kernel

private def box30328_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_10_gram55_run0 : Option (Grid 12) := box30328_10_gram55_run0Rows.map Grid.ofRows
private theorem box30328_10_gram55_run0_eq : (box30328_10_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_10_gram55_run0 := by decide +kernel

private theorem box30328_10_gram55_run : box30328_10_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_10_gram55_run0 :=
  box30328_10_gram55_run0_eq

private def box30328_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram55_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram55_left : Option (Grid 12) := box30328_10_gram55_leftRows.map Grid.ofRows
private theorem box30328_10_gram55_left_eq : splitChild? row30328Orientation.signs box30328_10_gram55_run0 0 0 0 7 (135756195730783) false = box30328_10_gram55_left := by decide +kernel

private def box30328_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram55_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram55_right : Option (Grid 12) := box30328_10_gram55_rightRows.map Grid.ofRows
private theorem box30328_10_gram55_right_eq : splitChild? row30328Orientation.signs box30328_10_gram55_run0 0 0 0 7 (135756195730783) true = box30328_10_gram55_right := by decide +kernel

private theorem box30328_10_gram56_run : box30328_10_gram55_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram55_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram55_left

private def box30328_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram55_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram56_left : Option (Grid 12) := box30328_10_gram56_leftRows.map Grid.ofRows
private theorem box30328_10_gram56_left_eq : splitChild? row30328Orientation.signs box30328_10_gram55_left 0 0 5 7 (-183565563210422) false = box30328_10_gram56_left := by decide +kernel

private def box30328_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram55_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram56_right : Option (Grid 12) := box30328_10_gram56_rightRows.map Grid.ofRows
private theorem box30328_10_gram56_right_eq : splitChild? row30328Orientation.signs box30328_10_gram55_left 0 0 5 7 (-183565563210422) true = box30328_10_gram56_right := by decide +kernel

private def box30328_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram56_left.bind (run row30328Orientation.signs 32 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b073b3a26572a372a0726072b05232707120b2a572a5ba75))).map Grid.toRows)
private def box30328_10_gram57_run0 : Option (Grid 12) := box30328_10_gram57_run0Rows.map Grid.ofRows
private theorem box30328_10_gram57_run0_eq : (box30328_10_gram56_left.bind (run row30328Orientation.signs 32 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b073b3a26572a372a0726072b05232707120b2a572a5ba75)) = box30328_10_gram57_run0 := by decide +kernel

private def box30328_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram57_run0.bind (run row30328Orientation.signs 4 0x31203210327672b5))).map Grid.toRows)
private def box30328_10_gram57_run32 : Option (Grid 12) := box30328_10_gram57_run32Rows.map Grid.ofRows
private theorem box30328_10_gram57_run32_eq : (box30328_10_gram57_run0.bind (run row30328Orientation.signs 4 0x31203210327672b5)) = box30328_10_gram57_run32 := by decide +kernel

private theorem box30328_10_gram57_run : box30328_10_gram56_left.bind (run row30328Orientation.signs 36 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b073b3a26572a372a0726072b05232707120b2a572a5ba75) = box30328_10_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b073b3a26572a372a0726072b05232707120b2a572a5ba75 box30328_10_gram57_run0_eq (box30328_10_gram57_run32_eq)

def box30328_10_gram57 : Tree 12 := .close 36 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b073b3a26572a372a0726072b05232707120b2a572a5ba75
private theorem box30328_10_gram57_checked : box30328_10_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram57_run (by decide +kernel)

private def box30328_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram56_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram58_run0 : Option (Grid 12) := box30328_10_gram58_run0Rows.map Grid.ofRows
private theorem box30328_10_gram58_run0_eq : (box30328_10_gram56_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_10_gram58_run0 := by decide +kernel

private def box30328_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram58_run0.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120))).map Grid.toRows)
private def box30328_10_gram58_run32 : Option (Grid 12) := box30328_10_gram58_run32Rows.map Grid.ofRows
private theorem box30328_10_gram58_run32_eq : (box30328_10_gram58_run0.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120)) = box30328_10_gram58_run32 := by decide +kernel

private def box30328_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram58_run32.bind (run row30328Orientation.signs 4 0x5031315053203120))).map Grid.toRows)
private def box30328_10_gram58_run64 : Option (Grid 12) := box30328_10_gram58_run64Rows.map Grid.ofRows
private theorem box30328_10_gram58_run64_eq : (box30328_10_gram58_run32.bind (run row30328Orientation.signs 4 0x5031315053203120)) = box30328_10_gram58_run64 := by decide +kernel

private theorem box30328_10_gram58_run : box30328_10_gram56_right.bind (run row30328Orientation.signs 68 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_10_gram58_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_10_gram58_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120 box30328_10_gram58_run32_eq (box30328_10_gram58_run64_eq))

def box30328_10_gram58 : Tree 12 := .close 68 0x5031315053203120321053b731b7b3a571a5a372a1b071305320321053b731b772b571a5b073a1b0b3a07120b073a372a072b052b3a0b21072b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75
private theorem box30328_10_gram58_checked : box30328_10_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram58_run (by decide +kernel)

def box30328_10_gram56 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram57 box30328_10_gram58
private theorem box30328_10_gram56_checked : box30328_10_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram56_run box30328_10_gram56_left_eq box30328_10_gram56_right_eq box30328_10_gram57_checked box30328_10_gram58_checked

private def box30328_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram55_right.bind (run row30328Orientation.signs 32 0x763063b8b38760728732327072608650873082307620652082b680b6b07360738053b3a05320b21063b853b7b073b052b3a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230))).map Grid.toRows)
private def box30328_10_gram59_run0 : Option (Grid 12) := box30328_10_gram59_run0Rows.map Grid.ofRows
private theorem box30328_10_gram59_run0_eq : (box30328_10_gram55_right.bind (run row30328Orientation.signs 32 0x763063b8b38760728732327072608650873082307620652082b680b6b07360738053b3a05320b21063b853b7b073b052b3a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230)) = box30328_10_gram59_run0 := by decide +kernel

private def box30328_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram59_run0.bind (run row30328Orientation.signs 13 0x763063b8b38760728732327072608650873082307620652082b6))).map Grid.toRows)
private def box30328_10_gram59_run32 : Option (Grid 12) := box30328_10_gram59_run32Rows.map Grid.ofRows
private theorem box30328_10_gram59_run32_eq : (box30328_10_gram59_run0.bind (run row30328Orientation.signs 13 0x763063b8b38760728732327072608650873082307620652082b6)) = box30328_10_gram59_run32 := by decide +kernel

private theorem box30328_10_gram59_run : box30328_10_gram55_right.bind (run row30328Orientation.signs 45 0x763063b8b38760728732327072608650873082307620652082b680b6b07360738053b3a05320b21063b853b7b073b052b3a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230) = box30328_10_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x763063b8b38760728732327072608650873082307620652082b680b6b07360738053b3a05320b21063b853b7b073b052b3a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230 box30328_10_gram59_run0_eq (box30328_10_gram59_run32_eq)

def box30328_10_gram59 : Tree 12 := .close 45 0x763063b8b38760728732327072608650873082307620652082b680b6b07360738053b3a05320b21063b853b7b073b052b3a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230
private theorem box30328_10_gram59_checked : box30328_10_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram59_run (by decide +kernel)

def box30328_10_gram55 : Tree 12 := .split 2 0xb0522150 0 7 (135756195730783) box30328_10_gram56 box30328_10_gram59
private theorem box30328_10_gram55_checked : box30328_10_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram55_run box30328_10_gram55_left_eq box30328_10_gram55_right_eq box30328_10_gram56_checked box30328_10_gram59_checked

private def box30328_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_10_gram60_run0 : Option (Grid 12) := box30328_10_gram60_run0Rows.map Grid.ofRows
private theorem box30328_10_gram60_run0_eq : (box30328_10_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_10_gram60_run0 := by decide +kernel

private theorem box30328_10_gram60_run : box30328_10_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_10_gram60_run0 :=
  box30328_10_gram60_run0_eq

private def box30328_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram60_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram60_left : Option (Grid 12) := box30328_10_gram60_leftRows.map Grid.ofRows
private theorem box30328_10_gram60_left_eq : splitChild? row30328Orientation.signs box30328_10_gram60_run0 0 0 0 7 (135756195730783) false = box30328_10_gram60_left := by decide +kernel

private def box30328_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram60_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram60_right : Option (Grid 12) := box30328_10_gram60_rightRows.map Grid.ofRows
private theorem box30328_10_gram60_right_eq : splitChild? row30328Orientation.signs box30328_10_gram60_run0 0 0 0 7 (135756195730783) true = box30328_10_gram60_right := by decide +kernel

private def box30328_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram60_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_10_gram61_run0 : Option (Grid 12) := box30328_10_gram61_run0Rows.map Grid.ofRows
private theorem box30328_10_gram61_run0_eq : (box30328_10_gram60_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_10_gram61_run0 := by decide +kernel

private theorem box30328_10_gram61_run : box30328_10_gram60_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_10_gram61_run0 :=
  box30328_10_gram61_run0_eq

private def box30328_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram61_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram61_left : Option (Grid 12) := box30328_10_gram61_leftRows.map Grid.ofRows
private theorem box30328_10_gram61_left_eq : splitChild? row30328Orientation.signs box30328_10_gram61_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram61_left := by decide +kernel

private def box30328_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram61_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram61_right : Option (Grid 12) := box30328_10_gram61_rightRows.map Grid.ofRows
private theorem box30328_10_gram61_right_eq : splitChild? row30328Orientation.signs box30328_10_gram61_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram61_right := by decide +kernel

private def box30328_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram61_left.bind (run row30328Orientation.signs 32 0x3120327631766385658385637263865363726172763265325320321063b872b571a531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram62_run0 : Option (Grid 12) := box30328_10_gram62_run0Rows.map Grid.ofRows
private theorem box30328_10_gram62_run0_eq : (box30328_10_gram61_left.bind (run row30328Orientation.signs 32 0x3120327631766385658385637263865363726172763265325320321063b872b571a531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_10_gram62_run0 := by decide +kernel

private def box30328_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram62_run0.bind (run row30328Orientation.signs 16 0x3120327631766385658385637263865363726172763265325320321063b872b5))).map Grid.toRows)
private def box30328_10_gram62_run32 : Option (Grid 12) := box30328_10_gram62_run32Rows.map Grid.ofRows
private theorem box30328_10_gram62_run32_eq : (box30328_10_gram62_run0.bind (run row30328Orientation.signs 16 0x3120327631766385658385637263865363726172763265325320321063b872b5)) = box30328_10_gram62_run32 := by decide +kernel

private theorem box30328_10_gram62_run : box30328_10_gram61_left.bind (run row30328Orientation.signs 48 0x3120327631766385658385637263865363726172763265325320321063b872b571a531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_10_gram62_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x3120327631766385658385637263865363726172763265325320321063b872b571a531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_10_gram62_run0_eq (box30328_10_gram62_run32_eq)

def box30328_10_gram62 : Tree 12 := .close 48 0x3120327631766385658385637263865363726172763265325320321063b872b571a531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_10_gram62_checked : box30328_10_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram62_run (by decide +kernel)

private def box30328_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram61_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram63_run0 : Option (Grid 12) := box30328_10_gram63_run0Rows.map Grid.ofRows
private theorem box30328_10_gram63_run0_eq : (box30328_10_gram61_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_10_gram63_run0 := by decide +kernel

private def box30328_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram63_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5))).map Grid.toRows)
private def box30328_10_gram63_run32 : Option (Grid 12) := box30328_10_gram63_run32Rows.map Grid.ofRows
private theorem box30328_10_gram63_run32_eq : (box30328_10_gram63_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5)) = box30328_10_gram63_run32 := by decide +kernel

private def box30328_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram63_run32.bind (run row30328Orientation.signs 21 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320))).map Grid.toRows)
private def box30328_10_gram63_run64 : Option (Grid 12) := box30328_10_gram63_run64Rows.map Grid.ofRows
private theorem box30328_10_gram63_run64_eq : (box30328_10_gram63_run32.bind (run row30328Orientation.signs 21 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320)) = box30328_10_gram63_run64 := by decide +kernel

private theorem box30328_10_gram63_run : box30328_10_gram61_right.bind (run row30328Orientation.signs 85 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_10_gram63_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 box30328_10_gram63_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5 box30328_10_gram63_run32_eq (box30328_10_gram63_run64_eq))

def box30328_10_gram63 : Tree 12 := .close 85 0x327676b572b56385b2656583726386536372653265b0321063b853b772b531a5b073a372a1b086505320b310b210321053b731b772b571a5b0738053a0726072a1b0b3a05320b210321053b731b772b571a5b0736572a372a072b052a051a1b0b3a0b210321031b772b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75
private theorem box30328_10_gram63_checked : box30328_10_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram63_run (by decide +kernel)

def box30328_10_gram61 : Tree 12 := .split 1 0x7120 5 7 (-183565563210422) box30328_10_gram62 box30328_10_gram63
private theorem box30328_10_gram61_checked : box30328_10_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram61_run box30328_10_gram61_left_eq box30328_10_gram61_right_eq box30328_10_gram62_checked box30328_10_gram63_checked

private def box30328_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram60_right.bind (run row30328Orientation.signs 32 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b0736073a372a072b0526052b3a072a032708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_10_gram64_run0 : Option (Grid 12) := box30328_10_gram64_run0Rows.map Grid.ofRows
private theorem box30328_10_gram64_run0_eq : (box30328_10_gram60_right.bind (run row30328Orientation.signs 32 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b0736073a372a072b0526052b3a072a032708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_10_gram64_run0 := by decide +kernel

private def box30328_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram64_run0.bind (run row30328Orientation.signs 21 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b073))).map Grid.toRows)
private def box30328_10_gram64_run32 : Option (Grid 12) := box30328_10_gram64_run32Rows.map Grid.ofRows
private theorem box30328_10_gram64_run32_eq : (box30328_10_gram64_run0.bind (run row30328Orientation.signs 21 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b073)) = box30328_10_gram64_run32 := by decide +kernel

private theorem box30328_10_gram64_run : box30328_10_gram60_right.bind (run row30328Orientation.signs 53 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b0736073a372a072b0526052b3a072a032708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_10_gram64_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b0736073a372a072b0526052b3a072a032708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_10_gram64_run0_eq (box30328_10_gram64_run32_eq)

def box30328_10_gram64 : Tree 12 := .close 53 0x80b6b0738073607370636072b05287b072607630b21063b880b6b0736073b3a08650652063b880b6b0736073a372a072b0526052b3a072a032708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_10_gram64_checked : box30328_10_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram64_run (by decide +kernel)

def box30328_10_gram60 : Tree 12 := .split 3 0x3120b0522150 0 7 (135756195730783) box30328_10_gram61 box30328_10_gram64
private theorem box30328_10_gram60_checked : box30328_10_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram60_run box30328_10_gram60_left_eq box30328_10_gram60_right_eq box30328_10_gram61_checked box30328_10_gram64_checked

def box30328_10_gram54 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (89047139133544) box30328_10_gram55 box30328_10_gram60
private theorem box30328_10_gram54_checked : box30328_10_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram54_run box30328_10_gram54_left_eq box30328_10_gram54_right_eq box30328_10_gram55_checked box30328_10_gram60_checked

private def box30328_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram53_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_10_gram65_run0 : Option (Grid 12) := box30328_10_gram65_run0Rows.map Grid.ofRows
private theorem box30328_10_gram65_run0_eq : (box30328_10_gram53_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_10_gram65_run0 := by decide +kernel

private theorem box30328_10_gram65_run : box30328_10_gram53_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_10_gram65_run0 :=
  box30328_10_gram65_run0_eq

private def box30328_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram65_run0 0 0 0 5 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram65_left : Option (Grid 12) := box30328_10_gram65_leftRows.map Grid.ofRows
private theorem box30328_10_gram65_left_eq : splitChild? row30328Orientation.signs box30328_10_gram65_run0 0 0 0 5 (89047139133544) false = box30328_10_gram65_left := by decide +kernel

private def box30328_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram65_run0 0 0 0 5 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram65_right : Option (Grid 12) := box30328_10_gram65_rightRows.map Grid.ofRows
private theorem box30328_10_gram65_right_eq : splitChild? row30328Orientation.signs box30328_10_gram65_run0 0 0 0 5 (89047139133544) true = box30328_10_gram65_right := by decide +kernel

private def box30328_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram65_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_10_gram66_run0 : Option (Grid 12) := box30328_10_gram66_run0Rows.map Grid.ofRows
private theorem box30328_10_gram66_run0_eq : (box30328_10_gram65_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_10_gram66_run0 := by decide +kernel

private theorem box30328_10_gram66_run : box30328_10_gram65_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_10_gram66_run0 :=
  box30328_10_gram66_run0_eq

private def box30328_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram66_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram66_left : Option (Grid 12) := box30328_10_gram66_leftRows.map Grid.ofRows
private theorem box30328_10_gram66_left_eq : splitChild? row30328Orientation.signs box30328_10_gram66_run0 0 0 0 7 (135756195730783) false = box30328_10_gram66_left := by decide +kernel

private def box30328_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram66_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram66_right : Option (Grid 12) := box30328_10_gram66_rightRows.map Grid.ofRows
private theorem box30328_10_gram66_right_eq : splitChild? row30328Orientation.signs box30328_10_gram66_run0 0 0 0 7 (135756195730783) true = box30328_10_gram66_right := by decide +kernel

private def box30328_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram66_left.bind (run row30328Orientation.signs 32 0xa1b753a7a372a072a05172a032707120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a0a07272a07120a07272a071a5a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_10_gram67_run0 : Option (Grid 12) := box30328_10_gram67_run0Rows.map Grid.ofRows
private theorem box30328_10_gram67_run0_eq : (box30328_10_gram66_left.bind (run row30328Orientation.signs 32 0xa1b753a7a372a072a05172a032707120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a0a07272a07120a07272a071a5a07272a0a07272a0a07272a0a07272a0)) = box30328_10_gram67_run0 := by decide +kernel

private def box30328_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram67_run0.bind (run row30328Orientation.signs 4 0xa1b753a7a372a072))).map Grid.toRows)
private def box30328_10_gram67_run32 : Option (Grid 12) := box30328_10_gram67_run32Rows.map Grid.ofRows
private theorem box30328_10_gram67_run32_eq : (box30328_10_gram67_run0.bind (run row30328Orientation.signs 4 0xa1b753a7a372a072)) = box30328_10_gram67_run32 := by decide +kernel

private theorem box30328_10_gram67_run : box30328_10_gram66_left.bind (run row30328Orientation.signs 36 0xa1b753a7a372a072a05172a032707120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a0a07272a07120a07272a071a5a07272a0a07272a0a07272a0a07272a0) = box30328_10_gram67_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa1b753a7a372a072a05172a032707120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a0a07272a07120a07272a071a5a07272a0a07272a0a07272a0a07272a0 box30328_10_gram67_run0_eq (box30328_10_gram67_run32_eq)

private def box30328_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram67_run32 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram67_left : Option (Grid 12) := box30328_10_gram67_leftRows.map Grid.ofRows
private theorem box30328_10_gram67_left_eq : splitChild? row30328Orientation.signs box30328_10_gram67_run32 0 0 5 7 (-139057128377980) false = box30328_10_gram67_left := by decide +kernel

private def box30328_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram67_run32 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram67_right : Option (Grid 12) := box30328_10_gram67_rightRows.map Grid.ofRows
private theorem box30328_10_gram67_right_eq : splitChild? row30328Orientation.signs box30328_10_gram67_run32 0 0 5 7 (-139057128377980) true = box30328_10_gram67_right := by decide +kernel

private def box30328_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram67_left.bind (run row30328Orientation.signs 22 0xb0a5b075b073b3a2a372a072b2713250532071207210321053b731b7b3a571a5ba75a37272a0327053203120))).map Grid.toRows)
private def box30328_10_gram68_run0 : Option (Grid 12) := box30328_10_gram68_run0Rows.map Grid.ofRows
private theorem box30328_10_gram68_run0_eq : (box30328_10_gram67_left.bind (run row30328Orientation.signs 22 0xb0a5b075b073b3a2a372a072b2713250532071207210321053b731b7b3a571a5ba75a37272a0327053203120)) = box30328_10_gram68_run0 := by decide +kernel

private theorem box30328_10_gram68_run : box30328_10_gram67_left.bind (run row30328Orientation.signs 22 0xb0a5b075b073b3a2a372a072b2713250532071207210321053b731b7b3a571a5ba75a37272a0327053203120) = box30328_10_gram68_run0 :=
  box30328_10_gram68_run0_eq

def box30328_10_gram68 : Tree 12 := .close 22 0xb0a5b075b073b3a2a372a072b2713250532071207210321053b731b7b3a571a5ba75a37272a0327053203120
private theorem box30328_10_gram68_checked : box30328_10_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram68_run (by decide +kernel)

private def box30328_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram67_right.bind (run row30328Orientation.signs 3 0x705353705320))).map Grid.toRows)
private def box30328_10_gram69_run0 : Option (Grid 12) := box30328_10_gram69_run0Rows.map Grid.ofRows
private theorem box30328_10_gram69_run0_eq : (box30328_10_gram67_right.bind (run row30328Orientation.signs 3 0x705353705320)) = box30328_10_gram69_run0 := by decide +kernel

private theorem box30328_10_gram69_run : box30328_10_gram67_right.bind (run row30328Orientation.signs 3 0x705353705320) = box30328_10_gram69_run0 :=
  box30328_10_gram69_run0_eq

def box30328_10_gram69 : Tree 12 := .close 3 0x705353705320
private theorem box30328_10_gram69_checked : box30328_10_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram69_run (by decide +kernel)

def box30328_10_gram67 : Tree 12 := .split 36 0xa1b753a7a372a072a05172a032707120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a0a07272a07120a07272a071a5a07272a0a07272a0a07272a0a07272a0 5 7 (-139057128377980) box30328_10_gram68 box30328_10_gram69
private theorem box30328_10_gram67_checked : box30328_10_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram67_run box30328_10_gram67_left_eq box30328_10_gram67_right_eq box30328_10_gram68_checked box30328_10_gram69_checked

private def box30328_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram66_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a07120a1b7a07272a0712072a6a073a672a07272507230))).map Grid.toRows)
private def box30328_10_gram70_run0 : Option (Grid 12) := box30328_10_gram70_run0Rows.map Grid.ofRows
private theorem box30328_10_gram70_run0_eq : (box30328_10_gram66_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a07120a1b7a07272a0712072a6a073a672a07272507230)) = box30328_10_gram70_run0 := by decide +kernel

private def box30328_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram70_run0.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7))).map Grid.toRows)
private def box30328_10_gram70_run32 : Option (Grid 12) := box30328_10_gram70_run32Rows.map Grid.ofRows
private theorem box30328_10_gram70_run32_eq : (box30328_10_gram70_run0.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7)) = box30328_10_gram70_run32 := by decide +kernel

private theorem box30328_10_gram70_run : box30328_10_gram66_right.bind (run row30328Orientation.signs 51 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a07120a1b7a07272a0712072a6a073a672a07272507230) = box30328_10_gram70_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a07120a1b7a07272a0712072a6a073a672a07272507230 box30328_10_gram70_run0_eq (box30328_10_gram70_run32_eq)

def box30328_10_gram70 : Tree 12 := .close 51 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a07120a1b7a07272a0712072a6a073a672a07272507230
private theorem box30328_10_gram70_checked : box30328_10_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram70_run (by decide +kernel)

def box30328_10_gram66 : Tree 12 := .split 1 0x2150 0 7 (135756195730783) box30328_10_gram67 box30328_10_gram70
private theorem box30328_10_gram66_checked : box30328_10_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram66_run box30328_10_gram66_left_eq box30328_10_gram66_right_eq box30328_10_gram67_checked box30328_10_gram70_checked

private def box30328_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram65_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_10_gram71_run0 : Option (Grid 12) := box30328_10_gram71_run0Rows.map Grid.ofRows
private theorem box30328_10_gram71_run0_eq : (box30328_10_gram65_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_10_gram71_run0 := by decide +kernel

private theorem box30328_10_gram71_run : box30328_10_gram65_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_10_gram71_run0 :=
  box30328_10_gram71_run0_eq

private def box30328_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram71_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram71_left : Option (Grid 12) := box30328_10_gram71_leftRows.map Grid.ofRows
private theorem box30328_10_gram71_left_eq : splitChild? row30328Orientation.signs box30328_10_gram71_run0 0 0 0 7 (135756195730783) false = box30328_10_gram71_left := by decide +kernel

private def box30328_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram71_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram71_right : Option (Grid 12) := box30328_10_gram71_rightRows.map Grid.ofRows
private theorem box30328_10_gram71_right_eq : splitChild? row30328Orientation.signs box30328_10_gram71_run0 0 0 0 7 (135756195730783) true = box30328_10_gram71_right := by decide +kernel

private def box30328_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram71_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0))).map Grid.toRows)
private def box30328_10_gram72_run0 : Option (Grid 12) := box30328_10_gram72_run0Rows.map Grid.ofRows
private theorem box30328_10_gram72_run0_eq : (box30328_10_gram71_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0)) = box30328_10_gram72_run0 := by decide +kernel

private theorem box30328_10_gram72_run : box30328_10_gram71_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0) = box30328_10_gram72_run0 :=
  box30328_10_gram72_run0_eq

private def box30328_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram72_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram72_left : Option (Grid 12) := box30328_10_gram72_leftRows.map Grid.ofRows
private theorem box30328_10_gram72_left_eq : splitChild? row30328Orientation.signs box30328_10_gram72_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram72_left := by decide +kernel

private def box30328_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram72_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram72_right : Option (Grid 12) := box30328_10_gram72_rightRows.map Grid.ofRows
private theorem box30328_10_gram72_right_eq : splitChild? row30328Orientation.signs box30328_10_gram72_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram72_right := by decide +kernel

private def box30328_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram72_left.bind (run row30328Orientation.signs 32 0x82b68276867587538253725382305320b210321053b731b7b3a571a5b073b3a05320a120321053a7a3723172a072b052b27132707210b0a771a5a1b771a5ba75))).map Grid.toRows)
private def box30328_10_gram73_run0 : Option (Grid 12) := box30328_10_gram73_run0Rows.map Grid.ofRows
private theorem box30328_10_gram73_run0_eq : (box30328_10_gram72_left.bind (run row30328Orientation.signs 32 0x82b68276867587538253725382305320b210321053b731b7b3a571a5b073b3a05320a120321053a7a3723172a072b052b27132707210b0a771a5a1b771a5ba75)) = box30328_10_gram73_run0 := by decide +kernel

private theorem box30328_10_gram73_run : box30328_10_gram72_left.bind (run row30328Orientation.signs 32 0x82b68276867587538253725382305320b210321053b731b7b3a571a5b073b3a05320a120321053a7a3723172a072b052b27132707210b0a771a5a1b771a5ba75) = box30328_10_gram73_run0 :=
  box30328_10_gram73_run0_eq

def box30328_10_gram73 : Tree 12 := .close 32 0x82b68276867587538253725382305320b210321053b731b7b3a571a5b073b3a05320a120321053a7a3723172a072b052b27132707210b0a771a5a1b771a5ba75
private theorem box30328_10_gram73_checked : box30328_10_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram73_run (by decide +kernel)

private def box30328_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram72_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270))).map Grid.toRows)
private def box30328_10_gram74_run0 : Option (Grid 12) := box30328_10_gram74_run0Rows.map Grid.ofRows
private theorem box30328_10_gram74_run0_eq : (box30328_10_gram72_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270)) = box30328_10_gram74_run0 := by decide +kernel

private theorem box30328_10_gram74_run : box30328_10_gram72_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270) = box30328_10_gram74_run0 :=
  box30328_10_gram74_run0_eq

def box30328_10_gram74 : Tree 12 := .close 21 0x537075305320321053b731b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270
private theorem box30328_10_gram74_checked : box30328_10_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram74_run (by decide +kernel)

def box30328_10_gram72 : Tree 12 := .split 16 0x72a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0 5 7 (-139057128377980) box30328_10_gram73 box30328_10_gram74
private theorem box30328_10_gram72_checked : box30328_10_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram72_run box30328_10_gram72_left_eq box30328_10_gram72_right_eq box30328_10_gram73_checked box30328_10_gram74_checked

private def box30328_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram71_right.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372a072607272a03270532053a7b3a5a372a07272a03270532053a7a07272a0a372a07272a03270a07272a0a07272a06372a07272a0a0738073a072327072507230))).map Grid.toRows)
private def box30328_10_gram75_run0 : Option (Grid 12) := box30328_10_gram75_run0Rows.map Grid.ofRows
private theorem box30328_10_gram75_run0_eq : (box30328_10_gram71_right.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372a072607272a03270532053a7b3a5a372a07272a03270532053a7a07272a0a372a07272a03270a07272a0a07272a06372a07272a0a0738073a072327072507230)) = box30328_10_gram75_run0 := by decide +kernel

private def box30328_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram75_run0.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372))).map Grid.toRows)
private def box30328_10_gram75_run32 : Option (Grid 12) := box30328_10_gram75_run32Rows.map Grid.ofRows
private theorem box30328_10_gram75_run32_eq : (box30328_10_gram75_run0.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372)) = box30328_10_gram75_run32 := by decide +kernel

private def box30328_10_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram75_run32.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053))).map Grid.toRows)
private def box30328_10_gram75_run64 : Option (Grid 12) := box30328_10_gram75_run64Rows.map Grid.ofRows
private theorem box30328_10_gram75_run64_eq : (box30328_10_gram75_run32.bind (run row30328Orientation.signs 32 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053)) = box30328_10_gram75_run64 := by decide +kernel

private def box30328_10_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram75_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_10_gram75_run96 : Option (Grid 12) := box30328_10_gram75_run96Rows.map Grid.ofRows
private theorem box30328_10_gram75_run96_eq : (box30328_10_gram75_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_10_gram75_run96 := by decide +kernel

private theorem box30328_10_gram75_run : box30328_10_gram71_right.bind (run row30328Orientation.signs 97 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372a072607272a03270532053a7b3a5a372a07272a03270532053a7a07272a0a372a07272a03270a07272a0a07272a06372a07272a0a0738073a072327072507230) = box30328_10_gram75_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372a072607272a03270532053a7b3a5a372a07272a03270532053a7a07272a0a372a07272a03270a07272a0a07272a06372a07272a0a0738073a072327072507230 box30328_10_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372 box30328_10_gram75_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053 box30328_10_gram75_run64_eq (box30328_10_gram75_run96_eq)))

private def box30328_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram75_run96 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram75_left : Option (Grid 12) := box30328_10_gram75_leftRows.map Grid.ofRows
private theorem box30328_10_gram75_left_eq : splitChild? row30328Orientation.signs box30328_10_gram75_run96 0 0 5 7 (-139057128377980) false = box30328_10_gram75_left := by decide +kernel

private def box30328_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram75_run96 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram75_right : Option (Grid 12) := box30328_10_gram75_rightRows.map Grid.ofRows
private theorem box30328_10_gram75_right_eq : splitChild? row30328Orientation.signs box30328_10_gram75_run96 0 0 5 7 (-139057128377980) true = box30328_10_gram75_right := by decide +kernel

private def box30328_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram75_left.bind (run row30328Orientation.signs 25 0x706363726072763272607620321063b83176b3a571a56385ba75607386536572a372607272a06370327065205320a1206120))).map Grid.toRows)
private def box30328_10_gram76_run0 : Option (Grid 12) := box30328_10_gram76_run0Rows.map Grid.ofRows
private theorem box30328_10_gram76_run0_eq : (box30328_10_gram75_left.bind (run row30328Orientation.signs 25 0x706363726072763272607620321063b83176b3a571a56385ba75607386536572a372607272a06370327065205320a1206120)) = box30328_10_gram76_run0 := by decide +kernel

private theorem box30328_10_gram76_run : box30328_10_gram75_left.bind (run row30328Orientation.signs 25 0x706363726072763272607620321063b83176b3a571a56385ba75607386536572a372607272a06370327065205320a1206120) = box30328_10_gram76_run0 :=
  box30328_10_gram76_run0_eq

def box30328_10_gram76 : Tree 12 := .close 25 0x706363726072763272607620321063b83176b3a571a56385ba75607386536572a372607272a06370327065205320a1206120
private theorem box30328_10_gram76_checked : box30328_10_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram76_run (by decide +kernel)

private def box30328_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram75_right.bind (run row30328Orientation.signs 11 0x6530652063b853b7b3a76587b3a5ba75867587538730))).map Grid.toRows)
private def box30328_10_gram77_run0 : Option (Grid 12) := box30328_10_gram77_run0Rows.map Grid.ofRows
private theorem box30328_10_gram77_run0_eq : (box30328_10_gram75_right.bind (run row30328Orientation.signs 11 0x6530652063b853b7b3a76587b3a5ba75867587538730)) = box30328_10_gram77_run0 := by decide +kernel

private theorem box30328_10_gram77_run : box30328_10_gram75_right.bind (run row30328Orientation.signs 11 0x6530652063b853b7b3a76587b3a5ba75867587538730) = box30328_10_gram77_run0 :=
  box30328_10_gram77_run0_eq

def box30328_10_gram77 : Tree 12 := .close 11 0x6530652063b853b7b3a76587b3a5ba75867587538730
private theorem box30328_10_gram77_checked : box30328_10_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram77_run (by decide +kernel)

def box30328_10_gram75 : Tree 12 := .split 97 0x63b853a76073a372a07260728052b3a072a032708650652063b882b6607380536572a372a0726072b052b3a072a0327086506520b21063b853a7b3a5b07360738053a372a0726072b05272a06370327086505320b21063b853a7b3a5b07380536572a372a0726072b05272a03270865082305320b21053a7b3a5b07380536572a372a072607272a03270532053a7b3a5a372a07272a03270532053a7a07272a0a372a07272a03270a07272a0a07272a06372a07272a0a0738073a072327072507230 5 7 (-139057128377980) box30328_10_gram76 box30328_10_gram77
private theorem box30328_10_gram75_checked : box30328_10_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram75_run box30328_10_gram75_left_eq box30328_10_gram75_right_eq box30328_10_gram76_checked box30328_10_gram77_checked

def box30328_10_gram71 : Tree 12 := .split 2 0x31202150 0 7 (135756195730783) box30328_10_gram72 box30328_10_gram75
private theorem box30328_10_gram71_checked : box30328_10_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram71_run box30328_10_gram71_left_eq box30328_10_gram71_right_eq box30328_10_gram72_checked box30328_10_gram75_checked

def box30328_10_gram65 : Tree 12 := .split 2 0xa1b5ba75 0 5 (89047139133544) box30328_10_gram66 box30328_10_gram71
private theorem box30328_10_gram65_checked : box30328_10_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram65_run box30328_10_gram65_left_eq box30328_10_gram65_right_eq box30328_10_gram66_checked box30328_10_gram71_checked

def box30328_10_gram53 : Tree 12 := .split 0 0x0 5 7 (-161311345794201) box30328_10_gram54 box30328_10_gram65
private theorem box30328_10_gram53_checked : box30328_10_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram53_run box30328_10_gram53_left_eq box30328_10_gram53_right_eq box30328_10_gram54_checked box30328_10_gram65_checked

def box30328_10_gram45 : Tree 12 := .split 1 0x8073 0 5 (65692610834925) box30328_10_gram46 box30328_10_gram53
theorem box30328_10_gram45_checked : box30328_10_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram45_run box30328_10_gram45_left_eq box30328_10_gram45_right_eq box30328_10_gram46_checked box30328_10_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
