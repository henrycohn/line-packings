module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_9_gram45_run0 : Option (Grid 12) := box30328_9_gram45_run0Rows.map Grid.ofRows
private theorem box30328_9_gram45_run0_eq : (box30328_9_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_9_gram45_run0 := by decide +kernel

private theorem box30328_9_gram45_run : box30328_9_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_9_gram45_run0 :=
  box30328_9_gram45_run0_eq

private def box30328_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram45_run0 0 0 5 7 (-116209977433450) false).map Grid.toRows)
private def box30328_9_gram45_left : Option (Grid 12) := box30328_9_gram45_leftRows.map Grid.ofRows
private theorem box30328_9_gram45_left_eq : splitChild? row30328Orientation.signs box30328_9_gram45_run0 0 0 5 7 (-116209977433450) false = box30328_9_gram45_left := by decide +kernel

private def box30328_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram45_run0 0 0 5 7 (-116209977433450) true).map Grid.toRows)
private def box30328_9_gram45_right : Option (Grid 12) := box30328_9_gram45_rightRows.map Grid.ofRows
private theorem box30328_9_gram45_right_eq : splitChild? row30328Orientation.signs box30328_9_gram45_run0 0 0 5 7 (-116209977433450) true = box30328_9_gram45_right := by decide +kernel

private def box30328_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram45_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_9_gram46_run0 : Option (Grid 12) := box30328_9_gram46_run0Rows.map Grid.ofRows
private theorem box30328_9_gram46_run0_eq : (box30328_9_gram45_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_9_gram46_run0 := by decide +kernel

private theorem box30328_9_gram46_run : box30328_9_gram45_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_9_gram46_run0 :=
  box30328_9_gram46_run0_eq

private def box30328_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram46_run0 0 0 0 7 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram46_left : Option (Grid 12) := box30328_9_gram46_leftRows.map Grid.ofRows
private theorem box30328_9_gram46_left_eq : splitChild? row30328Orientation.signs box30328_9_gram46_run0 0 0 0 7 (158837298165003) false = box30328_9_gram46_left := by decide +kernel

private def box30328_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram46_run0 0 0 0 7 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram46_right : Option (Grid 12) := box30328_9_gram46_rightRows.map Grid.ofRows
private theorem box30328_9_gram46_right_eq : splitChild? row30328Orientation.signs box30328_9_gram46_run0 0 0 0 7 (158837298165003) true = box30328_9_gram46_right := by decide +kernel

private def box30328_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram46_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_9_gram47_run0 : Option (Grid 12) := box30328_9_gram47_run0Rows.map Grid.ofRows
private theorem box30328_9_gram47_run0_eq : (box30328_9_gram46_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_9_gram47_run0 := by decide +kernel

private theorem box30328_9_gram47_run : box30328_9_gram46_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_9_gram47_run0 :=
  box30328_9_gram47_run0_eq

private def box30328_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram47_run0 0 0 0 5 (65241769148657) false).map Grid.toRows)
private def box30328_9_gram47_left : Option (Grid 12) := box30328_9_gram47_leftRows.map Grid.ofRows
private theorem box30328_9_gram47_left_eq : splitChild? row30328Orientation.signs box30328_9_gram47_run0 0 0 0 5 (65241769148657) false = box30328_9_gram47_left := by decide +kernel

private def box30328_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram47_run0 0 0 0 5 (65241769148657) true).map Grid.toRows)
private def box30328_9_gram47_right : Option (Grid 12) := box30328_9_gram47_rightRows.map Grid.ofRows
private theorem box30328_9_gram47_right_eq : splitChild? row30328Orientation.signs box30328_9_gram47_run0 0 0 0 5 (65241769148657) true = box30328_9_gram47_right := by decide +kernel

private def box30328_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_9_gram48_run0 : Option (Grid 12) := box30328_9_gram48_run0Rows.map Grid.ofRows
private theorem box30328_9_gram48_run0_eq : (box30328_9_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_9_gram48_run0 := by decide +kernel

private theorem box30328_9_gram48_run : box30328_9_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_9_gram48_run0 :=
  box30328_9_gram48_run0_eq

private def box30328_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram48_run0 0 0 5 7 (-160922520053314) false).map Grid.toRows)
private def box30328_9_gram48_left : Option (Grid 12) := box30328_9_gram48_leftRows.map Grid.ofRows
private theorem box30328_9_gram48_left_eq : splitChild? row30328Orientation.signs box30328_9_gram48_run0 0 0 5 7 (-160922520053314) false = box30328_9_gram48_left := by decide +kernel

private def box30328_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram48_run0 0 0 5 7 (-160922520053314) true).map Grid.toRows)
private def box30328_9_gram48_right : Option (Grid 12) := box30328_9_gram48_rightRows.map Grid.ofRows
private theorem box30328_9_gram48_right_eq : splitChild? row30328Orientation.signs box30328_9_gram48_run0 0 0 5 7 (-160922520053314) true = box30328_9_gram48_right := by decide +kernel

private def box30328_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram48_left.bind (run row30328Orientation.signs 13 0x215050212150502121505021215050212150b2a5ba7550212150))).map Grid.toRows)
private def box30328_9_gram49_run0 : Option (Grid 12) := box30328_9_gram49_run0Rows.map Grid.ofRows
private theorem box30328_9_gram49_run0_eq : (box30328_9_gram48_left.bind (run row30328Orientation.signs 13 0x215050212150502121505021215050212150b2a5ba7550212150)) = box30328_9_gram49_run0 := by decide +kernel

private theorem box30328_9_gram49_run : box30328_9_gram48_left.bind (run row30328Orientation.signs 13 0x215050212150502121505021215050212150b2a5ba7550212150) = box30328_9_gram49_run0 :=
  box30328_9_gram49_run0_eq

private def box30328_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram49_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram49_left : Option (Grid 12) := box30328_9_gram49_leftRows.map Grid.ofRows
private theorem box30328_9_gram49_left_eq : splitChild? row30328Orientation.signs box30328_9_gram49_run0 0 0 0 7 (135438415910916) false = box30328_9_gram49_left := by decide +kernel

private def box30328_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram49_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram49_right : Option (Grid 12) := box30328_9_gram49_rightRows.map Grid.ofRows
private theorem box30328_9_gram49_right_eq : splitChild? row30328Orientation.signs box30328_9_gram49_run0 0 0 0 7 (135438415910916) true = box30328_9_gram49_right := by decide +kernel

private def box30328_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram49_left.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5a132b3a032a071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_9_gram50_run0 : Option (Grid 12) := box30328_9_gram50_run0Rows.map Grid.ofRows
private theorem box30328_9_gram50_run0_eq : (box30328_9_gram49_left.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5a132b3a032a071203120b073b3a2a372a07232707250)) = box30328_9_gram50_run0 := by decide +kernel

private theorem box30328_9_gram50_run : box30328_9_gram49_left.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5a132b3a032a071203120b073b3a2a372a07232707250) = box30328_9_gram50_run0 :=
  box30328_9_gram50_run0_eq

def box30328_9_gram50 : Tree 12 := .close 18 0x315053203120321053b731b771a5a132b3a032a071203120b073b3a2a372a07232707250
private theorem box30328_9_gram50_checked : box30328_9_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram50_run (by decide +kernel)

private def box30328_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram49_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_9_gram51_run0 : Option (Grid 12) := box30328_9_gram51_run0Rows.map Grid.ofRows
private theorem box30328_9_gram51_run0_eq : (box30328_9_gram49_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230)) = box30328_9_gram51_run0 := by decide +kernel

private theorem box30328_9_gram51_run : box30328_9_gram49_right.bind (run row30328Orientation.signs 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230) = box30328_9_gram51_run0 :=
  box30328_9_gram51_run0_eq

def box30328_9_gram51 : Tree 12 := .close 16 0x31505320312053b731b771a5b3a0a1207120b073b3a2a372a072327072507230
private theorem box30328_9_gram51_checked : box30328_9_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram51_run (by decide +kernel)

def box30328_9_gram49 : Tree 12 := .split 13 0x215050212150502121505021215050212150b2a5ba7550212150 0 7 (135438415910916) box30328_9_gram50 box30328_9_gram51
private theorem box30328_9_gram49_checked : box30328_9_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram49_run box30328_9_gram49_left_eq box30328_9_gram49_right_eq box30328_9_gram50_checked box30328_9_gram51_checked

private def box30328_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram48_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box30328_9_gram52_run0 : Option (Grid 12) := box30328_9_gram52_run0Rows.map Grid.ofRows
private theorem box30328_9_gram52_run0_eq : (box30328_9_gram48_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150)) = box30328_9_gram52_run0 := by decide +kernel

private theorem box30328_9_gram52_run : box30328_9_gram48_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150) = box30328_9_gram52_run0 :=
  box30328_9_gram52_run0_eq

private def box30328_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram52_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram52_left : Option (Grid 12) := box30328_9_gram52_leftRows.map Grid.ofRows
private theorem box30328_9_gram52_left_eq : splitChild? row30328Orientation.signs box30328_9_gram52_run0 0 0 0 7 (135438415910916) false = box30328_9_gram52_left := by decide +kernel

private def box30328_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram52_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram52_right : Option (Grid 12) := box30328_9_gram52_rightRows.map Grid.ofRows
private theorem box30328_9_gram52_right_eq : splitChild? row30328Orientation.signs box30328_9_gram52_run0 0 0 0 7 (135438415910916) true = box30328_9_gram52_right := by decide +kernel

private def box30328_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_9_gram53_run0 : Option (Grid 12) := box30328_9_gram53_run0Rows.map Grid.ofRows
private theorem box30328_9_gram53_run0_eq : (box30328_9_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_9_gram53_run0 := by decide +kernel

private theorem box30328_9_gram53_run : box30328_9_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_9_gram53_run0 :=
  box30328_9_gram53_run0_eq

def box30328_9_gram53 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_9_gram53_checked : box30328_9_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram53_run (by decide +kernel)

private def box30328_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_9_gram54_run0 : Option (Grid 12) := box30328_9_gram54_run0Rows.map Grid.ofRows
private theorem box30328_9_gram54_run0_eq : (box30328_9_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_9_gram54_run0 := by decide +kernel

private theorem box30328_9_gram54_run : box30328_9_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_9_gram54_run0 :=
  box30328_9_gram54_run0_eq

def box30328_9_gram54 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_9_gram54_checked : box30328_9_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram54_run (by decide +kernel)

def box30328_9_gram52 : Tree 12 := .split 6 0x502121505021215050212150 0 7 (135438415910916) box30328_9_gram53 box30328_9_gram54
private theorem box30328_9_gram52_checked : box30328_9_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram52_run box30328_9_gram52_left_eq box30328_9_gram52_right_eq box30328_9_gram53_checked box30328_9_gram54_checked

def box30328_9_gram48 : Tree 12 := .split 2 0xa052b051 5 7 (-160922520053314) box30328_9_gram49 box30328_9_gram52
private theorem box30328_9_gram48_checked : box30328_9_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram48_run box30328_9_gram48_left_eq box30328_9_gram48_right_eq box30328_9_gram49_checked box30328_9_gram52_checked

private theorem box30328_9_gram55_run : box30328_9_gram47_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram47_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram47_right

private def box30328_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram47_right 0 0 5 7 (-160922520053314) false).map Grid.toRows)
private def box30328_9_gram55_left : Option (Grid 12) := box30328_9_gram55_leftRows.map Grid.ofRows
private theorem box30328_9_gram55_left_eq : splitChild? row30328Orientation.signs box30328_9_gram47_right 0 0 5 7 (-160922520053314) false = box30328_9_gram55_left := by decide +kernel

private def box30328_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram47_right 0 0 5 7 (-160922520053314) true).map Grid.toRows)
private def box30328_9_gram55_right : Option (Grid 12) := box30328_9_gram55_rightRows.map Grid.ofRows
private theorem box30328_9_gram55_right_eq : splitChild? row30328Orientation.signs box30328_9_gram47_right 0 0 5 7 (-160922520053314) true = box30328_9_gram55_right := by decide +kernel

private def box30328_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram55_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_9_gram56_run0 : Option (Grid 12) := box30328_9_gram56_run0Rows.map Grid.ofRows
private theorem box30328_9_gram56_run0_eq : (box30328_9_gram55_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_9_gram56_run0 := by decide +kernel

private theorem box30328_9_gram56_run : box30328_9_gram55_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_9_gram56_run0 :=
  box30328_9_gram56_run0_eq

private def box30328_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram56_run0 0 0 0 5 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram56_left : Option (Grid 12) := box30328_9_gram56_leftRows.map Grid.ofRows
private theorem box30328_9_gram56_left_eq : splitChild? row30328Orientation.signs box30328_9_gram56_run0 0 0 0 5 (88640651402743) false = box30328_9_gram56_left := by decide +kernel

private def box30328_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram56_run0 0 0 0 5 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram56_right : Option (Grid 12) := box30328_9_gram56_rightRows.map Grid.ofRows
private theorem box30328_9_gram56_right_eq : splitChild? row30328Orientation.signs box30328_9_gram56_run0 0 0 0 5 (88640651402743) true = box30328_9_gram56_right := by decide +kernel

private def box30328_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_9_gram57_run0 : Option (Grid 12) := box30328_9_gram57_run0Rows.map Grid.ofRows
private theorem box30328_9_gram57_run0_eq : (box30328_9_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_9_gram57_run0 := by decide +kernel

private theorem box30328_9_gram57_run : box30328_9_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_9_gram57_run0 :=
  box30328_9_gram57_run0_eq

private def box30328_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram57_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram57_left : Option (Grid 12) := box30328_9_gram57_leftRows.map Grid.ofRows
private theorem box30328_9_gram57_left_eq : splitChild? row30328Orientation.signs box30328_9_gram57_run0 0 0 0 7 (135438415910916) false = box30328_9_gram57_left := by decide +kernel

private def box30328_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram57_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram57_right : Option (Grid 12) := box30328_9_gram57_rightRows.map Grid.ofRows
private theorem box30328_9_gram57_right_eq : splitChild? row30328Orientation.signs box30328_9_gram57_run0 0 0 0 7 (135438415910916) true = box30328_9_gram57_right := by decide +kernel

private theorem box30328_9_gram58_run : box30328_9_gram57_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram57_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram57_left

private def box30328_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram57_left 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram58_left : Option (Grid 12) := box30328_9_gram58_leftRows.map Grid.ofRows
private theorem box30328_9_gram58_left_eq : splitChild? row30328Orientation.signs box30328_9_gram57_left 0 0 5 7 (-183278791363246) false = box30328_9_gram58_left := by decide +kernel

private def box30328_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram57_left 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram58_right : Option (Grid 12) := box30328_9_gram58_rightRows.map Grid.ofRows
private theorem box30328_9_gram58_right_eq : splitChild? row30328Orientation.signs box30328_9_gram57_left 0 0 5 7 (-183278791363246) true = box30328_9_gram58_right := by decide +kernel

private def box30328_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram58_left.bind (run row30328Orientation.signs 32 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b571a5b073b052a1b0b3a086503120b210321031b771a5b0738053b3a26572a372a0726072b052327053207120312053b7b3a772b5a1b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_9_gram59_run0 : Option (Grid 12) := box30328_9_gram59_run0Rows.map Grid.ofRows
private theorem box30328_9_gram59_run0_eq : (box30328_9_gram58_left.bind (run row30328Orientation.signs 32 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b571a5b073b052a1b0b3a086503120b210321031b771a5b0738053b3a26572a372a0726072b052327053207120312053b7b3a772b5a1b5b2a5ba75a37232707250)) = box30328_9_gram59_run0 := by decide +kernel

private def box30328_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram59_run0.bind (run row30328Orientation.signs 18 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b5))).map Grid.toRows)
private def box30328_9_gram59_run32 : Option (Grid 12) := box30328_9_gram59_run32Rows.map Grid.ofRows
private theorem box30328_9_gram59_run32_eq : (box30328_9_gram59_run0.bind (run row30328Orientation.signs 18 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b5)) = box30328_9_gram59_run32 := by decide +kernel

private theorem box30328_9_gram59_run : box30328_9_gram58_left.bind (run row30328Orientation.signs 50 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b571a5b073b052a1b0b3a086503120b210321031b771a5b0738053b3a26572a372a0726072b052327053207120312053b7b3a772b5a1b5b2a5ba75a37232707250) = box30328_9_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b571a5b073b052a1b0b3a086503120b210321031b771a5b0738053b3a26572a372a0726072b052327053207120312053b7b3a772b5a1b5b2a5ba75a37232707250 box30328_9_gram59_run0_eq (box30328_9_gram59_run32_eq)

def box30328_9_gram59 : Tree 12 := .close 50 0x60b880b6b0866085b06580656583865380536372607265b05320321063b853b731b772b571a5b073b052a1b0b3a086503120b210321031b771a5b0738053b3a26572a372a0726072b052327053207120312053b7b3a772b5a1b5b2a5ba75a37232707250
private theorem box30328_9_gram59_checked : box30328_9_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram59_run (by decide +kernel)

private def box30328_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram58_right.bind (run row30328Orientation.signs 32 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072b052b3a0327071203120b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram60_run0 : Option (Grid 12) := box30328_9_gram60_run0Rows.map Grid.ofRows
private theorem box30328_9_gram60_run0_eq : (box30328_9_gram58_right.bind (run row30328Orientation.signs 32 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072b052b3a0327071203120b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_9_gram60_run0 := by decide +kernel

private def box30328_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram60_run0.bind (run row30328Orientation.signs 32 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072))).map Grid.toRows)
private def box30328_9_gram60_run32 : Option (Grid 12) := box30328_9_gram60_run32Rows.map Grid.ofRows
private theorem box30328_9_gram60_run32_eq : (box30328_9_gram60_run0.bind (run row30328Orientation.signs 32 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072)) = box30328_9_gram60_run32 := by decide +kernel

private def box30328_9_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram60_run32.bind (run row30328Orientation.signs 26 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5))).map Grid.toRows)
private def box30328_9_gram60_run64 : Option (Grid 12) := box30328_9_gram60_run64Rows.map Grid.ofRows
private theorem box30328_9_gram60_run64_eq : (box30328_9_gram60_run32.bind (run row30328Orientation.signs 26 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5)) = box30328_9_gram60_run64 := by decide +kernel

private theorem box30328_9_gram60_run : box30328_9_gram58_right.bind (run row30328Orientation.signs 90 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072b052b3a0327071203120b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_9_gram60_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072b052b3a0327071203120b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 box30328_9_gram60_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072 box30328_9_gram60_run32_eq (box30328_9_gram60_run64_eq))

def box30328_9_gram60 : Tree 12 := .close 90 0x85608650853065306520632060b853b780b6b3756583b073607386538053637260725320b310321063b853b731b772b5b3a571a5b073a372b052a1b0b3a0865053207120b210321053b731b772b5b07380536572a372a0726072b052b3a0532071203120b210321053b731b772b5b073a372a072b052b3a0327071203120b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75
private theorem box30328_9_gram60_checked : box30328_9_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram60_run (by decide +kernel)

def box30328_9_gram58 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram59 box30328_9_gram60
private theorem box30328_9_gram58_checked : box30328_9_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram58_run box30328_9_gram58_left_eq box30328_9_gram58_right_eq box30328_9_gram59_checked box30328_9_gram60_checked

private def box30328_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram57_right.bind (run row30328Orientation.signs 32 0x607360727260762063b86073865365b0b3a063706520532063b853b7b0736073a372a0726072b052b3a072a032708650b21063b8b0736572a372a0726072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_9_gram61_run0 : Option (Grid 12) := box30328_9_gram61_run0Rows.map Grid.ofRows
private theorem box30328_9_gram61_run0_eq : (box30328_9_gram57_right.bind (run row30328Orientation.signs 32 0x607360727260762063b86073865365b0b3a063706520532063b853b7b0736073a372a0726072b052b3a072a032708650b21063b8b0736572a372a0726072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_9_gram61_run0 := by decide +kernel

private def box30328_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram61_run0.bind (run row30328Orientation.signs 15 0x607360727260762063b86073865365b0b3a063706520532063b853b7b073))).map Grid.toRows)
private def box30328_9_gram61_run32 : Option (Grid 12) := box30328_9_gram61_run32Rows.map Grid.ofRows
private theorem box30328_9_gram61_run32_eq : (box30328_9_gram61_run0.bind (run row30328Orientation.signs 15 0x607360727260762063b86073865365b0b3a063706520532063b853b7b073)) = box30328_9_gram61_run32 := by decide +kernel

private theorem box30328_9_gram61_run : box30328_9_gram57_right.bind (run row30328Orientation.signs 47 0x607360727260762063b86073865365b0b3a063706520532063b853b7b0736073a372a0726072b052b3a072a032708650b21063b8b0736572a372a0726072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_9_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x607360727260762063b86073865365b0b3a063706520532063b853b7b0736073a372a0726072b052b3a072a032708650b21063b8b0736572a372a0726072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_9_gram61_run0_eq (box30328_9_gram61_run32_eq)

def box30328_9_gram61 : Tree 12 := .close 47 0x607360727260762063b86073865365b0b3a063706520532063b853b7b0736073a372a0726072b052b3a072a032708650b21063b8b0736572a372a0726072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_9_gram61_checked : box30328_9_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram61_run (by decide +kernel)

def box30328_9_gram57 : Tree 12 := .split 2 0xb0522150 0 7 (135438415910916) box30328_9_gram58 box30328_9_gram61
private theorem box30328_9_gram57_checked : box30328_9_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram57_run box30328_9_gram57_left_eq box30328_9_gram57_right_eq box30328_9_gram58_checked box30328_9_gram61_checked

private def box30328_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_9_gram62_run0 : Option (Grid 12) := box30328_9_gram62_run0Rows.map Grid.ofRows
private theorem box30328_9_gram62_run0_eq : (box30328_9_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_9_gram62_run0 := by decide +kernel

private theorem box30328_9_gram62_run : box30328_9_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_9_gram62_run0 :=
  box30328_9_gram62_run0_eq

private def box30328_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram62_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram62_left : Option (Grid 12) := box30328_9_gram62_leftRows.map Grid.ofRows
private theorem box30328_9_gram62_left_eq : splitChild? row30328Orientation.signs box30328_9_gram62_run0 0 0 0 7 (135438415910916) false = box30328_9_gram62_left := by decide +kernel

private def box30328_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram62_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram62_right : Option (Grid 12) := box30328_9_gram62_rightRows.map Grid.ofRows
private theorem box30328_9_gram62_right_eq : splitChild? row30328Orientation.signs box30328_9_gram62_run0 0 0 0 7 (135438415910916) true = box30328_9_gram62_right := by decide +kernel

private def box30328_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram62_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_9_gram63_run0 : Option (Grid 12) := box30328_9_gram63_run0Rows.map Grid.ofRows
private theorem box30328_9_gram63_run0_eq : (box30328_9_gram62_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_9_gram63_run0 := by decide +kernel

private theorem box30328_9_gram63_run : box30328_9_gram62_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_9_gram63_run0 :=
  box30328_9_gram63_run0_eq

private def box30328_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram63_run0 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram63_left : Option (Grid 12) := box30328_9_gram63_leftRows.map Grid.ofRows
private theorem box30328_9_gram63_left_eq : splitChild? row30328Orientation.signs box30328_9_gram63_run0 0 0 5 7 (-183278791363246) false = box30328_9_gram63_left := by decide +kernel

private def box30328_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram63_run0 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram63_right : Option (Grid 12) := box30328_9_gram63_rightRows.map Grid.ofRows
private theorem box30328_9_gram63_right_eq : splitChild? row30328Orientation.signs box30328_9_gram63_run0 0 0 5 7 (-183278791363246) true = box30328_9_gram63_right := by decide +kernel

private def box30328_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram63_left.bind (run row30328Orientation.signs 32 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b531a586538253a372637265b082305320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram64_run0 : Option (Grid 12) := box30328_9_gram64_run0Rows.map Grid.ofRows
private theorem box30328_9_gram64_run0_eq : (box30328_9_gram63_left.bind (run row30328Orientation.signs 32 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b531a586538253a372637265b082305320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_9_gram64_run0 := by decide +kernel

private def box30328_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram64_run0.bind (run row30328Orientation.signs 20 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b5))).map Grid.toRows)
private def box30328_9_gram64_run32 : Option (Grid 12) := box30328_9_gram64_run32Rows.map Grid.ofRows
private theorem box30328_9_gram64_run32_eq : (box30328_9_gram64_run0.bind (run row30328Orientation.signs 20 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b5)) = box30328_9_gram64_run32 := by decide +kernel

private theorem box30328_9_gram64_run : box30328_9_gram63_left.bind (run row30328Orientation.signs 52 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b531a586538253a372637265b082305320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_9_gram64_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b531a586538253a372637265b082305320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_9_gram64_run0_eq (box30328_9_gram64_run32_eq)

def box30328_9_gram64 : Tree 12 := .close 52 0x207672b57685b265658360738763856372637063538263726072873276326532321063b882b672b531a586538253a372637265b082305320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_9_gram64_checked : box30328_9_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram64_run (by decide +kernel)

private def box30328_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram63_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram65_run0 : Option (Grid 12) := box30328_9_gram65_run0Rows.map Grid.ofRows
private theorem box30328_9_gram65_run0_eq : (box30328_9_gram63_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_9_gram65_run0 := by decide +kernel

private def box30328_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram65_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b210))).map Grid.toRows)
private def box30328_9_gram65_run32 : Option (Grid 12) := box30328_9_gram65_run32Rows.map Grid.ofRows
private theorem box30328_9_gram65_run32_eq : (box30328_9_gram65_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b210)) = box30328_9_gram65_run32 := by decide +kernel

private def box30328_9_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram65_run32.bind (run row30328Orientation.signs 20 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a0))).map Grid.toRows)
private def box30328_9_gram65_run64 : Option (Grid 12) := box30328_9_gram65_run64Rows.map Grid.ofRows
private theorem box30328_9_gram65_run64_eq : (box30328_9_gram65_run32.bind (run row30328Orientation.signs 20 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a0)) = box30328_9_gram65_run64 := by decide +kernel

private theorem box30328_9_gram65_run : box30328_9_gram63_right.bind (run row30328Orientation.signs 84 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_9_gram65_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_9_gram65_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b210 box30328_9_gram65_run32_eq (box30328_9_gram65_run64_eq))

def box30328_9_gram65 : Tree 12 := .close 84 0x327676b572b56385b265658372638653637265325320321063b853b772b531a5a3726372a1b0b3a086505320b210321053b731b772b571a5b07380536572a372a0726072a1b0b3a05320b210321053b731b772b571a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_9_gram65_checked : box30328_9_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram65_run (by decide +kernel)

def box30328_9_gram63 : Tree 12 := .split 1 0x7120 5 7 (-183278791363246) box30328_9_gram64 box30328_9_gram65
private theorem box30328_9_gram63_checked : box30328_9_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram63_run box30328_9_gram63_left_eq box30328_9_gram63_right_eq box30328_9_gram64_checked box30328_9_gram65_checked

private def box30328_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram62_right.bind (run row30328Orientation.signs 32 0x7063637260727260763063b86073b3a08650652063b8b0736073a072b0526052b3a08650b21063b8b0736572b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_9_gram66_run0 : Option (Grid 12) := box30328_9_gram66_run0Rows.map Grid.ofRows
private theorem box30328_9_gram66_run0_eq : (box30328_9_gram62_right.bind (run row30328Orientation.signs 32 0x7063637260727260763063b86073b3a08650652063b8b0736073a072b0526052b3a08650b21063b8b0736572b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_9_gram66_run0 := by decide +kernel

private def box30328_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram66_run0.bind (run row30328Orientation.signs 7 0x7063637260727260763063b86073))).map Grid.toRows)
private def box30328_9_gram66_run32 : Option (Grid 12) := box30328_9_gram66_run32Rows.map Grid.ofRows
private theorem box30328_9_gram66_run32_eq : (box30328_9_gram66_run0.bind (run row30328Orientation.signs 7 0x7063637260727260763063b86073)) = box30328_9_gram66_run32 := by decide +kernel

private theorem box30328_9_gram66_run : box30328_9_gram62_right.bind (run row30328Orientation.signs 39 0x7063637260727260763063b86073b3a08650652063b8b0736073a072b0526052b3a08650b21063b8b0736572b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_9_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7063637260727260763063b86073b3a08650652063b8b0736073a072b0526052b3a08650b21063b8b0736572b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_9_gram66_run0_eq (box30328_9_gram66_run32_eq)

def box30328_9_gram66 : Tree 12 := .close 39 0x7063637260727260763063b86073b3a08650652063b8b0736073a072b0526052b3a08650b21063b8b0736572b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_9_gram66_checked : box30328_9_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram66_run (by decide +kernel)

def box30328_9_gram62 : Tree 12 := .split 3 0x3120b0522150 0 7 (135438415910916) box30328_9_gram63 box30328_9_gram66
private theorem box30328_9_gram62_checked : box30328_9_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram62_run box30328_9_gram62_left_eq box30328_9_gram62_right_eq box30328_9_gram63_checked box30328_9_gram66_checked

def box30328_9_gram56 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (88640651402743) box30328_9_gram57 box30328_9_gram62
private theorem box30328_9_gram56_checked : box30328_9_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram56_run box30328_9_gram56_left_eq box30328_9_gram56_right_eq box30328_9_gram57_checked box30328_9_gram62_checked

private def box30328_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_9_gram67_run0 : Option (Grid 12) := box30328_9_gram67_run0Rows.map Grid.ofRows
private theorem box30328_9_gram67_run0_eq : (box30328_9_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_9_gram67_run0 := by decide +kernel

private theorem box30328_9_gram67_run : box30328_9_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_9_gram67_run0 :=
  box30328_9_gram67_run0_eq

private def box30328_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram67_run0 0 0 0 5 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram67_left : Option (Grid 12) := box30328_9_gram67_leftRows.map Grid.ofRows
private theorem box30328_9_gram67_left_eq : splitChild? row30328Orientation.signs box30328_9_gram67_run0 0 0 0 5 (88640651402743) false = box30328_9_gram67_left := by decide +kernel

private def box30328_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram67_run0 0 0 0 5 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram67_right : Option (Grid 12) := box30328_9_gram67_rightRows.map Grid.ofRows
private theorem box30328_9_gram67_right_eq : splitChild? row30328Orientation.signs box30328_9_gram67_run0 0 0 0 5 (88640651402743) true = box30328_9_gram67_right := by decide +kernel

private def box30328_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram67_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_9_gram68_run0 : Option (Grid 12) := box30328_9_gram68_run0Rows.map Grid.ofRows
private theorem box30328_9_gram68_run0_eq : (box30328_9_gram67_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_9_gram68_run0 := by decide +kernel

private theorem box30328_9_gram68_run : box30328_9_gram67_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_9_gram68_run0 :=
  box30328_9_gram68_run0_eq

private def box30328_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram68_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram68_left : Option (Grid 12) := box30328_9_gram68_leftRows.map Grid.ofRows
private theorem box30328_9_gram68_left_eq : splitChild? row30328Orientation.signs box30328_9_gram68_run0 0 0 0 7 (135438415910916) false = box30328_9_gram68_left := by decide +kernel

private def box30328_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram68_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram68_right : Option (Grid 12) := box30328_9_gram68_rightRows.map Grid.ofRows
private theorem box30328_9_gram68_right_eq : splitChild? row30328Orientation.signs box30328_9_gram68_run0 0 0 0 7 (135438415910916) true = box30328_9_gram68_right := by decide +kernel

private def box30328_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram68_left.bind (run row30328Orientation.signs 32 0xa072a05172a03270a1b7a072a05172a07120a1b7a072a05172a07120a1b753a771a5a372a072a05172a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a071a5a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_9_gram69_run0 : Option (Grid 12) := box30328_9_gram69_run0Rows.map Grid.ofRows
private theorem box30328_9_gram69_run0_eq : (box30328_9_gram68_left.bind (run row30328Orientation.signs 32 0xa072a05172a03270a1b7a072a05172a07120a1b7a072a05172a07120a1b753a771a5a372a072a05172a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a071a5a07272a0a07272a0a072)) = box30328_9_gram69_run0 := by decide +kernel

private def box30328_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram69_run0.bind (run row30328Orientation.signs 8 0xa072a05172a03270a1b7a072a05172a0))).map Grid.toRows)
private def box30328_9_gram69_run32 : Option (Grid 12) := box30328_9_gram69_run32Rows.map Grid.ofRows
private theorem box30328_9_gram69_run32_eq : (box30328_9_gram69_run0.bind (run row30328Orientation.signs 8 0xa072a05172a03270a1b7a072a05172a0)) = box30328_9_gram69_run32 := by decide +kernel

private theorem box30328_9_gram69_run : box30328_9_gram68_left.bind (run row30328Orientation.signs 40 0xa072a05172a03270a1b7a072a05172a07120a1b7a072a05172a07120a1b753a771a5a372a072a05172a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a071a5a07272a0a07272a0a072) = box30328_9_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa072a05172a03270a1b7a072a05172a07120a1b7a072a05172a07120a1b753a771a5a372a072a05172a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a071a5a07272a0a07272a0a072 box30328_9_gram69_run0_eq (box30328_9_gram69_run32_eq)

private def box30328_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram69_run32 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram69_left : Option (Grid 12) := box30328_9_gram69_leftRows.map Grid.ofRows
private theorem box30328_9_gram69_left_eq : splitChild? row30328Orientation.signs box30328_9_gram69_run32 0 0 5 7 (-138566248743382) false = box30328_9_gram69_left := by decide +kernel

private def box30328_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram69_run32 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram69_right : Option (Grid 12) := box30328_9_gram69_rightRows.map Grid.ofRows
private theorem box30328_9_gram69_right_eq : splitChild? row30328Orientation.signs box30328_9_gram69_run32 0 0 5 7 (-138566248743382) true = box30328_9_gram69_right := by decide +kernel

private def box30328_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram69_left.bind (run row30328Orientation.signs 15 0x537075305320321053b731b7b3a571a5ba75a37272a03270532071203120))).map Grid.toRows)
private def box30328_9_gram70_run0 : Option (Grid 12) := box30328_9_gram70_run0Rows.map Grid.ofRows
private theorem box30328_9_gram70_run0_eq : (box30328_9_gram69_left.bind (run row30328Orientation.signs 15 0x537075305320321053b731b7b3a571a5ba75a37272a03270532071203120)) = box30328_9_gram70_run0 := by decide +kernel

private theorem box30328_9_gram70_run : box30328_9_gram69_left.bind (run row30328Orientation.signs 15 0x537075305320321053b731b7b3a571a5ba75a37272a03270532071203120) = box30328_9_gram70_run0 :=
  box30328_9_gram70_run0_eq

def box30328_9_gram70 : Tree 12 := .close 15 0x537075305320321053b731b7b3a571a5ba75a37272a03270532071203120
private theorem box30328_9_gram70_checked : box30328_9_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram70_run (by decide +kernel)

private def box30328_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram69_right.bind (run row30328Orientation.signs 3 0x705353705320))).map Grid.toRows)
private def box30328_9_gram71_run0 : Option (Grid 12) := box30328_9_gram71_run0Rows.map Grid.ofRows
private theorem box30328_9_gram71_run0_eq : (box30328_9_gram69_right.bind (run row30328Orientation.signs 3 0x705353705320)) = box30328_9_gram71_run0 := by decide +kernel

private theorem box30328_9_gram71_run : box30328_9_gram69_right.bind (run row30328Orientation.signs 3 0x705353705320) = box30328_9_gram71_run0 :=
  box30328_9_gram71_run0_eq

def box30328_9_gram71 : Tree 12 := .close 3 0x705353705320
private theorem box30328_9_gram71_checked : box30328_9_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram71_run (by decide +kernel)

def box30328_9_gram69 : Tree 12 := .split 40 0xa072a05172a03270a1b7a072a05172a07120a1b7a072a05172a07120a1b753a771a5a372a072a05172a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a071a5a07272a0a07272a0a072 5 7 (-138566248743382) box30328_9_gram70 box30328_9_gram71
private theorem box30328_9_gram69_checked : box30328_9_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram69_run box30328_9_gram69_left_eq box30328_9_gram69_right_eq box30328_9_gram70_checked box30328_9_gram71_checked

private def box30328_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram68_right.bind (run row30328Orientation.signs 32 0x503153703150753053203120321053b731b7b3a571a55320a120321031b753a7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a07120a07372507230))).map Grid.toRows)
private def box30328_9_gram72_run0 : Option (Grid 12) := box30328_9_gram72_run0Rows.map Grid.ofRows
private theorem box30328_9_gram72_run0_eq : (box30328_9_gram68_right.bind (run row30328Orientation.signs 32 0x503153703150753053203120321053b731b7b3a571a55320a120321031b753a7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a07120a07372507230)) = box30328_9_gram72_run0 := by decide +kernel

private def box30328_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram72_run0.bind (run row30328Orientation.signs 12 0x503153703150753053203120321053b731b7b3a571a55320))).map Grid.toRows)
private def box30328_9_gram72_run32 : Option (Grid 12) := box30328_9_gram72_run32Rows.map Grid.ofRows
private theorem box30328_9_gram72_run32_eq : (box30328_9_gram72_run0.bind (run row30328Orientation.signs 12 0x503153703150753053203120321053b731b7b3a571a55320)) = box30328_9_gram72_run32 := by decide +kernel

private theorem box30328_9_gram72_run : box30328_9_gram68_right.bind (run row30328Orientation.signs 44 0x503153703150753053203120321053b731b7b3a571a55320a120321031b753a7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a07120a07372507230) = box30328_9_gram72_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x503153703150753053203120321053b731b7b3a571a55320a120321031b753a7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a07120a07372507230 box30328_9_gram72_run0_eq (box30328_9_gram72_run32_eq)

def box30328_9_gram72 : Tree 12 := .close 44 0x503153703150753053203120321053b731b7b3a571a55320a120321031b753a7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a07120a07372507230
private theorem box30328_9_gram72_checked : box30328_9_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram72_run (by decide +kernel)

def box30328_9_gram68 : Tree 12 := .split 1 0x2150 0 7 (135438415910916) box30328_9_gram69 box30328_9_gram72
private theorem box30328_9_gram68_checked : box30328_9_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram68_run box30328_9_gram68_left_eq box30328_9_gram68_right_eq box30328_9_gram69_checked box30328_9_gram72_checked

private def box30328_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram67_right.bind (run row30328Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30328_9_gram73_run0 : Option (Grid 12) := box30328_9_gram73_run0Rows.map Grid.ofRows
private theorem box30328_9_gram73_run0_eq : (box30328_9_gram67_right.bind (run row30328Orientation.signs 3 0x312032102150)) = box30328_9_gram73_run0 := by decide +kernel

private theorem box30328_9_gram73_run : box30328_9_gram67_right.bind (run row30328Orientation.signs 3 0x312032102150) = box30328_9_gram73_run0 :=
  box30328_9_gram73_run0_eq

private def box30328_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram73_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram73_left : Option (Grid 12) := box30328_9_gram73_leftRows.map Grid.ofRows
private theorem box30328_9_gram73_left_eq : splitChild? row30328Orientation.signs box30328_9_gram73_run0 0 0 0 7 (135438415910916) false = box30328_9_gram73_left := by decide +kernel

private def box30328_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram73_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram73_right : Option (Grid 12) := box30328_9_gram73_rightRows.map Grid.ofRows
private theorem box30328_9_gram73_right_eq : splitChild? row30328Orientation.signs box30328_9_gram73_run0 0 0 0 7 (135438415910916) true = box30328_9_gram73_right := by decide +kernel

private def box30328_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram73_left.bind (run row30328Orientation.signs 28 0x53a772a03270a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0))).map Grid.toRows)
private def box30328_9_gram74_run0 : Option (Grid 12) := box30328_9_gram74_run0Rows.map Grid.ofRows
private theorem box30328_9_gram74_run0_eq : (box30328_9_gram73_left.bind (run row30328Orientation.signs 28 0x53a772a03270a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0)) = box30328_9_gram74_run0 := by decide +kernel

private theorem box30328_9_gram74_run : box30328_9_gram73_left.bind (run row30328Orientation.signs 28 0x53a772a03270a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0) = box30328_9_gram74_run0 :=
  box30328_9_gram74_run0_eq

private def box30328_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram74_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram74_left : Option (Grid 12) := box30328_9_gram74_leftRows.map Grid.ofRows
private theorem box30328_9_gram74_left_eq : splitChild? row30328Orientation.signs box30328_9_gram74_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram74_left := by decide +kernel

private def box30328_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram74_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram74_right : Option (Grid 12) := box30328_9_gram74_rightRows.map Grid.ofRows
private theorem box30328_9_gram74_right_eq : splitChild? row30328Orientation.signs box30328_9_gram74_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram74_right := by decide +kernel

private def box30328_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram74_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a175a3727130531031723270721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_9_gram75_run0 : Option (Grid 12) := box30328_9_gram75_run0Rows.map Grid.ofRows
private theorem box30328_9_gram75_run0_eq : (box30328_9_gram74_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a175a3727130531031723270721071a5a1b771a5ba75)) = box30328_9_gram75_run0 := by decide +kernel

private theorem box30328_9_gram75_run : box30328_9_gram74_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a175a3727130531031723270721071a5a1b771a5ba75) = box30328_9_gram75_run0 :=
  box30328_9_gram75_run0_eq

def box30328_9_gram75 : Tree 12 := .close 20 0x705353705320321053b731b7b3a5b1a571a5a175a3727130531031723270721071a5a1b771a5ba75
private theorem box30328_9_gram75_checked : box30328_9_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram75_run (by decide +kernel)

private def box30328_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram74_right.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a571a5a175a372325053207210321053b7a1b731b7b3a7b3a571a5ba75a37232705320))).map Grid.toRows)
private def box30328_9_gram76_run0 : Option (Grid 12) := box30328_9_gram76_run0Rows.map Grid.ofRows
private theorem box30328_9_gram76_run0_eq : (box30328_9_gram74_right.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a571a5a175a372325053207210321053b7a1b731b7b3a7b3a571a5ba75a37232705320)) = box30328_9_gram76_run0 := by decide +kernel

private theorem box30328_9_gram76_run : box30328_9_gram74_right.bind (run row30328Orientation.signs 23 0x5320321053b731b7b3a5b1a571a5a175a372325053207210321053b7a1b731b7b3a7b3a571a5ba75a37232705320) = box30328_9_gram76_run0 :=
  box30328_9_gram76_run0_eq

def box30328_9_gram76 : Tree 12 := .close 23 0x5320321053b731b7b3a5b1a571a5a175a372325053207210321053b7a1b731b7b3a7b3a571a5ba75a37232705320
private theorem box30328_9_gram76_checked : box30328_9_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram76_run (by decide +kernel)

def box30328_9_gram74 : Tree 12 := .split 28 0x53a772a03270a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0 5 7 (-138566248743382) box30328_9_gram75 box30328_9_gram76
private theorem box30328_9_gram74_checked : box30328_9_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram74_run box30328_9_gram74_left_eq box30328_9_gram74_right_eq box30328_9_gram75_checked box30328_9_gram76_checked

private def box30328_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram73_right.bind (run row30328Orientation.signs 32 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a03270865082305320b3a580536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a06372a07272a03270a0738073a07272507230))).map Grid.toRows)
private def box30328_9_gram77_run0 : Option (Grid 12) := box30328_9_gram77_run0Rows.map Grid.ofRows
private theorem box30328_9_gram77_run0_eq : (box30328_9_gram73_right.bind (run row30328Orientation.signs 32 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a03270865082305320b3a580536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a06372a07272a03270a0738073a07272507230)) = box30328_9_gram77_run0 := by decide +kernel

private def box30328_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram77_run0.bind (run row30328Orientation.signs 32 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a0))).map Grid.toRows)
private def box30328_9_gram77_run32 : Option (Grid 12) := box30328_9_gram77_run32Rows.map Grid.ofRows
private theorem box30328_9_gram77_run32_eq : (box30328_9_gram77_run0.bind (run row30328Orientation.signs 32 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a0)) = box30328_9_gram77_run32 := by decide +kernel

private def box30328_9_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram77_run32.bind (run row30328Orientation.signs 14 0x53865376768563858675876565838763637232707260873076206520))).map Grid.toRows)
private def box30328_9_gram77_run64 : Option (Grid 12) := box30328_9_gram77_run64Rows.map Grid.ofRows
private theorem box30328_9_gram77_run64_eq : (box30328_9_gram77_run32.bind (run row30328Orientation.signs 14 0x53865376768563858675876565838763637232707260873076206520)) = box30328_9_gram77_run64 := by decide +kernel

private theorem box30328_9_gram77_run : box30328_9_gram73_right.bind (run row30328Orientation.signs 78 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a03270865082305320b3a580536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a06372a07272a03270a0738073a07272507230) = box30328_9_gram77_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a03270865082305320b3a580536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a06372a07272a03270a0738073a07272507230 box30328_9_gram77_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a0 box30328_9_gram77_run32_eq (box30328_9_gram77_run64_eq))

def box30328_9_gram77 : Tree 12 := .close 78 0x53865376768563858675876565838763637232707260873076206520532063b853a760738052b3a063b882b6b052327086506520b210b3a5b07360738053a3726072b05272a0637032705320b21063b853a7b3a5b073a372a07272a03270865082305320b3a580536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a06372a07272a03270a0738073a07272507230
private theorem box30328_9_gram77_checked : box30328_9_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram77_run (by decide +kernel)

def box30328_9_gram73 : Tree 12 := .split 3 0x312032102150 0 7 (135438415910916) box30328_9_gram74 box30328_9_gram77
private theorem box30328_9_gram73_checked : box30328_9_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram73_run box30328_9_gram73_left_eq box30328_9_gram73_right_eq box30328_9_gram74_checked box30328_9_gram77_checked

def box30328_9_gram67 : Tree 12 := .split 2 0xa1b5ba75 0 5 (88640651402743) box30328_9_gram68 box30328_9_gram73
private theorem box30328_9_gram67_checked : box30328_9_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram67_run box30328_9_gram67_left_eq box30328_9_gram67_right_eq box30328_9_gram68_checked box30328_9_gram73_checked

def box30328_9_gram55 : Tree 12 := .split 0 0x0 5 7 (-160922520053314) box30328_9_gram56 box30328_9_gram67
private theorem box30328_9_gram55_checked : box30328_9_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram55_run box30328_9_gram55_left_eq box30328_9_gram55_right_eq box30328_9_gram56_checked box30328_9_gram67_checked

def box30328_9_gram47 : Tree 12 := .split 1 0x8073 0 5 (65241769148657) box30328_9_gram48 box30328_9_gram55
private theorem box30328_9_gram47_checked : box30328_9_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram47_run box30328_9_gram47_left_eq box30328_9_gram47_right_eq box30328_9_gram48_checked box30328_9_gram55_checked

private def box30328_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram46_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_9_gram78_run0 : Option (Grid 12) := box30328_9_gram78_run0Rows.map Grid.ofRows
private theorem box30328_9_gram78_run0_eq : (box30328_9_gram46_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230)) = box30328_9_gram78_run0 := by decide +kernel

private theorem box30328_9_gram78_run : box30328_9_gram46_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230) = box30328_9_gram78_run0 :=
  box30328_9_gram78_run0_eq

def box30328_9_gram78 : Tree 12 := .close 11 0xa27332707230a32032a7a073a372327072a6a6727230
private theorem box30328_9_gram78_checked : box30328_9_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram78_run (by decide +kernel)

def box30328_9_gram46 : Tree 12 := .split 1 0x72a5 0 7 (158837298165003) box30328_9_gram47 box30328_9_gram78
private theorem box30328_9_gram46_checked : box30328_9_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram46_run box30328_9_gram46_left_eq box30328_9_gram46_right_eq box30328_9_gram47_checked box30328_9_gram78_checked

private def box30328_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram45_right.bind (run row30328Orientation.signs 6 0x72a68073a6b775a687b5ba75))).map Grid.toRows)
private def box30328_9_gram79_run0 : Option (Grid 12) := box30328_9_gram79_run0Rows.map Grid.ofRows
private theorem box30328_9_gram79_run0_eq : (box30328_9_gram45_right.bind (run row30328Orientation.signs 6 0x72a68073a6b775a687b5ba75)) = box30328_9_gram79_run0 := by decide +kernel

private theorem box30328_9_gram79_run : box30328_9_gram45_right.bind (run row30328Orientation.signs 6 0x72a68073a6b775a687b5ba75) = box30328_9_gram79_run0 :=
  box30328_9_gram79_run0_eq

private def box30328_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram79_run0 0 0 0 7 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram79_left : Option (Grid 12) := box30328_9_gram79_leftRows.map Grid.ofRows
private theorem box30328_9_gram79_left_eq : splitChild? row30328Orientation.signs box30328_9_gram79_run0 0 0 0 7 (158837298165003) false = box30328_9_gram79_left := by decide +kernel

private def box30328_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram79_run0 0 0 0 7 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram79_right : Option (Grid 12) := box30328_9_gram79_rightRows.map Grid.ofRows
private theorem box30328_9_gram79_right_eq : splitChild? row30328Orientation.signs box30328_9_gram79_run0 0 0 0 7 (158837298165003) true = box30328_9_gram79_right := by decide +kernel

private def box30328_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram79_left.bind (run row30328Orientation.signs 11 0x85735320321053b7b3a7ba7575803180875080738750))).map Grid.toRows)
private def box30328_9_gram80_run0 : Option (Grid 12) := box30328_9_gram80_run0Rows.map Grid.ofRows
private theorem box30328_9_gram80_run0_eq : (box30328_9_gram79_left.bind (run row30328Orientation.signs 11 0x85735320321053b7b3a7ba7575803180875080738750)) = box30328_9_gram80_run0 := by decide +kernel

private theorem box30328_9_gram80_run : box30328_9_gram79_left.bind (run row30328Orientation.signs 11 0x85735320321053b7b3a7ba7575803180875080738750) = box30328_9_gram80_run0 :=
  box30328_9_gram80_run0_eq

def box30328_9_gram80 : Tree 12 := .close 11 0x85735320321053b7b3a7ba7575803180875080738750
private theorem box30328_9_gram80_checked : box30328_9_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram80_run (by decide +kernel)

private def box30328_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram79_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230))).map Grid.toRows)
private def box30328_9_gram81_run0 : Option (Grid 12) := box30328_9_gram81_run0Rows.map Grid.ofRows
private theorem box30328_9_gram81_run0_eq : (box30328_9_gram79_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230)) = box30328_9_gram81_run0 := by decide +kernel

private theorem box30328_9_gram81_run : box30328_9_gram79_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230) = box30328_9_gram81_run0 :=
  box30328_9_gram81_run0_eq

def box30328_9_gram81 : Tree 12 := .close 11 0xa27332707230a32032a7a073a37272a6a67232707230
private theorem box30328_9_gram81_checked : box30328_9_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram81_run (by decide +kernel)

def box30328_9_gram79 : Tree 12 := .split 6 0x72a68073a6b775a687b5ba75 0 7 (158837298165003) box30328_9_gram80 box30328_9_gram81
private theorem box30328_9_gram79_checked : box30328_9_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram79_run box30328_9_gram79_left_eq box30328_9_gram79_right_eq box30328_9_gram80_checked box30328_9_gram81_checked

def box30328_9_gram45 : Tree 12 := .split 2 0xa0737230 5 7 (-116209977433450) box30328_9_gram46 box30328_9_gram79
theorem box30328_9_gram45_checked : box30328_9_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram45_run box30328_9_gram45_left_eq box30328_9_gram45_right_eq box30328_9_gram46_checked box30328_9_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
