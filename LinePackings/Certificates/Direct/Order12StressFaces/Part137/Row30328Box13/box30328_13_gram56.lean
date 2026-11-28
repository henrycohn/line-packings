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
private def box30328_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram55_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_13_gram56_run0 : Option (Grid 12) := box30328_13_gram56_run0Rows.map Grid.ofRows
private theorem box30328_13_gram56_run0_eq : (box30328_13_gram55_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_13_gram56_run0 := by decide +kernel

private theorem box30328_13_gram56_run : box30328_13_gram55_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_13_gram56_run0 :=
  box30328_13_gram56_run0_eq

private def box30328_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram56_run0 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram56_left : Option (Grid 12) := box30328_13_gram56_leftRows.map Grid.ofRows
private theorem box30328_13_gram56_left_eq : splitChild? row30328Orientation.signs box30328_13_gram56_run0 0 0 5 7 (-162498837854569) false = box30328_13_gram56_left := by decide +kernel

private def box30328_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram56_run0 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram56_right : Option (Grid 12) := box30328_13_gram56_rightRows.map Grid.ofRows
private theorem box30328_13_gram56_right_eq : splitChild? row30328Orientation.signs box30328_13_gram56_run0 0 0 5 7 (-162498837854569) true = box30328_13_gram56_right := by decide +kernel

private def box30328_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram56_left.bind (run row30328Orientation.signs 8 0x21505021215050212150ba7550212150))).map Grid.toRows)
private def box30328_13_gram57_run0 : Option (Grid 12) := box30328_13_gram57_run0Rows.map Grid.ofRows
private theorem box30328_13_gram57_run0_eq : (box30328_13_gram56_left.bind (run row30328Orientation.signs 8 0x21505021215050212150ba7550212150)) = box30328_13_gram57_run0 := by decide +kernel

private theorem box30328_13_gram57_run : box30328_13_gram56_left.bind (run row30328Orientation.signs 8 0x21505021215050212150ba7550212150) = box30328_13_gram57_run0 :=
  box30328_13_gram57_run0_eq

private def box30328_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram57_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram57_left : Option (Grid 12) := box30328_13_gram57_leftRows.map Grid.ofRows
private theorem box30328_13_gram57_left_eq : splitChild? row30328Orientation.signs box30328_13_gram57_run0 0 0 0 7 (136710626180799) false = box30328_13_gram57_left := by decide +kernel

private def box30328_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram57_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram57_right : Option (Grid 12) := box30328_13_gram57_rightRows.map Grid.ofRows
private theorem box30328_13_gram57_right_eq : splitChild? row30328Orientation.signs box30328_13_gram57_run0 0 0 0 7 (136710626180799) true = box30328_13_gram57_right := by decide +kernel

private def box30328_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram57_left.bind (run row30328Orientation.signs 23 0x315053203120321053b731b771a5a132b3a032a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250))).map Grid.toRows)
private def box30328_13_gram58_run0 : Option (Grid 12) := box30328_13_gram58_run0Rows.map Grid.ofRows
private theorem box30328_13_gram58_run0_eq : (box30328_13_gram57_left.bind (run row30328Orientation.signs 23 0x315053203120321053b731b771a5a132b3a032a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250)) = box30328_13_gram58_run0 := by decide +kernel

private theorem box30328_13_gram58_run : box30328_13_gram57_left.bind (run row30328Orientation.signs 23 0x315053203120321053b731b771a5a132b3a032a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250) = box30328_13_gram58_run0 :=
  box30328_13_gram58_run0_eq

def box30328_13_gram58 : Tree 12 := .close 23 0x315053203120321053b731b771a5a132b3a032a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250
private theorem box30328_13_gram58_checked : box30328_13_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram58_run (by decide +kernel)

private def box30328_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram57_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_13_gram59_run0 : Option (Grid 12) := box30328_13_gram59_run0Rows.map Grid.ofRows
private theorem box30328_13_gram59_run0_eq : (box30328_13_gram57_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230)) = box30328_13_gram59_run0 := by decide +kernel

private theorem box30328_13_gram59_run : box30328_13_gram57_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230) = box30328_13_gram59_run0 :=
  box30328_13_gram59_run0_eq

def box30328_13_gram59 : Tree 12 := .close 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230
private theorem box30328_13_gram59_checked : box30328_13_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram59_run (by decide +kernel)

def box30328_13_gram57 : Tree 12 := .split 8 0x21505021215050212150ba7550212150 0 7 (136710626180799) box30328_13_gram58 box30328_13_gram59
private theorem box30328_13_gram57_checked : box30328_13_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram57_run box30328_13_gram57_left_eq box30328_13_gram57_right_eq box30328_13_gram58_checked box30328_13_gram59_checked

private def box30328_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram56_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_13_gram60_run0 : Option (Grid 12) := box30328_13_gram60_run0Rows.map Grid.ofRows
private theorem box30328_13_gram60_run0_eq : (box30328_13_gram56_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150)) = box30328_13_gram60_run0 := by decide +kernel

private theorem box30328_13_gram60_run : box30328_13_gram56_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150) = box30328_13_gram60_run0 :=
  box30328_13_gram60_run0_eq

private def box30328_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram60_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram60_left : Option (Grid 12) := box30328_13_gram60_leftRows.map Grid.ofRows
private theorem box30328_13_gram60_left_eq : splitChild? row30328Orientation.signs box30328_13_gram60_run0 0 0 0 7 (136710626180799) false = box30328_13_gram60_left := by decide +kernel

private def box30328_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram60_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram60_right : Option (Grid 12) := box30328_13_gram60_rightRows.map Grid.ofRows
private theorem box30328_13_gram60_right_eq : splitChild? row30328Orientation.signs box30328_13_gram60_run0 0 0 0 7 (136710626180799) true = box30328_13_gram60_right := by decide +kernel

private def box30328_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram60_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_13_gram61_run0 : Option (Grid 12) := box30328_13_gram61_run0Rows.map Grid.ofRows
private theorem box30328_13_gram61_run0_eq : (box30328_13_gram60_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_13_gram61_run0 := by decide +kernel

private theorem box30328_13_gram61_run : box30328_13_gram60_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_13_gram61_run0 :=
  box30328_13_gram61_run0_eq

def box30328_13_gram61 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_13_gram61_checked : box30328_13_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram61_run (by decide +kernel)

private def box30328_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram60_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_13_gram62_run0 : Option (Grid 12) := box30328_13_gram62_run0Rows.map Grid.ofRows
private theorem box30328_13_gram62_run0_eq : (box30328_13_gram60_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_13_gram62_run0 := by decide +kernel

private theorem box30328_13_gram62_run : box30328_13_gram60_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_13_gram62_run0 :=
  box30328_13_gram62_run0_eq

def box30328_13_gram62 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_13_gram62_checked : box30328_13_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram62_run (by decide +kernel)

def box30328_13_gram60 : Tree 12 := .split 12 0x502121505021215050212150502121505021215050212150 0 7 (136710626180799) box30328_13_gram61 box30328_13_gram62
private theorem box30328_13_gram60_checked : box30328_13_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram60_run box30328_13_gram60_left_eq box30328_13_gram60_right_eq box30328_13_gram61_checked box30328_13_gram62_checked

def box30328_13_gram56 : Tree 12 := .split 2 0xa052b051 5 7 (-162498837854569) box30328_13_gram57 box30328_13_gram60
theorem box30328_13_gram56_checked : box30328_13_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram56_run box30328_13_gram56_left_eq box30328_13_gram56_right_eq box30328_13_gram57_checked box30328_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
