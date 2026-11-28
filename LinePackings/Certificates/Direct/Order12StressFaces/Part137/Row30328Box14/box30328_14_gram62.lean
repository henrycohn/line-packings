module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram61_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_14_gram62_run0 : Option (Grid 12) := box30328_14_gram62_run0Rows.map Grid.ofRows
private theorem box30328_14_gram62_run0_eq : (box30328_14_gram61_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_14_gram62_run0 := by decide +kernel

private theorem box30328_14_gram62_run : box30328_14_gram61_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_14_gram62_run0 :=
  box30328_14_gram62_run0_eq

private def box30328_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram62_run0 0 0 5 7 (-162901746980322) false).map Grid.toRows)
private def box30328_14_gram62_left : Option (Grid 12) := box30328_14_gram62_leftRows.map Grid.ofRows
private theorem box30328_14_gram62_left_eq : splitChild? row30328Orientation.signs box30328_14_gram62_run0 0 0 5 7 (-162901746980322) false = box30328_14_gram62_left := by decide +kernel

private def box30328_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram62_run0 0 0 5 7 (-162901746980322) true).map Grid.toRows)
private def box30328_14_gram62_right : Option (Grid 12) := box30328_14_gram62_rightRows.map Grid.ofRows
private theorem box30328_14_gram62_right_eq : splitChild? row30328Orientation.signs box30328_14_gram62_run0 0 0 5 7 (-162901746980322) true = box30328_14_gram62_right := by decide +kernel

private def box30328_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram62_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150))).map Grid.toRows)
private def box30328_14_gram63_run0 : Option (Grid 12) := box30328_14_gram63_run0Rows.map Grid.ofRows
private theorem box30328_14_gram63_run0_eq : (box30328_14_gram62_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150)) = box30328_14_gram63_run0 := by decide +kernel

private theorem box30328_14_gram63_run : box30328_14_gram62_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150) = box30328_14_gram63_run0 :=
  box30328_14_gram63_run0_eq

private def box30328_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram63_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram63_left : Option (Grid 12) := box30328_14_gram63_leftRows.map Grid.ofRows
private theorem box30328_14_gram63_left_eq : splitChild? row30328Orientation.signs box30328_14_gram63_run0 0 0 0 7 (137029133327610) false = box30328_14_gram63_left := by decide +kernel

private def box30328_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram63_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram63_right : Option (Grid 12) := box30328_14_gram63_rightRows.map Grid.ofRows
private theorem box30328_14_gram63_right_eq : splitChild? row30328Orientation.signs box30328_14_gram63_run0 0 0 0 7 (137029133327610) true = box30328_14_gram63_right := by decide +kernel

private def box30328_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram63_left.bind (run row30328Orientation.signs 22 0x315053203120321053b731b771a5a132b3a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250))).map Grid.toRows)
private def box30328_14_gram64_run0 : Option (Grid 12) := box30328_14_gram64_run0Rows.map Grid.ofRows
private theorem box30328_14_gram64_run0_eq : (box30328_14_gram63_left.bind (run row30328Orientation.signs 22 0x315053203120321053b731b771a5a132b3a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250)) = box30328_14_gram64_run0 := by decide +kernel

private theorem box30328_14_gram64_run : box30328_14_gram63_left.bind (run row30328Orientation.signs 22 0x315053203120321053b731b771a5a132b3a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250) = box30328_14_gram64_run0 :=
  box30328_14_gram64_run0_eq

def box30328_14_gram64 : Tree 12 := .close 22 0x315053203120321053b731b771a5a132b3a0ba5071203120b073a372a07272a032a0b3a7a372a07232707250
private theorem box30328_14_gram64_checked : box30328_14_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram64_run (by decide +kernel)

private def box30328_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram63_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_14_gram65_run0 : Option (Grid 12) := box30328_14_gram65_run0Rows.map Grid.ofRows
private theorem box30328_14_gram65_run0_eq : (box30328_14_gram63_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230)) = box30328_14_gram65_run0 := by decide +kernel

private theorem box30328_14_gram65_run : box30328_14_gram63_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230) = box30328_14_gram65_run0 :=
  box30328_14_gram65_run0_eq

def box30328_14_gram65 : Tree 12 := .close 19 0x315053203120321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230
private theorem box30328_14_gram65_checked : box30328_14_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram65_run (by decide +kernel)

def box30328_14_gram63 : Tree 12 := .split 11 0x50212150502121505021215050212150ba7550212150 0 7 (137029133327610) box30328_14_gram64 box30328_14_gram65
private theorem box30328_14_gram63_checked : box30328_14_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram63_run box30328_14_gram63_left_eq box30328_14_gram63_right_eq box30328_14_gram64_checked box30328_14_gram65_checked

private def box30328_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram62_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_14_gram66_run0 : Option (Grid 12) := box30328_14_gram66_run0Rows.map Grid.ofRows
private theorem box30328_14_gram66_run0_eq : (box30328_14_gram62_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150)) = box30328_14_gram66_run0 := by decide +kernel

private theorem box30328_14_gram66_run : box30328_14_gram62_right.bind (run row30328Orientation.signs 12 0x502121505021215050212150502121505021215050212150) = box30328_14_gram66_run0 :=
  box30328_14_gram66_run0_eq

private def box30328_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram66_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram66_left : Option (Grid 12) := box30328_14_gram66_leftRows.map Grid.ofRows
private theorem box30328_14_gram66_left_eq : splitChild? row30328Orientation.signs box30328_14_gram66_run0 0 0 0 7 (137029133327610) false = box30328_14_gram66_left := by decide +kernel

private def box30328_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram66_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram66_right : Option (Grid 12) := box30328_14_gram66_rightRows.map Grid.ofRows
private theorem box30328_14_gram66_right_eq : splitChild? row30328Orientation.signs box30328_14_gram66_run0 0 0 0 7 (137029133327610) true = box30328_14_gram66_right := by decide +kernel

private def box30328_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram66_left.bind (run row30328Orientation.signs 8 0x507370535370532053a7a37232707250))).map Grid.toRows)
private def box30328_14_gram67_run0 : Option (Grid 12) := box30328_14_gram67_run0Rows.map Grid.ofRows
private theorem box30328_14_gram67_run0_eq : (box30328_14_gram66_left.bind (run row30328Orientation.signs 8 0x507370535370532053a7a37232707250)) = box30328_14_gram67_run0 := by decide +kernel

private theorem box30328_14_gram67_run : box30328_14_gram66_left.bind (run row30328Orientation.signs 8 0x507370535370532053a7a37232707250) = box30328_14_gram67_run0 :=
  box30328_14_gram67_run0_eq

def box30328_14_gram67 : Tree 12 := .close 8 0x507370535370532053a7a37232707250
private theorem box30328_14_gram67_checked : box30328_14_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram67_run (by decide +kernel)

private def box30328_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram66_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_14_gram68_run0 : Option (Grid 12) := box30328_14_gram68_run0Rows.map Grid.ofRows
private theorem box30328_14_gram68_run0_eq : (box30328_14_gram66_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_14_gram68_run0 := by decide +kernel

private theorem box30328_14_gram68_run : box30328_14_gram66_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_14_gram68_run0 :=
  box30328_14_gram68_run0_eq

def box30328_14_gram68 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_14_gram68_checked : box30328_14_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram68_run (by decide +kernel)

def box30328_14_gram66 : Tree 12 := .split 12 0x502121505021215050212150502121505021215050212150 0 7 (137029133327610) box30328_14_gram67 box30328_14_gram68
private theorem box30328_14_gram66_checked : box30328_14_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram66_run box30328_14_gram66_left_eq box30328_14_gram66_right_eq box30328_14_gram67_checked box30328_14_gram68_checked

def box30328_14_gram62 : Tree 12 := .split 2 0xa052b051 5 7 (-162901746980322) box30328_14_gram63 box30328_14_gram66
theorem box30328_14_gram62_checked : box30328_14_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram62_run box30328_14_gram62_left_eq box30328_14_gram62_right_eq box30328_14_gram63_checked box30328_14_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
