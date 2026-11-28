module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_7_gram45_run0 : Option (Grid 12) := box30328_7_gram45_run0Rows.map Grid.ofRows
private theorem box30328_7_gram45_run0_eq : (box30328_7_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_7_gram45_run0 := by decide +kernel

private theorem box30328_7_gram45_run : box30328_7_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_7_gram45_run0 :=
  box30328_7_gram45_run0_eq

private def box30328_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram45_run0 0 0 5 7 (-115044865380636) false).map Grid.toRows)
private def box30328_7_gram45_left : Option (Grid 12) := box30328_7_gram45_leftRows.map Grid.ofRows
private theorem box30328_7_gram45_left_eq : splitChild? row30328Orientation.signs box30328_7_gram45_run0 0 0 5 7 (-115044865380636) false = box30328_7_gram45_left := by decide +kernel

private def box30328_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram45_run0 0 0 5 7 (-115044865380636) true).map Grid.toRows)
private def box30328_7_gram45_right : Option (Grid 12) := box30328_7_gram45_rightRows.map Grid.ofRows
private theorem box30328_7_gram45_right_eq : splitChild? row30328Orientation.signs box30328_7_gram45_run0 0 0 5 7 (-115044865380636) true = box30328_7_gram45_right := by decide +kernel

private def box30328_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram45_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_7_gram46_run0 : Option (Grid 12) := box30328_7_gram46_run0Rows.map Grid.ofRows
private theorem box30328_7_gram46_run0_eq : (box30328_7_gram45_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_7_gram46_run0 := by decide +kernel

private theorem box30328_7_gram46_run : box30328_7_gram45_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_7_gram46_run0 :=
  box30328_7_gram46_run0_eq

private def box30328_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram46_run0 0 0 0 7 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram46_left : Option (Grid 12) := box30328_7_gram46_leftRows.map Grid.ofRows
private theorem box30328_7_gram46_left_eq : splitChild? row30328Orientation.signs box30328_7_gram46_run0 0 0 0 7 (158290810099673) false = box30328_7_gram46_left := by decide +kernel

private def box30328_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram46_run0 0 0 0 7 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram46_right : Option (Grid 12) := box30328_7_gram46_rightRows.map Grid.ofRows
private theorem box30328_7_gram46_right_eq : splitChild? row30328Orientation.signs box30328_7_gram46_run0 0 0 0 7 (158290810099673) true = box30328_7_gram46_right := by decide +kernel

private def box30328_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram46_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_7_gram47_run0 : Option (Grid 12) := box30328_7_gram47_run0Rows.map Grid.ofRows
private theorem box30328_7_gram47_run0_eq : (box30328_7_gram46_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_7_gram47_run0 := by decide +kernel

private theorem box30328_7_gram47_run : box30328_7_gram46_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_7_gram47_run0 :=
  box30328_7_gram47_run0_eq

private def box30328_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram47_run0 0 0 0 5 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram47_left : Option (Grid 12) := box30328_7_gram47_leftRows.map Grid.ofRows
private theorem box30328_7_gram47_left_eq : splitChild? row30328Orientation.signs box30328_7_gram47_run0 0 0 0 5 (64341176766531) false = box30328_7_gram47_left := by decide +kernel

private def box30328_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram47_run0 0 0 0 5 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram47_right : Option (Grid 12) := box30328_7_gram47_rightRows.map Grid.ofRows
private theorem box30328_7_gram47_right_eq : splitChild? row30328Orientation.signs box30328_7_gram47_run0 0 0 0 5 (64341176766531) true = box30328_7_gram47_right := by decide +kernel

private def box30328_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_7_gram48_run0 : Option (Grid 12) := box30328_7_gram48_run0Rows.map Grid.ofRows
private theorem box30328_7_gram48_run0_eq : (box30328_7_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_7_gram48_run0 := by decide +kernel

private theorem box30328_7_gram48_run : box30328_7_gram47_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_7_gram48_run0 :=
  box30328_7_gram48_run0_eq

private def box30328_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram48_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram48_left : Option (Grid 12) := box30328_7_gram48_leftRows.map Grid.ofRows
private theorem box30328_7_gram48_left_eq : splitChild? row30328Orientation.signs box30328_7_gram48_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram48_left := by decide +kernel

private def box30328_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram48_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram48_right : Option (Grid 12) := box30328_7_gram48_rightRows.map Grid.ofRows
private theorem box30328_7_gram48_right_eq : splitChild? row30328Orientation.signs box30328_7_gram48_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram48_right := by decide +kernel

private def box30328_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram48_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150))).map Grid.toRows)
private def box30328_7_gram49_run0 : Option (Grid 12) := box30328_7_gram49_run0Rows.map Grid.ofRows
private theorem box30328_7_gram49_run0_eq : (box30328_7_gram48_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150)) = box30328_7_gram49_run0 := by decide +kernel

private theorem box30328_7_gram49_run : box30328_7_gram48_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150ba7550212150) = box30328_7_gram49_run0 :=
  box30328_7_gram49_run0_eq

private def box30328_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram49_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram49_left : Option (Grid 12) := box30328_7_gram49_leftRows.map Grid.ofRows
private theorem box30328_7_gram49_left_eq : splitChild? row30328Orientation.signs box30328_7_gram49_run0 0 0 0 7 (134803401766387) false = box30328_7_gram49_left := by decide +kernel

private def box30328_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram49_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram49_right : Option (Grid 12) := box30328_7_gram49_rightRows.map Grid.ofRows
private theorem box30328_7_gram49_right_eq : splitChild? row30328Orientation.signs box30328_7_gram49_run0 0 0 0 7 (134803401766387) true = box30328_7_gram49_right := by decide +kernel

private def box30328_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram49_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_7_gram50_run0 : Option (Grid 12) := box30328_7_gram50_run0Rows.map Grid.ofRows
private theorem box30328_7_gram50_run0_eq : (box30328_7_gram49_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250)) = box30328_7_gram50_run0 := by decide +kernel

private theorem box30328_7_gram50_run : box30328_7_gram49_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250) = box30328_7_gram50_run0 :=
  box30328_7_gram50_run0_eq

def box30328_7_gram50 : Tree 12 := .close 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250
private theorem box30328_7_gram50_checked : box30328_7_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram50_run (by decide +kernel)

private def box30328_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram49_right.bind (run row30328Orientation.signs 18 0x5320321053b731b771a5b3a0a150a12071203120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_7_gram51_run0 : Option (Grid 12) := box30328_7_gram51_run0Rows.map Grid.ofRows
private theorem box30328_7_gram51_run0_eq : (box30328_7_gram49_right.bind (run row30328Orientation.signs 18 0x5320321053b731b771a5b3a0a150a12071203120b073a073b3a2a372a072327072507230)) = box30328_7_gram51_run0 := by decide +kernel

private theorem box30328_7_gram51_run : box30328_7_gram49_right.bind (run row30328Orientation.signs 18 0x5320321053b731b771a5b3a0a150a12071203120b073a073b3a2a372a072327072507230) = box30328_7_gram51_run0 :=
  box30328_7_gram51_run0_eq

def box30328_7_gram51 : Tree 12 := .close 18 0x5320321053b731b771a5b3a0a150a12071203120b073a073b3a2a372a072327072507230
private theorem box30328_7_gram51_checked : box30328_7_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram51_run (by decide +kernel)

def box30328_7_gram49 : Tree 12 := .split 11 0x50212150502121505021215050212150ba7550212150 0 7 (134803401766387) box30328_7_gram50 box30328_7_gram51
private theorem box30328_7_gram49_checked : box30328_7_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram49_run box30328_7_gram49_left_eq box30328_7_gram49_right_eq box30328_7_gram50_checked box30328_7_gram51_checked

private def box30328_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram48_right.bind (run row30328Orientation.signs 8 0x50212150502121505021215050212150))).map Grid.toRows)
private def box30328_7_gram52_run0 : Option (Grid 12) := box30328_7_gram52_run0Rows.map Grid.ofRows
private theorem box30328_7_gram52_run0_eq : (box30328_7_gram48_right.bind (run row30328Orientation.signs 8 0x50212150502121505021215050212150)) = box30328_7_gram52_run0 := by decide +kernel

private theorem box30328_7_gram52_run : box30328_7_gram48_right.bind (run row30328Orientation.signs 8 0x50212150502121505021215050212150) = box30328_7_gram52_run0 :=
  box30328_7_gram52_run0_eq

private def box30328_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram52_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram52_left : Option (Grid 12) := box30328_7_gram52_leftRows.map Grid.ofRows
private theorem box30328_7_gram52_left_eq : splitChild? row30328Orientation.signs box30328_7_gram52_run0 0 0 0 7 (134803401766387) false = box30328_7_gram52_left := by decide +kernel

private def box30328_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram52_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram52_right : Option (Grid 12) := box30328_7_gram52_rightRows.map Grid.ofRows
private theorem box30328_7_gram52_right_eq : splitChild? row30328Orientation.signs box30328_7_gram52_run0 0 0 0 7 (134803401766387) true = box30328_7_gram52_right := by decide +kernel

private def box30328_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_7_gram53_run0 : Option (Grid 12) := box30328_7_gram53_run0Rows.map Grid.ofRows
private theorem box30328_7_gram53_run0_eq : (box30328_7_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_7_gram53_run0 := by decide +kernel

private theorem box30328_7_gram53_run : box30328_7_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_7_gram53_run0 :=
  box30328_7_gram53_run0_eq

def box30328_7_gram53 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_7_gram53_checked : box30328_7_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram53_run (by decide +kernel)

private def box30328_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram52_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_7_gram54_run0 : Option (Grid 12) := box30328_7_gram54_run0Rows.map Grid.ofRows
private theorem box30328_7_gram54_run0_eq : (box30328_7_gram52_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230)) = box30328_7_gram54_run0 := by decide +kernel

private theorem box30328_7_gram54_run : box30328_7_gram52_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230) = box30328_7_gram54_run0 :=
  box30328_7_gram54_run0_eq

def box30328_7_gram54 : Tree 12 := .close 8 0x7530532053a732a7a372327072507230
private theorem box30328_7_gram54_checked : box30328_7_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram54_run (by decide +kernel)

def box30328_7_gram52 : Tree 12 := .split 8 0x50212150502121505021215050212150 0 7 (134803401766387) box30328_7_gram53 box30328_7_gram54
private theorem box30328_7_gram52_checked : box30328_7_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram52_run box30328_7_gram52_left_eq box30328_7_gram52_right_eq box30328_7_gram53_checked box30328_7_gram54_checked

def box30328_7_gram48 : Tree 12 := .split 2 0xa052b051 5 7 (-160155246073441) box30328_7_gram49 box30328_7_gram52
private theorem box30328_7_gram48_checked : box30328_7_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram48_run box30328_7_gram48_left_eq box30328_7_gram48_right_eq box30328_7_gram49_checked box30328_7_gram52_checked

private theorem box30328_7_gram55_run : box30328_7_gram47_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram47_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram47_right

private def box30328_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram47_right 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram55_left : Option (Grid 12) := box30328_7_gram55_leftRows.map Grid.ofRows
private theorem box30328_7_gram55_left_eq : splitChild? row30328Orientation.signs box30328_7_gram47_right 0 0 5 7 (-160155246073441) false = box30328_7_gram55_left := by decide +kernel

private def box30328_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram47_right 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram55_right : Option (Grid 12) := box30328_7_gram55_rightRows.map Grid.ofRows
private theorem box30328_7_gram55_right_eq : splitChild? row30328Orientation.signs box30328_7_gram47_right 0 0 5 7 (-160155246073441) true = box30328_7_gram55_right := by decide +kernel

private def box30328_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram55_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram56_run0 : Option (Grid 12) := box30328_7_gram56_run0Rows.map Grid.ofRows
private theorem box30328_7_gram56_run0_eq : (box30328_7_gram55_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_7_gram56_run0 := by decide +kernel

private theorem box30328_7_gram56_run : box30328_7_gram55_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_7_gram56_run0 :=
  box30328_7_gram56_run0_eq

private def box30328_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram56_run0 0 0 0 5 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram56_left : Option (Grid 12) := box30328_7_gram56_leftRows.map Grid.ofRows
private theorem box30328_7_gram56_left_eq : splitChild? row30328Orientation.signs box30328_7_gram56_run0 0 0 0 5 (87828585099816) false = box30328_7_gram56_left := by decide +kernel

private def box30328_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram56_run0 0 0 0 5 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram56_right : Option (Grid 12) := box30328_7_gram56_rightRows.map Grid.ofRows
private theorem box30328_7_gram56_right_eq : splitChild? row30328Orientation.signs box30328_7_gram56_run0 0 0 0 5 (87828585099816) true = box30328_7_gram56_right := by decide +kernel

private def box30328_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_7_gram57_run0 : Option (Grid 12) := box30328_7_gram57_run0Rows.map Grid.ofRows
private theorem box30328_7_gram57_run0_eq : (box30328_7_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_7_gram57_run0 := by decide +kernel

private theorem box30328_7_gram57_run : box30328_7_gram56_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_7_gram57_run0 :=
  box30328_7_gram57_run0_eq

private def box30328_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram57_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram57_left : Option (Grid 12) := box30328_7_gram57_leftRows.map Grid.ofRows
private theorem box30328_7_gram57_left_eq : splitChild? row30328Orientation.signs box30328_7_gram57_run0 0 0 0 7 (134803401766387) false = box30328_7_gram57_left := by decide +kernel

private def box30328_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram57_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram57_right : Option (Grid 12) := box30328_7_gram57_rightRows.map Grid.ofRows
private theorem box30328_7_gram57_right_eq : splitChild? row30328Orientation.signs box30328_7_gram57_run0 0 0 0 7 (134803401766387) true = box30328_7_gram57_right := by decide +kernel

private theorem box30328_7_gram58_run : box30328_7_gram57_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram57_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram57_left

private def box30328_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram57_left 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram58_left : Option (Grid 12) := box30328_7_gram58_leftRows.map Grid.ofRows
private theorem box30328_7_gram58_left_eq : splitChild? row30328Orientation.signs box30328_7_gram57_left 0 0 5 7 (-182710436419843) false = box30328_7_gram58_left := by decide +kernel

private def box30328_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram57_left 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram58_right : Option (Grid 12) := box30328_7_gram58_rightRows.map Grid.ofRows
private theorem box30328_7_gram58_right_eq : splitChild? row30328Orientation.signs box30328_7_gram57_left 0 0 5 7 (-182710436419843) true = box30328_7_gram58_right := by decide +kernel

private def box30328_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram58_left.bind (run row30328Orientation.signs 32 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b07386536372b05265b0a1b0b3a0b250713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7565726072))).map Grid.toRows)
private def box30328_7_gram59_run0 : Option (Grid 12) := box30328_7_gram59_run0Rows.map Grid.ofRows
private theorem box30328_7_gram59_run0_eq : (box30328_7_gram58_left.bind (run row30328Orientation.signs 32 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b07386536372b05265b0a1b0b3a0b250713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7565726072)) = box30328_7_gram59_run0 := by decide +kernel

private def box30328_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram59_run0.bind (run row30328Orientation.signs 17 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b073))).map Grid.toRows)
private def box30328_7_gram59_run32 : Option (Grid 12) := box30328_7_gram59_run32Rows.map Grid.ofRows
private theorem box30328_7_gram59_run32_eq : (box30328_7_gram59_run0.bind (run row30328Orientation.signs 17 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b073)) = box30328_7_gram59_run32 := by decide +kernel

private theorem box30328_7_gram59_run : box30328_7_gram58_left.bind (run row30328Orientation.signs 49 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b07386536372b05265b0a1b0b3a0b250713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7565726072) = box30328_7_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b07386536372b05265b0a1b0b3a0b250713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7565726072 box30328_7_gram59_run0_eq (box30328_7_gram59_run32_eq)

def box30328_7_gram59 : Tree 12 := .close 49 0x8065658360738563805363726072763265b05320321063b853b731b772b571a5b07386536372b05265b0a1b0b3a0b250713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7565726072
private theorem box30328_7_gram59_checked : box30328_7_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram59_run (by decide +kernel)

private def box30328_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram58_right.bind (run row30328Orientation.signs 32 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a0726072b052b3a0532071203120b21072b5b073a372a072b052b3a03270b21053b772b5b073b052b3a0b21071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram60_run0 : Option (Grid 12) := box30328_7_gram60_run0Rows.map Grid.ofRows
private theorem box30328_7_gram60_run0_eq : (box30328_7_gram58_right.bind (run row30328Orientation.signs 32 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a0726072b052b3a0532071203120b21072b5b073a372a072b052b3a03270b21053b772b5b073b052b3a0b21071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_7_gram60_run0 := by decide +kernel

private def box30328_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram60_run0.bind (run row30328Orientation.signs 29 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a072))).map Grid.toRows)
private def box30328_7_gram60_run32 : Option (Grid 12) := box30328_7_gram60_run32Rows.map Grid.ofRows
private theorem box30328_7_gram60_run32_eq : (box30328_7_gram60_run0.bind (run row30328Orientation.signs 29 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a072)) = box30328_7_gram60_run32 := by decide +kernel

private theorem box30328_7_gram60_run : box30328_7_gram58_right.bind (run row30328Orientation.signs 61 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a0726072b052b3a0532071203120b21072b5b073a372a072b052b3a03270b21053b772b5b073b052b3a0b21071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_7_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a0726072b052b3a0532071203120b21072b5b073a372a072b052b3a03270b21053b772b5b073b052b3a0b21071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 box30328_7_gram60_run0_eq (box30328_7_gram60_run32_eq)

def box30328_7_gram60 : Tree 12 := .close 61 0x60b5b0756583b07350737053637260725320321063b853b731b772b5b3a571a5a372a1b0865053203120b210321053b731b772b5b0738053a0726072b052b3a0532071203120b21072b5b073a372a072b052b3a03270b21053b772b5b073b052b3a0b21071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75
private theorem box30328_7_gram60_checked : box30328_7_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram60_run (by decide +kernel)

def box30328_7_gram58 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram59 box30328_7_gram60
private theorem box30328_7_gram58_checked : box30328_7_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram58_run box30328_7_gram58_left_eq box30328_7_gram58_right_eq box30328_7_gram59_checked box30328_7_gram60_checked

private def box30328_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram57_right.bind (run row30328Orientation.signs 32 0x706360727260762063b86073865365b0b3a06520532063b853b7b0736073b052b3a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_7_gram61_run0 : Option (Grid 12) := box30328_7_gram61_run0Rows.map Grid.ofRows
private theorem box30328_7_gram61_run0_eq : (box30328_7_gram57_right.bind (run row30328Orientation.signs 32 0x706360727260762063b86073865365b0b3a06520532063b853b7b0736073b052b3a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_7_gram61_run0 := by decide +kernel

private def box30328_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram61_run0.bind (run row30328Orientation.signs 6 0x706360727260762063b86073))).map Grid.toRows)
private def box30328_7_gram61_run32 : Option (Grid 12) := box30328_7_gram61_run32Rows.map Grid.ofRows
private theorem box30328_7_gram61_run32_eq : (box30328_7_gram61_run0.bind (run row30328Orientation.signs 6 0x706360727260762063b86073)) = box30328_7_gram61_run32 := by decide +kernel

private theorem box30328_7_gram61_run : box30328_7_gram57_right.bind (run row30328Orientation.signs 38 0x706360727260762063b86073865365b0b3a06520532063b853b7b0736073b052b3a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_7_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x706360727260762063b86073865365b0b3a06520532063b853b7b0736073b052b3a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_7_gram61_run0_eq (box30328_7_gram61_run32_eq)

def box30328_7_gram61 : Tree 12 := .close 38 0x706360727260762063b86073865365b0b3a06520532063b853b7b0736073b052b3a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_7_gram61_checked : box30328_7_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram61_run (by decide +kernel)

def box30328_7_gram57 : Tree 12 := .split 2 0xb0522150 0 7 (134803401766387) box30328_7_gram58 box30328_7_gram61
private theorem box30328_7_gram57_checked : box30328_7_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram57_run box30328_7_gram57_left_eq box30328_7_gram57_right_eq box30328_7_gram58_checked box30328_7_gram61_checked

private def box30328_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_7_gram62_run0 : Option (Grid 12) := box30328_7_gram62_run0Rows.map Grid.ofRows
private theorem box30328_7_gram62_run0_eq : (box30328_7_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_7_gram62_run0 := by decide +kernel

private theorem box30328_7_gram62_run : box30328_7_gram56_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_7_gram62_run0 :=
  box30328_7_gram62_run0_eq

private def box30328_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram62_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram62_left : Option (Grid 12) := box30328_7_gram62_leftRows.map Grid.ofRows
private theorem box30328_7_gram62_left_eq : splitChild? row30328Orientation.signs box30328_7_gram62_run0 0 0 0 7 (134803401766387) false = box30328_7_gram62_left := by decide +kernel

private def box30328_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram62_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram62_right : Option (Grid 12) := box30328_7_gram62_rightRows.map Grid.ofRows
private theorem box30328_7_gram62_right_eq : splitChild? row30328Orientation.signs box30328_7_gram62_run0 0 0 0 7 (134803401766387) true = box30328_7_gram62_right := by decide +kernel

private def box30328_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram62_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_7_gram63_run0 : Option (Grid 12) := box30328_7_gram63_run0Rows.map Grid.ofRows
private theorem box30328_7_gram63_run0_eq : (box30328_7_gram62_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_7_gram63_run0 := by decide +kernel

private theorem box30328_7_gram63_run : box30328_7_gram62_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_7_gram63_run0 :=
  box30328_7_gram63_run0_eq

private def box30328_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram63_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram63_left : Option (Grid 12) := box30328_7_gram63_leftRows.map Grid.ofRows
private theorem box30328_7_gram63_left_eq : splitChild? row30328Orientation.signs box30328_7_gram63_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram63_left := by decide +kernel

private def box30328_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram63_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram63_right : Option (Grid 12) := box30328_7_gram63_rightRows.map Grid.ofRows
private theorem box30328_7_gram63_right_eq : splitChild? row30328Orientation.signs box30328_7_gram63_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram63_right := by decide +kernel

private def box30328_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram63_left.bind (run row30328Orientation.signs 30 0x7063605263b865838653637265b05320321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram64_run0 : Option (Grid 12) := box30328_7_gram64_run0Rows.map Grid.ofRows
private theorem box30328_7_gram64_run0_eq : (box30328_7_gram63_left.bind (run row30328Orientation.signs 30 0x7063605263b865838653637265b05320321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75)) = box30328_7_gram64_run0 := by decide +kernel

private theorem box30328_7_gram64_run : box30328_7_gram63_left.bind (run row30328Orientation.signs 30 0x7063605263b865838653637265b05320321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75) = box30328_7_gram64_run0 :=
  box30328_7_gram64_run0_eq

def box30328_7_gram64 : Tree 12 := .close 30 0x7063605263b865838653637265b05320321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75
private theorem box30328_7_gram64_checked : box30328_7_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram64_run (by decide +kernel)

private def box30328_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram63_right.bind (run row30328Orientation.signs 32 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5b073b052a1b0b3a0b210b0736572a372a0726072b052b3a03270b21072b5b073a372b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram65_run0 : Option (Grid 12) := box30328_7_gram65_run0Rows.map Grid.ofRows
private theorem box30328_7_gram65_run0_eq : (box30328_7_gram63_right.bind (run row30328Orientation.signs 32 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5b073b052a1b0b3a0b210b0736572a372a0726072b052b3a03270b21072b5b073a372b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_7_gram65_run0 := by decide +kernel

private def box30328_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram65_run0.bind (run row30328Orientation.signs 31 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5))).map Grid.toRows)
private def box30328_7_gram65_run32 : Option (Grid 12) := box30328_7_gram65_run32Rows.map Grid.ofRows
private theorem box30328_7_gram65_run32_eq : (box30328_7_gram65_run0.bind (run row30328Orientation.signs 31 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5)) = box30328_7_gram65_run32 := by decide +kernel

private theorem box30328_7_gram65_run : box30328_7_gram63_right.bind (run row30328Orientation.signs 63 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5b073b052a1b0b3a0b210b0736572a372a0726072b052b3a03270b21072b5b073a372b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_7_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5b073b052a1b0b3a0b210b0736572a372a0726072b052b3a03270b21072b5b073a372b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_7_gram65_run0_eq (box30328_7_gram65_run32_eq)

def box30328_7_gram65 : Tree 12 := .close 63 0x6532321063b853b765838653637265b0865031505320b310321063b853b731b772b571a5b07380536072a1b086507130b3105310b21053b731b772b571a5b073b052a1b0b3a0b210b0736572a372a0726072b052b3a03270b21072b5b073a372b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_7_gram65_checked : box30328_7_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram65_run (by decide +kernel)

def box30328_7_gram63 : Tree 12 := .split 1 0x7120 5 7 (-182710436419843) box30328_7_gram64 box30328_7_gram65
private theorem box30328_7_gram63_checked : box30328_7_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram63_run box30328_7_gram63_left_eq box30328_7_gram63_right_eq box30328_7_gram64_checked box30328_7_gram65_checked

private def box30328_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram62_right.bind (run row30328Orientation.signs 32 0x706363b8b3a0637086506520b0736073a372a072b0526052b3a03270b21063b8b0736572b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_7_gram66_run0 : Option (Grid 12) := box30328_7_gram66_run0Rows.map Grid.ofRows
private theorem box30328_7_gram66_run0_eq : (box30328_7_gram62_right.bind (run row30328Orientation.signs 32 0x706363b8b3a0637086506520b0736073a372a072b0526052b3a03270b21063b8b0736572b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_7_gram66_run0 := by decide +kernel

private def box30328_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram66_run0.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_7_gram66_run32 : Option (Grid 12) := box30328_7_gram66_run32Rows.map Grid.ofRows
private theorem box30328_7_gram66_run32_eq : (box30328_7_gram66_run0.bind (run row30328Orientation.signs 1 0x7063)) = box30328_7_gram66_run32 := by decide +kernel

private theorem box30328_7_gram66_run : box30328_7_gram62_right.bind (run row30328Orientation.signs 33 0x706363b8b3a0637086506520b0736073a372a072b0526052b3a03270b21063b8b0736572b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_7_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x706363b8b3a0637086506520b0736073a372a072b0526052b3a03270b21063b8b0736572b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_7_gram66_run0_eq (box30328_7_gram66_run32_eq)

def box30328_7_gram66 : Tree 12 := .close 33 0x706363b8b3a0637086506520b0736073a372a072b0526052b3a03270b21063b8b0736572b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_7_gram66_checked : box30328_7_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram66_run (by decide +kernel)

def box30328_7_gram62 : Tree 12 := .split 3 0x3120b0522150 0 7 (134803401766387) box30328_7_gram63 box30328_7_gram66
private theorem box30328_7_gram62_checked : box30328_7_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram62_run box30328_7_gram62_left_eq box30328_7_gram62_right_eq box30328_7_gram63_checked box30328_7_gram66_checked

def box30328_7_gram56 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (87828585099816) box30328_7_gram57 box30328_7_gram62
private theorem box30328_7_gram56_checked : box30328_7_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram56_run box30328_7_gram56_left_eq box30328_7_gram56_right_eq box30328_7_gram57_checked box30328_7_gram62_checked

private def box30328_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_7_gram67_run0 : Option (Grid 12) := box30328_7_gram67_run0Rows.map Grid.ofRows
private theorem box30328_7_gram67_run0_eq : (box30328_7_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_7_gram67_run0 := by decide +kernel

private theorem box30328_7_gram67_run : box30328_7_gram55_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_7_gram67_run0 :=
  box30328_7_gram67_run0_eq

private def box30328_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram67_run0 0 0 0 5 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram67_left : Option (Grid 12) := box30328_7_gram67_leftRows.map Grid.ofRows
private theorem box30328_7_gram67_left_eq : splitChild? row30328Orientation.signs box30328_7_gram67_run0 0 0 0 5 (87828585099816) false = box30328_7_gram67_left := by decide +kernel

private def box30328_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram67_run0 0 0 0 5 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram67_right : Option (Grid 12) := box30328_7_gram67_rightRows.map Grid.ofRows
private theorem box30328_7_gram67_right_eq : splitChild? row30328Orientation.signs box30328_7_gram67_run0 0 0 0 5 (87828585099816) true = box30328_7_gram67_right := by decide +kernel

private def box30328_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram67_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_7_gram68_run0 : Option (Grid 12) := box30328_7_gram68_run0Rows.map Grid.ofRows
private theorem box30328_7_gram68_run0_eq : (box30328_7_gram67_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_7_gram68_run0 := by decide +kernel

private theorem box30328_7_gram68_run : box30328_7_gram67_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_7_gram68_run0 :=
  box30328_7_gram68_run0_eq

private def box30328_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram68_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram68_left : Option (Grid 12) := box30328_7_gram68_leftRows.map Grid.ofRows
private theorem box30328_7_gram68_left_eq : splitChild? row30328Orientation.signs box30328_7_gram68_run0 0 0 0 7 (134803401766387) false = box30328_7_gram68_left := by decide +kernel

private def box30328_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram68_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram68_right : Option (Grid 12) := box30328_7_gram68_rightRows.map Grid.ofRows
private theorem box30328_7_gram68_right_eq : splitChild? row30328Orientation.signs box30328_7_gram68_run0 0 0 0 7 (134803401766387) true = box30328_7_gram68_right := by decide +kernel

private def box30328_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram68_left.bind (run row30328Orientation.signs 32 0x537075305320321031b753a7b3a5a3723270532071203120721071a572a0a1b753a771a5a372a072a0517120a1b771a572a032707120a1b771a5a07272a07120a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_7_gram69_run0 : Option (Grid 12) := box30328_7_gram69_run0Rows.map Grid.ofRows
private theorem box30328_7_gram69_run0_eq : (box30328_7_gram68_left.bind (run row30328Orientation.signs 32 0x537075305320321031b753a7b3a5a3723270532071203120721071a572a0a1b753a771a5a372a072a0517120a1b771a572a032707120a1b771a5a07272a07120a07272a0a07272a0a07272a0)) = box30328_7_gram69_run0 := by decide +kernel

private def box30328_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram69_run0.bind (run row30328Orientation.signs 6 0x537075305320321031b753a7))).map Grid.toRows)
private def box30328_7_gram69_run32 : Option (Grid 12) := box30328_7_gram69_run32Rows.map Grid.ofRows
private theorem box30328_7_gram69_run32_eq : (box30328_7_gram69_run0.bind (run row30328Orientation.signs 6 0x537075305320321031b753a7)) = box30328_7_gram69_run32 := by decide +kernel

private theorem box30328_7_gram69_run : box30328_7_gram68_left.bind (run row30328Orientation.signs 38 0x537075305320321031b753a7b3a5a3723270532071203120721071a572a0a1b753a771a5a372a072a0517120a1b771a572a032707120a1b771a5a07272a07120a07272a0a07272a0a07272a0) = box30328_7_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x537075305320321031b753a7b3a5a3723270532071203120721071a572a0a1b753a771a5a372a072a0517120a1b771a572a032707120a1b771a5a07272a07120a07272a0a07272a0a07272a0 box30328_7_gram69_run0_eq (box30328_7_gram69_run32_eq)

def box30328_7_gram69 : Tree 12 := .close 38 0x537075305320321031b753a7b3a5a3723270532071203120721071a572a0a1b753a771a5a372a072a0517120a1b771a572a032707120a1b771a5a07272a07120a07272a0a07272a0a07272a0
private theorem box30328_7_gram69_checked : box30328_7_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram69_run (by decide +kernel)

private def box30328_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram68_right.bind (run row30328Orientation.signs 32 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650532071203120a1b753a7b3a571a580536572a372a072607272a0327053207120a1b753a771a5a372a07272a032707120a1b7a07272a07120a073a07272507230))).map Grid.toRows)
private def box30328_7_gram70_run0 : Option (Grid 12) := box30328_7_gram70_run0Rows.map Grid.ofRows
private theorem box30328_7_gram70_run0_eq : (box30328_7_gram68_right.bind (run row30328Orientation.signs 32 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650532071203120a1b753a7b3a571a580536572a372a072607272a0327053207120a1b753a771a5a372a07272a032707120a1b7a07272a07120a073a07272507230)) = box30328_7_gram70_run0 := by decide +kernel

private def box30328_7_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram70_run0.bind (run row30328Orientation.signs 26 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650))).map Grid.toRows)
private def box30328_7_gram70_run32 : Option (Grid 12) := box30328_7_gram70_run32Rows.map Grid.ofRows
private theorem box30328_7_gram70_run32_eq : (box30328_7_gram70_run0.bind (run row30328Orientation.signs 26 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650)) = box30328_7_gram70_run32 := by decide +kernel

private theorem box30328_7_gram70_run : box30328_7_gram68_right.bind (run row30328Orientation.signs 58 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650532071203120a1b753a7b3a571a580536572a372a072607272a0327053207120a1b753a771a5a372a07272a032707120a1b7a07272a07120a073a07272507230) = box30328_7_gram70_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650532071203120a1b753a7b3a571a580536572a372a072607272a0327053207120a1b753a771a5a372a07272a032707120a1b7a07272a07120a073a07272507230 box30328_7_gram70_run0_eq (box30328_7_gram70_run32_eq)

def box30328_7_gram70 : Tree 12 := .close 58 0x60b5b0756573b073507363726072b35272a0537075305320b210321063b853b731b7b3a571a5b0a5b073a372a07272a032708650532071203120a1b753a7b3a571a580536572a372a072607272a0327053207120a1b753a771a5a372a07272a032707120a1b7a07272a07120a073a07272507230
private theorem box30328_7_gram70_checked : box30328_7_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram70_run (by decide +kernel)

def box30328_7_gram68 : Tree 12 := .split 2 0xa0b52150 0 7 (134803401766387) box30328_7_gram69 box30328_7_gram70
private theorem box30328_7_gram68_checked : box30328_7_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram68_run box30328_7_gram68_left_eq box30328_7_gram68_right_eq box30328_7_gram69_checked box30328_7_gram70_checked

private def box30328_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram67_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_7_gram71_run0 : Option (Grid 12) := box30328_7_gram71_run0Rows.map Grid.ofRows
private theorem box30328_7_gram71_run0_eq : (box30328_7_gram67_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_7_gram71_run0 := by decide +kernel

private theorem box30328_7_gram71_run : box30328_7_gram67_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_7_gram71_run0 :=
  box30328_7_gram71_run0_eq

private def box30328_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram71_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram71_left : Option (Grid 12) := box30328_7_gram71_leftRows.map Grid.ofRows
private theorem box30328_7_gram71_left_eq : splitChild? row30328Orientation.signs box30328_7_gram71_run0 0 0 0 7 (134803401766387) false = box30328_7_gram71_left := by decide +kernel

private def box30328_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram71_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram71_right : Option (Grid 12) := box30328_7_gram71_rightRows.map Grid.ofRows
private theorem box30328_7_gram71_right_eq : splitChild? row30328Orientation.signs box30328_7_gram71_run0 0 0 0 7 (134803401766387) true = box30328_7_gram71_right := by decide +kernel

private def box30328_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram71_left.bind (run row30328Orientation.signs 25 0x53a7327072a0a372a07272a03270a07272a0a07272a0a072a05172a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0))).map Grid.toRows)
private def box30328_7_gram72_run0 : Option (Grid 12) := box30328_7_gram72_run0Rows.map Grid.ofRows
private theorem box30328_7_gram72_run0_eq : (box30328_7_gram71_left.bind (run row30328Orientation.signs 25 0x53a7327072a0a372a07272a03270a07272a0a07272a0a072a05172a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0)) = box30328_7_gram72_run0 := by decide +kernel

private theorem box30328_7_gram72_run : box30328_7_gram71_left.bind (run row30328Orientation.signs 25 0x53a7327072a0a372a07272a03270a07272a0a07272a0a072a05172a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0) = box30328_7_gram72_run0 :=
  box30328_7_gram72_run0_eq

private def box30328_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram72_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram72_left : Option (Grid 12) := box30328_7_gram72_leftRows.map Grid.ofRows
private theorem box30328_7_gram72_left_eq : splitChild? row30328Orientation.signs box30328_7_gram72_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram72_left := by decide +kernel

private def box30328_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram72_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram72_right : Option (Grid 12) := box30328_7_gram72_rightRows.map Grid.ofRows
private theorem box30328_7_gram72_right_eq : splitChild? row30328Orientation.signs box30328_7_gram72_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram72_right := by decide +kernel

private def box30328_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram72_left.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37253207210321031b7b3a571a5a372327053207210a1b771a5ba75))).map Grid.toRows)
private def box30328_7_gram73_run0 : Option (Grid 12) := box30328_7_gram73_run0Rows.map Grid.ofRows
private theorem box30328_7_gram73_run0_eq : (box30328_7_gram72_left.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37253207210321031b7b3a571a5a372327053207210a1b771a5ba75)) = box30328_7_gram73_run0 := by decide +kernel

private theorem box30328_7_gram73_run : box30328_7_gram72_left.bind (run row30328Orientation.signs 21 0x705353705320321053b731b7b3a5a37253207210321031b7b3a571a5a372327053207210a1b771a5ba75) = box30328_7_gram73_run0 :=
  box30328_7_gram73_run0_eq

def box30328_7_gram73 : Tree 12 := .close 21 0x705353705320321053b731b7b3a5a37253207210321031b7b3a571a5a372327053207210a1b771a5ba75
private theorem box30328_7_gram73_checked : box30328_7_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram73_run (by decide +kernel)

private def box30328_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram72_right.bind (run row30328Orientation.signs 12 0x537075305320321053b731b7b3a7b3a571a5ba75a3725320))).map Grid.toRows)
private def box30328_7_gram74_run0 : Option (Grid 12) := box30328_7_gram74_run0Rows.map Grid.ofRows
private theorem box30328_7_gram74_run0_eq : (box30328_7_gram72_right.bind (run row30328Orientation.signs 12 0x537075305320321053b731b7b3a7b3a571a5ba75a3725320)) = box30328_7_gram74_run0 := by decide +kernel

private theorem box30328_7_gram74_run : box30328_7_gram72_right.bind (run row30328Orientation.signs 12 0x537075305320321053b731b7b3a7b3a571a5ba75a3725320) = box30328_7_gram74_run0 :=
  box30328_7_gram74_run0_eq

def box30328_7_gram74 : Tree 12 := .close 12 0x537075305320321053b731b7b3a7b3a571a5ba75a3725320
private theorem box30328_7_gram74_checked : box30328_7_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram74_run (by decide +kernel)

def box30328_7_gram72 : Tree 12 := .split 25 0x53a7327072a0a372a07272a03270a07272a0a07272a0a072a05172a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0 5 7 (-137600055727039) box30328_7_gram73 box30328_7_gram74
private theorem box30328_7_gram72_checked : box30328_7_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram72_run box30328_7_gram72_left_eq box30328_7_gram72_right_eq box30328_7_gram73_checked box30328_7_gram74_checked

private def box30328_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram71_right.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072607272a0637032708650532053a7b3a56572a372a072607272a03270a07272a08230532053a7a372a07272a03270a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_7_gram75_run0 : Option (Grid 12) := box30328_7_gram75_run0Rows.map Grid.ofRows
private theorem box30328_7_gram75_run0_eq : (box30328_7_gram71_right.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072607272a0637032708650532053a7b3a56572a372a072607272a03270a07272a08230532053a7a372a07272a03270a07272a06372a07272a0a073807332707230)) = box30328_7_gram75_run0 := by decide +kernel

private def box30328_7_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram75_run0.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072))).map Grid.toRows)
private def box30328_7_gram75_run32 : Option (Grid 12) := box30328_7_gram75_run32Rows.map Grid.ofRows
private theorem box30328_7_gram75_run32_eq : (box30328_7_gram75_run0.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072)) = box30328_7_gram75_run32 := by decide +kernel

private def box30328_7_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram75_run32.bind (run row30328Orientation.signs 15 0x763063b8b387876565836073873286b032a06370865082508730652063b8))).map Grid.toRows)
private def box30328_7_gram75_run64 : Option (Grid 12) := box30328_7_gram75_run64Rows.map Grid.ofRows
private theorem box30328_7_gram75_run64_eq : (box30328_7_gram75_run32.bind (run row30328Orientation.signs 15 0x763063b8b387876565836073873286b032a06370865082508730652063b8)) = box30328_7_gram75_run64 := by decide +kernel

private theorem box30328_7_gram75_run : box30328_7_gram71_right.bind (run row30328Orientation.signs 79 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072607272a0637032708650532053a7b3a56572a372a072607272a03270a07272a08230532053a7a372a07272a03270a07272a06372a07272a0a073807332707230) = box30328_7_gram75_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072607272a0637032708650532053a7b3a56572a372a072607272a03270a07272a08230532053a7a372a07272a03270a07272a06372a07272a0a073807332707230 box30328_7_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072 box30328_7_gram75_run32_eq (box30328_7_gram75_run64_eq))

def box30328_7_gram75 : Tree 12 := .close 79 0x763063b8b387876565836073873286b032a06370865082508730652063b882b680b6b3a5b0736073b052865065205320b21063b8b3a5b073607380536572a372a0726072b05272a032a086505320b21063b853a7b3a5b0738053a372a072607272a0637032708650532053a7b3a56572a372a072607272a03270a07272a08230532053a7a372a07272a03270a07272a06372a07272a0a073807332707230
private theorem box30328_7_gram75_checked : box30328_7_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram75_run (by decide +kernel)

def box30328_7_gram71 : Tree 12 := .split 2 0x31202150 0 7 (134803401766387) box30328_7_gram72 box30328_7_gram75
private theorem box30328_7_gram71_checked : box30328_7_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram71_run box30328_7_gram71_left_eq box30328_7_gram71_right_eq box30328_7_gram72_checked box30328_7_gram75_checked

def box30328_7_gram67 : Tree 12 := .split 2 0xa1b5ba75 0 5 (87828585099816) box30328_7_gram68 box30328_7_gram71
private theorem box30328_7_gram67_checked : box30328_7_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram67_run box30328_7_gram67_left_eq box30328_7_gram67_right_eq box30328_7_gram68_checked box30328_7_gram71_checked

def box30328_7_gram55 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram56 box30328_7_gram67
private theorem box30328_7_gram55_checked : box30328_7_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram55_run box30328_7_gram55_left_eq box30328_7_gram55_right_eq box30328_7_gram56_checked box30328_7_gram67_checked

def box30328_7_gram47 : Tree 12 := .split 1 0x8073 0 5 (64341176766531) box30328_7_gram48 box30328_7_gram55
private theorem box30328_7_gram47_checked : box30328_7_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram47_run box30328_7_gram47_left_eq box30328_7_gram47_right_eq box30328_7_gram48_checked box30328_7_gram55_checked

private def box30328_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram46_right.bind (run row30328Orientation.signs 15 0xa752a270723032a7a073a372a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_7_gram76_run0 : Option (Grid 12) := box30328_7_gram76_run0Rows.map Grid.ofRows
private theorem box30328_7_gram76_run0_eq : (box30328_7_gram46_right.bind (run row30328Orientation.signs 15 0xa752a270723032a7a073a372a32072a6a073a672a372327072a6a6727230)) = box30328_7_gram76_run0 := by decide +kernel

private theorem box30328_7_gram76_run : box30328_7_gram46_right.bind (run row30328Orientation.signs 15 0xa752a270723032a7a073a372a32072a6a073a672a372327072a6a6727230) = box30328_7_gram76_run0 :=
  box30328_7_gram76_run0_eq

def box30328_7_gram76 : Tree 12 := .close 15 0xa752a270723032a7a073a372a32072a6a073a672a372327072a6a6727230
private theorem box30328_7_gram76_checked : box30328_7_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram76_run (by decide +kernel)

def box30328_7_gram46 : Tree 12 := .split 1 0x72a5 0 7 (158290810099673) box30328_7_gram47 box30328_7_gram76
private theorem box30328_7_gram46_checked : box30328_7_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram46_run box30328_7_gram46_left_eq box30328_7_gram46_right_eq box30328_7_gram47_checked box30328_7_gram76_checked

private def box30328_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram45_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75))).map Grid.toRows)
private def box30328_7_gram77_run0 : Option (Grid 12) := box30328_7_gram77_run0Rows.map Grid.ofRows
private theorem box30328_7_gram77_run0_eq : (box30328_7_gram45_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75)) = box30328_7_gram77_run0 := by decide +kernel

private theorem box30328_7_gram77_run : box30328_7_gram45_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75) = box30328_7_gram77_run0 :=
  box30328_7_gram77_run0_eq

private def box30328_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram77_run0 0 0 0 7 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram77_left : Option (Grid 12) := box30328_7_gram77_leftRows.map Grid.ofRows
private theorem box30328_7_gram77_left_eq : splitChild? row30328Orientation.signs box30328_7_gram77_run0 0 0 0 7 (158290810099673) false = box30328_7_gram77_left := by decide +kernel

private def box30328_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram77_run0 0 0 0 7 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram77_right : Option (Grid 12) := box30328_7_gram77_rightRows.map Grid.ofRows
private theorem box30328_7_gram77_right_eq : splitChild? row30328Orientation.signs box30328_7_gram77_run0 0 0 0 7 (158290810099673) true = box30328_7_gram77_right := by decide +kernel

private def box30328_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram77_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750))).map Grid.toRows)
private def box30328_7_gram78_run0 : Option (Grid 12) := box30328_7_gram78_run0Rows.map Grid.ofRows
private theorem box30328_7_gram78_run0_eq : (box30328_7_gram77_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750)) = box30328_7_gram78_run0 := by decide +kernel

private theorem box30328_7_gram78_run : box30328_7_gram77_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750) = box30328_7_gram78_run0 :=
  box30328_7_gram78_run0_eq

def box30328_7_gram78 : Tree 12 := .close 9 0x85735320321053b7b3a77580318080738750
private theorem box30328_7_gram78_checked : box30328_7_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram78_run (by decide +kernel)

private def box30328_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram77_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_7_gram79_run0 : Option (Grid 12) := box30328_7_gram79_run0Rows.map Grid.ofRows
private theorem box30328_7_gram79_run0_eq : (box30328_7_gram77_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230)) = box30328_7_gram79_run0 := by decide +kernel

private theorem box30328_7_gram79_run : box30328_7_gram77_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230) = box30328_7_gram79_run0 :=
  box30328_7_gram79_run0_eq

def box30328_7_gram79 : Tree 12 := .close 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230
private theorem box30328_7_gram79_checked : box30328_7_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram79_run (by decide +kernel)

def box30328_7_gram77 : Tree 12 := .split 5 0x72a68073a6b787b5ba75 0 7 (158290810099673) box30328_7_gram78 box30328_7_gram79
private theorem box30328_7_gram77_checked : box30328_7_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram77_run box30328_7_gram77_left_eq box30328_7_gram77_right_eq box30328_7_gram78_checked box30328_7_gram79_checked

def box30328_7_gram45 : Tree 12 := .split 2 0xa0737230 5 7 (-115044865380636) box30328_7_gram46 box30328_7_gram77
theorem box30328_7_gram45_checked : box30328_7_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram45_run box30328_7_gram45_left_eq box30328_7_gram45_right_eq box30328_7_gram46_checked box30328_7_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
