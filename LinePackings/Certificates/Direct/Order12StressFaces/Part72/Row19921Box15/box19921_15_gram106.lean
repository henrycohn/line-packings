module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram0_right.bind (run row19921Orientation.signs 10 0x4251502121303210215321303210215321303210))).map Grid.toRows)
private def box19921_15_gram106_run0 : Option (Grid 12) := box19921_15_gram106_run0Rows.map Grid.ofRows
private theorem box19921_15_gram106_run0_eq : (box19921_15_gram0_right.bind (run row19921Orientation.signs 10 0x4251502121303210215321303210215321303210)) = box19921_15_gram106_run0 := by decide +kernel

private theorem box19921_15_gram106_run : box19921_15_gram0_right.bind (run row19921Orientation.signs 10 0x4251502121303210215321303210215321303210) = box19921_15_gram106_run0 :=
  box19921_15_gram106_run0_eq

private def box19921_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram106_run0 0 0 1 11 (158078026403057) false).map Grid.toRows)
private def box19921_15_gram106_left : Option (Grid 12) := box19921_15_gram106_leftRows.map Grid.ofRows
private theorem box19921_15_gram106_left_eq : splitChild? row19921Orientation.signs box19921_15_gram106_run0 0 0 1 11 (158078026403057) false = box19921_15_gram106_left := by decide +kernel

private def box19921_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram106_run0 0 0 1 11 (158078026403057) true).map Grid.toRows)
private def box19921_15_gram106_right : Option (Grid 12) := box19921_15_gram106_rightRows.map Grid.ofRows
private theorem box19921_15_gram106_right_eq : splitChild? row19921Orientation.signs box19921_15_gram106_run0 0 0 1 11 (158078026403057) true = box19921_15_gram106_right := by decide +kernel

private theorem box19921_15_gram107_run : box19921_15_gram106_left.bind (run row19921Orientation.signs 0 0x0) = box19921_15_gram106_left :=
  run_from_zero row19921Orientation.signs 0 box19921_15_gram106_left

private def box19921_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram106_left 0 0 3 11 (-89383561642011) false).map Grid.toRows)
private def box19921_15_gram107_left : Option (Grid 12) := box19921_15_gram107_leftRows.map Grid.ofRows
private theorem box19921_15_gram107_left_eq : splitChild? row19921Orientation.signs box19921_15_gram106_left 0 0 3 11 (-89383561642011) false = box19921_15_gram107_left := by decide +kernel

private def box19921_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram106_left 0 0 3 11 (-89383561642011) true).map Grid.toRows)
private def box19921_15_gram107_right : Option (Grid 12) := box19921_15_gram107_rightRows.map Grid.ofRows
private theorem box19921_15_gram107_right_eq : splitChild? row19921Orientation.signs box19921_15_gram106_left 0 0 3 11 (-89383561642011) true = box19921_15_gram107_right := by decide +kernel

private def box19921_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram107_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram108_run0 : Option (Grid 12) := box19921_15_gram108_run0Rows.map Grid.ofRows
private theorem box19921_15_gram108_run0_eq : (box19921_15_gram107_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram108_run0 := by decide +kernel

private theorem box19921_15_gram108_run : box19921_15_gram107_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram108_run0 :=
  box19921_15_gram108_run0_eq

def box19921_15_gram108 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram108_checked : box19921_15_gram108.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram108_run (by decide +kernel)

private def box19921_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram107_right.bind (run row19921Orientation.signs 3 0x72a3b253a3b7))).map Grid.toRows)
private def box19921_15_gram109_run0 : Option (Grid 12) := box19921_15_gram109_run0Rows.map Grid.ofRows
private theorem box19921_15_gram109_run0_eq : (box19921_15_gram107_right.bind (run row19921Orientation.signs 3 0x72a3b253a3b7)) = box19921_15_gram109_run0 := by decide +kernel

private theorem box19921_15_gram109_run : box19921_15_gram107_right.bind (run row19921Orientation.signs 3 0x72a3b253a3b7) = box19921_15_gram109_run0 :=
  box19921_15_gram109_run0_eq

private def box19921_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram109_run0 0 0 1 11 (136711083994814) false).map Grid.toRows)
private def box19921_15_gram109_left : Option (Grid 12) := box19921_15_gram109_leftRows.map Grid.ofRows
private theorem box19921_15_gram109_left_eq : splitChild? row19921Orientation.signs box19921_15_gram109_run0 0 0 1 11 (136711083994814) false = box19921_15_gram109_left := by decide +kernel

private def box19921_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram109_run0 0 0 1 11 (136711083994814) true).map Grid.toRows)
private def box19921_15_gram109_right : Option (Grid 12) := box19921_15_gram109_rightRows.map Grid.ofRows
private theorem box19921_15_gram109_right_eq : splitChild? row19921Orientation.signs box19921_15_gram109_run0 0 0 1 11 (136711083994814) true = box19921_15_gram109_right := by decide +kernel

private def box19921_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram109_left.bind (run row19921Orientation.signs 2 0x42b1b051))).map Grid.toRows)
private def box19921_15_gram110_run0 : Option (Grid 12) := box19921_15_gram110_run0Rows.map Grid.ofRows
private theorem box19921_15_gram110_run0_eq : (box19921_15_gram109_left.bind (run row19921Orientation.signs 2 0x42b1b051)) = box19921_15_gram110_run0 := by decide +kernel

private theorem box19921_15_gram110_run : box19921_15_gram109_left.bind (run row19921Orientation.signs 2 0x42b1b051) = box19921_15_gram110_run0 :=
  box19921_15_gram110_run0_eq

private def box19921_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram110_run0 0 0 3 11 (-75483373428124) false).map Grid.toRows)
private def box19921_15_gram110_left : Option (Grid 12) := box19921_15_gram110_leftRows.map Grid.ofRows
private theorem box19921_15_gram110_left_eq : splitChild? row19921Orientation.signs box19921_15_gram110_run0 0 0 3 11 (-75483373428124) false = box19921_15_gram110_left := by decide +kernel

private def box19921_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram110_run0 0 0 3 11 (-75483373428124) true).map Grid.toRows)
private def box19921_15_gram110_right : Option (Grid 12) := box19921_15_gram110_rightRows.map Grid.ofRows
private theorem box19921_15_gram110_right_eq : splitChild? row19921Orientation.signs box19921_15_gram110_run0 0 0 3 11 (-75483373428124) true = box19921_15_gram110_right := by decide +kernel

private def box19921_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram110_left.bind (run row19921Orientation.signs 3 0xa051a175a5b3))).map Grid.toRows)
private def box19921_15_gram111_run0 : Option (Grid 12) := box19921_15_gram111_run0Rows.map Grid.ofRows
private theorem box19921_15_gram111_run0_eq : (box19921_15_gram110_left.bind (run row19921Orientation.signs 3 0xa051a175a5b3)) = box19921_15_gram111_run0 := by decide +kernel

private theorem box19921_15_gram111_run : box19921_15_gram110_left.bind (run row19921Orientation.signs 3 0xa051a175a5b3) = box19921_15_gram111_run0 :=
  box19921_15_gram111_run0_eq

private def box19921_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram111_run0 0 0 1 11 (126027612790693) false).map Grid.toRows)
private def box19921_15_gram111_left : Option (Grid 12) := box19921_15_gram111_leftRows.map Grid.ofRows
private theorem box19921_15_gram111_left_eq : splitChild? row19921Orientation.signs box19921_15_gram111_run0 0 0 1 11 (126027612790693) false = box19921_15_gram111_left := by decide +kernel

private def box19921_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram111_run0 0 0 1 11 (126027612790693) true).map Grid.toRows)
private def box19921_15_gram111_right : Option (Grid 12) := box19921_15_gram111_rightRows.map Grid.ofRows
private theorem box19921_15_gram111_right_eq : splitChild? row19921Orientation.signs box19921_15_gram111_run0 0 0 1 11 (126027612790693) true = box19921_15_gram111_right := by decide +kernel

private def box19921_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram111_left.bind (run row19921Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box19921_15_gram112_run0 : Option (Grid 12) := box19921_15_gram112_run0Rows.map Grid.ofRows
private theorem box19921_15_gram112_run0_eq : (box19921_15_gram111_left.bind (run row19921Orientation.signs 1 0x65b2)) = box19921_15_gram112_run0 := by decide +kernel

private theorem box19921_15_gram112_run : box19921_15_gram111_left.bind (run row19921Orientation.signs 1 0x65b2) = box19921_15_gram112_run0 :=
  box19921_15_gram112_run0_eq

private def box19921_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram112_run0 0 0 3 11 (-82433467535068) false).map Grid.toRows)
private def box19921_15_gram112_left : Option (Grid 12) := box19921_15_gram112_leftRows.map Grid.ofRows
private theorem box19921_15_gram112_left_eq : splitChild? row19921Orientation.signs box19921_15_gram112_run0 0 0 3 11 (-82433467535068) false = box19921_15_gram112_left := by decide +kernel

private def box19921_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram112_run0 0 0 3 11 (-82433467535068) true).map Grid.toRows)
private def box19921_15_gram112_right : Option (Grid 12) := box19921_15_gram112_rightRows.map Grid.ofRows
private theorem box19921_15_gram112_right_eq : splitChild? row19921Orientation.signs box19921_15_gram112_run0 0 0 3 11 (-82433467535068) true = box19921_15_gram112_right := by decide +kernel

private def box19921_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram112_left.bind (run row19921Orientation.signs 22 0x60b12130321021b561a4b25364b021303210b4a1a1b36152b47121303210a3b721b5b253605253b150b1b031))).map Grid.toRows)
private def box19921_15_gram113_run0 : Option (Grid 12) := box19921_15_gram113_run0Rows.map Grid.ofRows
private theorem box19921_15_gram113_run0_eq : (box19921_15_gram112_left.bind (run row19921Orientation.signs 22 0x60b12130321021b561a4b25364b021303210b4a1a1b36152b47121303210a3b721b5b253605253b150b1b031)) = box19921_15_gram113_run0 := by decide +kernel

private theorem box19921_15_gram113_run : box19921_15_gram112_left.bind (run row19921Orientation.signs 22 0x60b12130321021b561a4b25364b021303210b4a1a1b36152b47121303210a3b721b5b253605253b150b1b031) = box19921_15_gram113_run0 :=
  box19921_15_gram113_run0_eq

private def box19921_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram113_run0 0 0 1 11 (120685877188632) false).map Grid.toRows)
private def box19921_15_gram113_left : Option (Grid 12) := box19921_15_gram113_leftRows.map Grid.ofRows
private theorem box19921_15_gram113_left_eq : splitChild? row19921Orientation.signs box19921_15_gram113_run0 0 0 1 11 (120685877188632) false = box19921_15_gram113_left := by decide +kernel

private def box19921_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram113_run0 0 0 1 11 (120685877188632) true).map Grid.toRows)
private def box19921_15_gram113_right : Option (Grid 12) := box19921_15_gram113_rightRows.map Grid.ofRows
private theorem box19921_15_gram113_right_eq : splitChild? row19921Orientation.signs box19921_15_gram113_run0 0 0 1 11 (120685877188632) true = box19921_15_gram113_right := by decide +kernel

private def box19921_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram113_left.bind (run row19921Orientation.signs 32 0xa243423143212130321043ba42a621a4a263b4212130321042a621a4a263b253a25342b12130321042a621b5a263b253a25363b1b4a1b47163a02130321021b561a4a5b3a1b371b3a0b3b25364b153b1b4a1b05161b0))).map Grid.toRows)
private def box19921_15_gram114_run0 : Option (Grid 12) := box19921_15_gram114_run0Rows.map Grid.ofRows
private theorem box19921_15_gram114_run0_eq : (box19921_15_gram113_left.bind (run row19921Orientation.signs 32 0xa243423143212130321043ba42a621a4a263b4212130321042a621a4a263b253a25342b12130321042a621b5a263b253a25363b1b4a1b47163a02130321021b561a4a5b3a1b371b3a0b3b25364b153b1b4a1b05161b0)) = box19921_15_gram114_run0 := by decide +kernel

private def box19921_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram114_run0.bind (run row19921Orientation.signs 11 0xa243423143212130321043ba42a621a4a263b4212130))).map Grid.toRows)
private def box19921_15_gram114_run32 : Option (Grid 12) := box19921_15_gram114_run32Rows.map Grid.ofRows
private theorem box19921_15_gram114_run32_eq : (box19921_15_gram114_run0.bind (run row19921Orientation.signs 11 0xa243423143212130321043ba42a621a4a263b4212130)) = box19921_15_gram114_run32 := by decide +kernel

private theorem box19921_15_gram114_run : box19921_15_gram113_left.bind (run row19921Orientation.signs 43 0xa243423143212130321043ba42a621a4a263b4212130321042a621a4a263b253a25342b12130321042a621b5a263b253a25363b1b4a1b47163a02130321021b561a4a5b3a1b371b3a0b3b25364b153b1b4a1b05161b0) = box19921_15_gram114_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0xa243423143212130321043ba42a621a4a263b4212130321042a621a4a263b253a25342b12130321042a621b5a263b253a25363b1b4a1b47163a02130321021b561a4a5b3a1b371b3a0b3b25364b153b1b4a1b05161b0 box19921_15_gram114_run0_eq (box19921_15_gram114_run32_eq)

def box19921_15_gram114 : Tree 12 := .close 43 0xa243423143212130321043ba42a621a4a263b4212130321042a621a4a263b253a25342b12130321042a621b5a263b253a25363b1b4a1b47163a02130321021b561a4a5b3a1b371b3a0b3b25364b153b1b4a1b05161b0
private theorem box19921_15_gram114_checked : box19921_15_gram114.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram114_run (by decide +kernel)

private def box19921_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram113_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram115_run0 : Option (Grid 12) := box19921_15_gram115_run0Rows.map Grid.ofRows
private theorem box19921_15_gram115_run0_eq : (box19921_15_gram113_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram115_run0 := by decide +kernel

private theorem box19921_15_gram115_run : box19921_15_gram113_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram115_run0 :=
  box19921_15_gram115_run0_eq

def box19921_15_gram115 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram115_checked : box19921_15_gram115.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram115_run (by decide +kernel)

def box19921_15_gram113 : Tree 12 := .split 22 0x60b12130321021b561a4b25364b021303210b4a1a1b36152b47121303210a3b721b5b253605253b150b1b031 1 11 (120685877188632) box19921_15_gram114 box19921_15_gram115
private theorem box19921_15_gram113_checked : box19921_15_gram113.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram113_run box19921_15_gram113_left_eq box19921_15_gram113_right_eq box19921_15_gram114_checked box19921_15_gram115_checked

private def box19921_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram112_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b2532130321086b9b9a821b5a8b3a3b782b381b3))).map Grid.toRows)
private def box19921_15_gram116_run0 : Option (Grid 12) := box19921_15_gram116_run0Rows.map Grid.ofRows
private theorem box19921_15_gram116_run0_eq : (box19921_15_gram112_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b2532130321086b9b9a821b5a8b3a3b782b381b3)) = box19921_15_gram116_run0 := by decide +kernel

private theorem box19921_15_gram116_run : box19921_15_gram112_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b2532130321086b9b9a821b5a8b3a3b782b381b3) = box19921_15_gram116_run0 :=
  box19921_15_gram116_run0_eq

private def box19921_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram116_run0 0 0 1 11 (120685877188632) false).map Grid.toRows)
private def box19921_15_gram116_left : Option (Grid 12) := box19921_15_gram116_leftRows.map Grid.ofRows
private theorem box19921_15_gram116_left_eq : splitChild? row19921Orientation.signs box19921_15_gram116_run0 0 0 1 11 (120685877188632) false = box19921_15_gram116_left := by decide +kernel

private def box19921_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram116_run0 0 0 1 11 (120685877188632) true).map Grid.toRows)
private def box19921_15_gram116_right : Option (Grid 12) := box19921_15_gram116_rightRows.map Grid.ofRows
private theorem box19921_15_gram116_right_eq : splitChild? row19921Orientation.signs box19921_15_gram116_run0 0 0 1 11 (120685877188632) true = box19921_15_gram116_right := by decide +kernel

private def box19921_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram116_left.bind (run row19921Orientation.signs 12 0x82a3a25361522130321021b5a2b3b2532130321021b5a5b3))).map Grid.toRows)
private def box19921_15_gram117_run0 : Option (Grid 12) := box19921_15_gram117_run0Rows.map Grid.ofRows
private theorem box19921_15_gram117_run0_eq : (box19921_15_gram116_left.bind (run row19921Orientation.signs 12 0x82a3a25361522130321021b5a2b3b2532130321021b5a5b3)) = box19921_15_gram117_run0 := by decide +kernel

private theorem box19921_15_gram117_run : box19921_15_gram116_left.bind (run row19921Orientation.signs 12 0x82a3a25361522130321021b5a2b3b2532130321021b5a5b3) = box19921_15_gram117_run0 :=
  box19921_15_gram117_run0_eq

private def box19921_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram117_run0 0 0 3 11 (-78958420481596) false).map Grid.toRows)
private def box19921_15_gram117_left : Option (Grid 12) := box19921_15_gram117_leftRows.map Grid.ofRows
private theorem box19921_15_gram117_left_eq : splitChild? row19921Orientation.signs box19921_15_gram117_run0 0 0 3 11 (-78958420481596) false = box19921_15_gram117_left := by decide +kernel

private def box19921_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram117_run0 0 0 3 11 (-78958420481596) true).map Grid.toRows)
private def box19921_15_gram117_right : Option (Grid 12) := box19921_15_gram117_rightRows.map Grid.ofRows
private theorem box19921_15_gram117_right_eq : splitChild? row19921Orientation.signs box19921_15_gram117_run0 0 0 3 11 (-78958420481596) true = box19921_15_gram117_right := by decide +kernel

private def box19921_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram117_left.bind (run row19921Orientation.signs 19 0x61a463b264b163b1b4a143a761a4a1b361b2b47121303210a3b7a1b521b5a5b3b253618253b1))).map Grid.toRows)
private def box19921_15_gram118_run0 : Option (Grid 12) := box19921_15_gram118_run0Rows.map Grid.ofRows
private theorem box19921_15_gram118_run0_eq : (box19921_15_gram117_left.bind (run row19921Orientation.signs 19 0x61a463b264b163b1b4a143a761a4a1b361b2b47121303210a3b7a1b521b5a5b3b253618253b1)) = box19921_15_gram118_run0 := by decide +kernel

private theorem box19921_15_gram118_run : box19921_15_gram117_left.bind (run row19921Orientation.signs 19 0x61a463b264b163b1b4a143a761a4a1b361b2b47121303210a3b7a1b521b5a5b3b253618253b1) = box19921_15_gram118_run0 :=
  box19921_15_gram118_run0_eq

private def box19921_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram118_run0 0 0 1 11 (118015009387602) false).map Grid.toRows)
private def box19921_15_gram118_left : Option (Grid 12) := box19921_15_gram118_leftRows.map Grid.ofRows
private theorem box19921_15_gram118_left_eq : splitChild? row19921Orientation.signs box19921_15_gram118_run0 0 0 1 11 (118015009387602) false = box19921_15_gram118_left := by decide +kernel

private def box19921_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram118_run0 0 0 1 11 (118015009387602) true).map Grid.toRows)
private def box19921_15_gram118_right : Option (Grid 12) := box19921_15_gram118_rightRows.map Grid.ofRows
private theorem box19921_15_gram118_right_eq : splitChild? row19921Orientation.signs box19921_15_gram118_run0 0 0 1 11 (118015009387602) true = box19921_15_gram118_right := by decide +kernel

private def box19921_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram118_left.bind (run row19921Orientation.signs 32 0x10a3a143a043a0424231403143212130321043ba42a6a263b4212130321042a621b5a263b253a25364b1b4a1213063203210a1b521b5a5b3a0b3b25353b160b1b051b031))).map Grid.toRows)
private def box19921_15_gram119_run0 : Option (Grid 12) := box19921_15_gram119_run0Rows.map Grid.ofRows
private theorem box19921_15_gram119_run0_eq : (box19921_15_gram118_left.bind (run row19921Orientation.signs 32 0x10a3a143a043a0424231403143212130321043ba42a6a263b4212130321042a621b5a263b253a25364b1b4a1213063203210a1b521b5a5b3a0b3b25353b160b1b051b031)) = box19921_15_gram119_run0 := by decide +kernel

private def box19921_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram119_run0.bind (run row19921Orientation.signs 2 0x10a3a143))).map Grid.toRows)
private def box19921_15_gram119_run32 : Option (Grid 12) := box19921_15_gram119_run32Rows.map Grid.ofRows
private theorem box19921_15_gram119_run32_eq : (box19921_15_gram119_run0.bind (run row19921Orientation.signs 2 0x10a3a143)) = box19921_15_gram119_run32 := by decide +kernel

private theorem box19921_15_gram119_run : box19921_15_gram118_left.bind (run row19921Orientation.signs 34 0x10a3a143a043a0424231403143212130321043ba42a6a263b4212130321042a621b5a263b253a25364b1b4a1213063203210a1b521b5a5b3a0b3b25353b160b1b051b031) = box19921_15_gram119_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x10a3a143a043a0424231403143212130321043ba42a6a263b4212130321042a621b5a263b253a25364b1b4a1213063203210a1b521b5a5b3a0b3b25353b160b1b051b031 box19921_15_gram119_run0_eq (box19921_15_gram119_run32_eq)

def box19921_15_gram119 : Tree 12 := .close 34 0x10a3a143a043a0424231403143212130321043ba42a6a263b4212130321042a621b5a263b253a25364b1b4a1213063203210a1b521b5a5b3a0b3b25353b160b1b051b031
private theorem box19921_15_gram119_checked : box19921_15_gram119.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram119_run (by decide +kernel)

private def box19921_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram118_right.bind (run row19921Orientation.signs 15 0xa543543243212130321042a621b543a5a263b253a25354b163b153b1b4a1))).map Grid.toRows)
private def box19921_15_gram120_run0 : Option (Grid 12) := box19921_15_gram120_run0Rows.map Grid.ofRows
private theorem box19921_15_gram120_run0_eq : (box19921_15_gram118_right.bind (run row19921Orientation.signs 15 0xa543543243212130321042a621b543a5a263b253a25354b163b153b1b4a1)) = box19921_15_gram120_run0 := by decide +kernel

private theorem box19921_15_gram120_run : box19921_15_gram118_right.bind (run row19921Orientation.signs 15 0xa543543243212130321042a621b543a5a263b253a25354b163b153b1b4a1) = box19921_15_gram120_run0 :=
  box19921_15_gram120_run0_eq

def box19921_15_gram120 : Tree 12 := .close 15 0xa543543243212130321042a621b543a5a263b253a25354b163b153b1b4a1
private theorem box19921_15_gram120_checked : box19921_15_gram120.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram120_run (by decide +kernel)

def box19921_15_gram118 : Tree 12 := .split 19 0x61a463b264b163b1b4a143a761a4a1b361b2b47121303210a3b7a1b521b5a5b3b253618253b1 1 11 (118015009387602) box19921_15_gram119 box19921_15_gram120
private theorem box19921_15_gram118_checked : box19921_15_gram118.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram118_run box19921_15_gram118_left_eq box19921_15_gram118_right_eq box19921_15_gram119_checked box19921_15_gram120_checked

private def box19921_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram117_right.bind (run row19921Orientation.signs 22 0x2130321021b561a4b25364b121303210b4a8a1b521b561a4a5b3a1b361b261828471a3b7a8b387b3b25353b1))).map Grid.toRows)
private def box19921_15_gram121_run0 : Option (Grid 12) := box19921_15_gram121_run0Rows.map Grid.ofRows
private theorem box19921_15_gram121_run0_eq : (box19921_15_gram117_right.bind (run row19921Orientation.signs 22 0x2130321021b561a4b25364b121303210b4a8a1b521b561a4a5b3a1b361b261828471a3b7a8b387b3b25353b1)) = box19921_15_gram121_run0 := by decide +kernel

private theorem box19921_15_gram121_run : box19921_15_gram117_right.bind (run row19921Orientation.signs 22 0x2130321021b561a4b25364b121303210b4a8a1b521b561a4a5b3a1b361b261828471a3b7a8b387b3b25353b1) = box19921_15_gram121_run0 :=
  box19921_15_gram121_run0_eq

private def box19921_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram121_run0 0 0 1 11 (118015009387602) false).map Grid.toRows)
private def box19921_15_gram121_left : Option (Grid 12) := box19921_15_gram121_leftRows.map Grid.ofRows
private theorem box19921_15_gram121_left_eq : splitChild? row19921Orientation.signs box19921_15_gram121_run0 0 0 1 11 (118015009387602) false = box19921_15_gram121_left := by decide +kernel

private def box19921_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram121_run0 0 0 1 11 (118015009387602) true).map Grid.toRows)
private def box19921_15_gram121_right : Option (Grid 12) := box19921_15_gram121_rightRows.map Grid.ofRows
private theorem box19921_15_gram121_right_eq : splitChild? row19921Orientation.signs box19921_15_gram121_run0 0 0 1 11 (118015009387602) true = box19921_15_gram121_right := by decide +kernel

private def box19921_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram121_left.bind (run row19921Orientation.signs 15 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1))).map Grid.toRows)
private def box19921_15_gram122_run0 : Option (Grid 12) := box19921_15_gram122_run0Rows.map Grid.ofRows
private theorem box19921_15_gram122_run0_eq : (box19921_15_gram121_left.bind (run row19921Orientation.signs 15 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1)) = box19921_15_gram122_run0 := by decide +kernel

private theorem box19921_15_gram122_run : box19921_15_gram121_left.bind (run row19921Orientation.signs 15 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1) = box19921_15_gram122_run0 :=
  box19921_15_gram122_run0_eq

def box19921_15_gram122 : Tree 12 := .close 15 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1
private theorem box19921_15_gram122_checked : box19921_15_gram122.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram122_run (by decide +kernel)

private def box19921_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram121_right.bind (run row19921Orientation.signs 32 0xa184817484b3b4a343212130321074ba43bab4a884b742a6a25364b1b4a1b4212130321042a6a1b521b561a4a5b3a2b3a1b371b3b253a25361b264b153b1b471))).map Grid.toRows)
private def box19921_15_gram123_run0 : Option (Grid 12) := box19921_15_gram123_run0Rows.map Grid.ofRows
private theorem box19921_15_gram123_run0_eq : (box19921_15_gram121_right.bind (run row19921Orientation.signs 32 0xa184817484b3b4a343212130321074ba43bab4a884b742a6a25364b1b4a1b4212130321042a6a1b521b561a4a5b3a2b3a1b371b3b253a25361b264b153b1b471)) = box19921_15_gram123_run0 := by decide +kernel

private theorem box19921_15_gram123_run : box19921_15_gram121_right.bind (run row19921Orientation.signs 32 0xa184817484b3b4a343212130321074ba43bab4a884b742a6a25364b1b4a1b4212130321042a6a1b521b561a4a5b3a2b3a1b371b3b253a25361b264b153b1b471) = box19921_15_gram123_run0 :=
  box19921_15_gram123_run0_eq

def box19921_15_gram123 : Tree 12 := .close 32 0xa184817484b3b4a343212130321074ba43bab4a884b742a6a25364b1b4a1b4212130321042a6a1b521b561a4a5b3a2b3a1b371b3b253a25361b264b153b1b471
private theorem box19921_15_gram123_checked : box19921_15_gram123.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram123_run (by decide +kernel)

def box19921_15_gram121 : Tree 12 := .split 22 0x2130321021b561a4b25364b121303210b4a8a1b521b561a4a5b3a1b361b261828471a3b7a8b387b3b25353b1 1 11 (118015009387602) box19921_15_gram122 box19921_15_gram123
private theorem box19921_15_gram121_checked : box19921_15_gram121.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram121_run box19921_15_gram121_left_eq box19921_15_gram121_right_eq box19921_15_gram122_checked box19921_15_gram123_checked

def box19921_15_gram117 : Tree 12 := .split 12 0x82a3a25361522130321021b5a2b3b2532130321021b5a5b3 3 11 (-78958420481596) box19921_15_gram118 box19921_15_gram121
private theorem box19921_15_gram117_checked : box19921_15_gram117.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram117_run box19921_15_gram117_left_eq box19921_15_gram117_right_eq box19921_15_gram118_checked box19921_15_gram121_checked

private def box19921_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram116_right.bind (run row19921Orientation.signs 27 0x64b132102130321061a463b264b163b12130321021b561b2b481b47161b06180213061a4a5b3a1b381b3b253605253b150b1b0313210))).map Grid.toRows)
private def box19921_15_gram124_run0 : Option (Grid 12) := box19921_15_gram124_run0Rows.map Grid.ofRows
private theorem box19921_15_gram124_run0_eq : (box19921_15_gram116_right.bind (run row19921Orientation.signs 27 0x64b132102130321061a463b264b163b12130321021b561b2b481b47161b06180213061a4a5b3a1b381b3b253605253b150b1b0313210)) = box19921_15_gram124_run0 := by decide +kernel

private theorem box19921_15_gram124_run : box19921_15_gram116_right.bind (run row19921Orientation.signs 27 0x64b132102130321061a463b264b163b12130321021b561b2b481b47161b06180213061a4a5b3a1b381b3b253605253b150b1b0313210) = box19921_15_gram124_run0 :=
  box19921_15_gram124_run0_eq

private def box19921_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram124_run0 0 0 3 11 (-78958420481596) false).map Grid.toRows)
private def box19921_15_gram124_left : Option (Grid 12) := box19921_15_gram124_leftRows.map Grid.ofRows
private theorem box19921_15_gram124_left_eq : splitChild? row19921Orientation.signs box19921_15_gram124_run0 0 0 3 11 (-78958420481596) false = box19921_15_gram124_left := by decide +kernel

private def box19921_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram124_run0 0 0 3 11 (-78958420481596) true).map Grid.toRows)
private def box19921_15_gram124_right : Option (Grid 12) := box19921_15_gram124_rightRows.map Grid.ofRows
private theorem box19921_15_gram124_right_eq : splitChild? row19921Orientation.signs box19921_15_gram124_run0 0 0 3 11 (-78958420481596) true = box19921_15_gram124_right := by decide +kernel

private def box19921_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram124_left.bind (run row19921Orientation.signs 18 0x724172312130321042a621a661b561a472b3a1b371b3b6a3a263b253a253653263b153b1))).map Grid.toRows)
private def box19921_15_gram125_run0 : Option (Grid 12) := box19921_15_gram125_run0Rows.map Grid.ofRows
private theorem box19921_15_gram125_run0_eq : (box19921_15_gram124_left.bind (run row19921Orientation.signs 18 0x724172312130321042a621a661b561a472b3a1b371b3b6a3a263b253a253653263b153b1)) = box19921_15_gram125_run0 := by decide +kernel

private theorem box19921_15_gram125_run : box19921_15_gram124_left.bind (run row19921Orientation.signs 18 0x724172312130321042a621a661b561a472b3a1b371b3b6a3a263b253a253653263b153b1) = box19921_15_gram125_run0 :=
  box19921_15_gram125_run0_eq

def box19921_15_gram125 : Tree 12 := .close 18 0x724172312130321042a621a661b561a472b3a1b371b3b6a3a263b253a253653263b153b1
private theorem box19921_15_gram125_checked : box19921_15_gram125.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram125_run (by decide +kernel)

private def box19921_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram124_right.bind (run row19921Orientation.signs 27 0xa543543254b1b4a143212130321042a6a1b521b543a5a1b3a263b253a25363b1547143713210a3b721b561a4a5b375b3a1b371b3b253))).map Grid.toRows)
private def box19921_15_gram126_run0 : Option (Grid 12) := box19921_15_gram126_run0Rows.map Grid.ofRows
private theorem box19921_15_gram126_run0_eq : (box19921_15_gram124_right.bind (run row19921Orientation.signs 27 0xa543543254b1b4a143212130321042a6a1b521b543a5a1b3a263b253a25363b1547143713210a3b721b561a4a5b375b3a1b371b3b253)) = box19921_15_gram126_run0 := by decide +kernel

private theorem box19921_15_gram126_run : box19921_15_gram124_right.bind (run row19921Orientation.signs 27 0xa543543254b1b4a143212130321042a6a1b521b543a5a1b3a263b253a25363b1547143713210a3b721b561a4a5b375b3a1b371b3b253) = box19921_15_gram126_run0 :=
  box19921_15_gram126_run0_eq

def box19921_15_gram126 : Tree 12 := .close 27 0xa543543254b1b4a143212130321042a6a1b521b543a5a1b3a263b253a25363b1547143713210a3b721b561a4a5b375b3a1b371b3b253
private theorem box19921_15_gram126_checked : box19921_15_gram126.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram126_run (by decide +kernel)

def box19921_15_gram124 : Tree 12 := .split 27 0x64b132102130321061a463b264b163b12130321021b561b2b481b47161b06180213061a4a5b3a1b381b3b253605253b150b1b0313210 3 11 (-78958420481596) box19921_15_gram125 box19921_15_gram126
private theorem box19921_15_gram124_checked : box19921_15_gram124.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram124_run box19921_15_gram124_left_eq box19921_15_gram124_right_eq box19921_15_gram125_checked box19921_15_gram126_checked

def box19921_15_gram116 : Tree 12 := .split 14 0x61522130321021b5b2532130321086b9b9a821b5a8b3a3b782b381b3 1 11 (120685877188632) box19921_15_gram117 box19921_15_gram124
private theorem box19921_15_gram116_checked : box19921_15_gram116.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram116_run box19921_15_gram116_left_eq box19921_15_gram116_right_eq box19921_15_gram117_checked box19921_15_gram124_checked

def box19921_15_gram112 : Tree 12 := .split 1 0x65b2 3 11 (-82433467535068) box19921_15_gram113 box19921_15_gram116
private theorem box19921_15_gram112_checked : box19921_15_gram112.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram112_run box19921_15_gram112_left_eq box19921_15_gram112_right_eq box19921_15_gram113_checked box19921_15_gram116_checked

private def box19921_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram111_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram127_run0 : Option (Grid 12) := box19921_15_gram127_run0Rows.map Grid.ofRows
private theorem box19921_15_gram127_run0_eq : (box19921_15_gram111_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram127_run0 := by decide +kernel

private theorem box19921_15_gram127_run : box19921_15_gram111_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram127_run0 :=
  box19921_15_gram127_run0_eq

def box19921_15_gram127 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram127_checked : box19921_15_gram127.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram127_run (by decide +kernel)

def box19921_15_gram111 : Tree 12 := .split 3 0xa051a175a5b3 1 11 (126027612790693) box19921_15_gram112 box19921_15_gram127
private theorem box19921_15_gram111_checked : box19921_15_gram111.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram111_run box19921_15_gram111_left_eq box19921_15_gram111_right_eq box19921_15_gram112_checked box19921_15_gram127_checked

private def box19921_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram110_right.bind (run row19921Orientation.signs 32 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b38721b587b3a3b7b38787b3b253b38787b360b26152603221303210b38721b587b3a173b25365b263b221303210a3b8b3a863a8a8b784b721b587b382b3b083b253))).map Grid.toRows)
private def box19921_15_gram128_run0 : Option (Grid 12) := box19921_15_gram128_run0Rows.map Grid.ofRows
private theorem box19921_15_gram128_run0_eq : (box19921_15_gram110_right.bind (run row19921Orientation.signs 32 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b38721b587b3a3b7b38787b3b253b38787b360b26152603221303210b38721b587b3a173b25365b263b221303210a3b8b3a863a8a8b784b721b587b382b3b083b253)) = box19921_15_gram128_run0 := by decide +kernel

private def box19921_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram128_run0.bind (run row19921Orientation.signs 32 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b387))).map Grid.toRows)
private def box19921_15_gram128_run32 : Option (Grid 12) := box19921_15_gram128_run32Rows.map Grid.ofRows
private theorem box19921_15_gram128_run32_eq : (box19921_15_gram128_run0.bind (run row19921Orientation.signs 32 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b387)) = box19921_15_gram128_run32 := by decide +kernel

private def box19921_15_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram128_run32.bind (run row19921Orientation.signs 2 0xb4a8b387))).map Grid.toRows)
private def box19921_15_gram128_run64 : Option (Grid 12) := box19921_15_gram128_run64Rows.map Grid.ofRows
private theorem box19921_15_gram128_run64_eq : (box19921_15_gram128_run32.bind (run row19921Orientation.signs 2 0xb4a8b387)) = box19921_15_gram128_run64 := by decide +kernel

private theorem box19921_15_gram128_run : box19921_15_gram110_right.bind (run row19921Orientation.signs 66 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b38721b587b3a3b7b38787b3b253b38787b360b26152603221303210b38721b587b3a173b25365b263b221303210a3b8b3a863a8a8b784b721b587b382b3b083b253) = box19921_15_gram128_run64 :=
  run_from_eq row19921Orientation.signs 32 34 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b38721b587b3a3b7b38787b3b253b38787b360b26152603221303210b38721b587b3a173b25365b263b221303210a3b8b3a863a8a8b784b721b587b382b3b083b253 box19921_15_gram128_run0_eq (run_from_eq row19921Orientation.signs 32 2 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b387 box19921_15_gram128_run32_eq (box19921_15_gram128_run64_eq))

private def box19921_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram128_run64 0 0 1 11 (126027612790693) false).map Grid.toRows)
private def box19921_15_gram128_left : Option (Grid 12) := box19921_15_gram128_leftRows.map Grid.ofRows
private theorem box19921_15_gram128_left_eq : splitChild? row19921Orientation.signs box19921_15_gram128_run64 0 0 1 11 (126027612790693) false = box19921_15_gram128_left := by decide +kernel

private def box19921_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram128_run64 0 0 1 11 (126027612790693) true).map Grid.toRows)
private def box19921_15_gram128_right : Option (Grid 12) := box19921_15_gram128_rightRows.map Grid.ofRows
private theorem box19921_15_gram128_right_eq : splitChild? row19921Orientation.signs box19921_15_gram128_run64 0 0 1 11 (126027612790693) true = box19921_15_gram128_right := by decide +kernel

private def box19921_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram128_left.bind (run row19921Orientation.signs 23 0xb4a861b2b43284712130321042a621b5a5b3a2b3b253a25364b121303210a8b7a3b743a7b387a1b521b587b361b2))).map Grid.toRows)
private def box19921_15_gram129_run0 : Option (Grid 12) := box19921_15_gram129_run0Rows.map Grid.ofRows
private theorem box19921_15_gram129_run0_eq : (box19921_15_gram128_left.bind (run row19921Orientation.signs 23 0xb4a861b2b43284712130321042a621b5a5b3a2b3b253a25364b121303210a8b7a3b743a7b387a1b521b587b361b2)) = box19921_15_gram129_run0 := by decide +kernel

private theorem box19921_15_gram129_run : box19921_15_gram128_left.bind (run row19921Orientation.signs 23 0xb4a861b2b43284712130321042a621b5a5b3a2b3b253a25364b121303210a8b7a3b743a7b387a1b521b587b361b2) = box19921_15_gram129_run0 :=
  box19921_15_gram129_run0_eq

private def box19921_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram129_run0 0 0 1 11 (120685877188632) false).map Grid.toRows)
private def box19921_15_gram129_left : Option (Grid 12) := box19921_15_gram129_leftRows.map Grid.ofRows
private theorem box19921_15_gram129_left_eq : splitChild? row19921Orientation.signs box19921_15_gram129_run0 0 0 1 11 (120685877188632) false = box19921_15_gram129_left := by decide +kernel

private def box19921_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram129_run0 0 0 1 11 (120685877188632) true).map Grid.toRows)
private def box19921_15_gram129_right : Option (Grid 12) := box19921_15_gram129_rightRows.map Grid.ofRows
private theorem box19921_15_gram129_right_eq : splitChild? row19921Orientation.signs box19921_15_gram129_run0 0 0 1 11 (120685877188632) true = box19921_15_gram129_right := by decide +kernel

private def box19921_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram129_left.bind (run row19921Orientation.signs 16 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b13210))).map Grid.toRows)
private def box19921_15_gram130_run0 : Option (Grid 12) := box19921_15_gram130_run0Rows.map Grid.ofRows
private theorem box19921_15_gram130_run0_eq : (box19921_15_gram129_left.bind (run row19921Orientation.signs 16 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b13210)) = box19921_15_gram130_run0 := by decide +kernel

private theorem box19921_15_gram130_run : box19921_15_gram129_left.bind (run row19921Orientation.signs 16 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b13210) = box19921_15_gram130_run0 :=
  box19921_15_gram130_run0_eq

def box19921_15_gram130 : Tree 12 := .close 16 0xa34143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b13210
private theorem box19921_15_gram130_checked : box19921_15_gram130.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram130_run (by decide +kernel)

private def box19921_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram129_right.bind (run row19921Orientation.signs 28 0x4062604264b160b142314031432143bab4a884b7605265b1b4212130321042a621b561a4a2b3a1b3b253a25361b264b153b150b1b471b031))).map Grid.toRows)
private def box19921_15_gram131_run0 : Option (Grid 12) := box19921_15_gram131_run0Rows.map Grid.ofRows
private theorem box19921_15_gram131_run0_eq : (box19921_15_gram129_right.bind (run row19921Orientation.signs 28 0x4062604264b160b142314031432143bab4a884b7605265b1b4212130321042a621b561a4a2b3a1b3b253a25361b264b153b150b1b471b031)) = box19921_15_gram131_run0 := by decide +kernel

private theorem box19921_15_gram131_run : box19921_15_gram129_right.bind (run row19921Orientation.signs 28 0x4062604264b160b142314031432143bab4a884b7605265b1b4212130321042a621b561a4a2b3a1b3b253a25361b264b153b150b1b471b031) = box19921_15_gram131_run0 :=
  box19921_15_gram131_run0_eq

def box19921_15_gram131 : Tree 12 := .close 28 0x4062604264b160b142314031432143bab4a884b7605265b1b4212130321042a621b561a4a2b3a1b3b253a25361b264b153b150b1b471b031
private theorem box19921_15_gram131_checked : box19921_15_gram131.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram131_run (by decide +kernel)

def box19921_15_gram129 : Tree 12 := .split 23 0xb4a861b2b43284712130321042a621b5a5b3a2b3b253a25364b121303210a8b7a3b743a7b387a1b521b587b361b2 1 11 (120685877188632) box19921_15_gram130 box19921_15_gram131
private theorem box19921_15_gram129_checked : box19921_15_gram129.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram129_run box19921_15_gram129_left_eq box19921_15_gram129_right_eq box19921_15_gram130_checked box19921_15_gram131_checked

private def box19921_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram128_right.bind (run row19921Orientation.signs 32 0x216561a421a4a1b365a3a2636152653265b164b163b153b142b1b4a161b021303210b38721b642a661a487b3a5b3a2b3a1b3b253a25361b260b26152653263b153b1b051b03164b0))).map Grid.toRows)
private def box19921_15_gram132_run0 : Option (Grid 12) := box19921_15_gram132_run0Rows.map Grid.ofRows
private theorem box19921_15_gram132_run0_eq : (box19921_15_gram128_right.bind (run row19921Orientation.signs 32 0x216561a421a4a1b365a3a2636152653265b164b163b153b142b1b4a161b021303210b38721b642a661a487b3a5b3a2b3a1b3b253a25361b260b26152653263b153b1b051b03164b0)) = box19921_15_gram132_run0 := by decide +kernel

private def box19921_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram132_run0.bind (run row19921Orientation.signs 4 0x216561a421a4a1b3))).map Grid.toRows)
private def box19921_15_gram132_run32 : Option (Grid 12) := box19921_15_gram132_run32Rows.map Grid.ofRows
private theorem box19921_15_gram132_run32_eq : (box19921_15_gram132_run0.bind (run row19921Orientation.signs 4 0x216561a421a4a1b3)) = box19921_15_gram132_run32 := by decide +kernel

private theorem box19921_15_gram132_run : box19921_15_gram128_right.bind (run row19921Orientation.signs 36 0x216561a421a4a1b365a3a2636152653265b164b163b153b142b1b4a161b021303210b38721b642a661a487b3a5b3a2b3a1b3b253a25361b260b26152653263b153b1b051b03164b0) = box19921_15_gram132_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0x216561a421a4a1b365a3a2636152653265b164b163b153b142b1b4a161b021303210b38721b642a661a487b3a5b3a2b3a1b3b253a25361b260b26152653263b153b1b051b03164b0 box19921_15_gram132_run0_eq (box19921_15_gram132_run32_eq)

def box19921_15_gram132 : Tree 12 := .close 36 0x216561a421a4a1b365a3a2636152653265b164b163b153b142b1b4a161b021303210b38721b642a661a487b3a5b3a2b3a1b3b253a25361b260b26152653263b153b1b051b03164b0
private theorem box19921_15_gram132_checked : box19921_15_gram132.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram132_run (by decide +kernel)

def box19921_15_gram128 : Tree 12 := .split 66 0xb4a8b38787b361826032b38721b561a487b381b382a3b253a25363b2847164b02130321086b9b9a8b4a8a8b7a3b7b387a1b521b587b3a5b3a2b381b3b25321303210b38721b587b3a3b7b38787b3b253b38787b360b26152603221303210b38721b587b3a173b25365b263b221303210a3b8b3a863a8a8b784b721b587b382b3b083b253 1 11 (126027612790693) box19921_15_gram129 box19921_15_gram132
private theorem box19921_15_gram128_checked : box19921_15_gram128.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram128_run box19921_15_gram128_left_eq box19921_15_gram128_right_eq box19921_15_gram129_checked box19921_15_gram132_checked

def box19921_15_gram110 : Tree 12 := .split 2 0x42b1b051 3 11 (-75483373428124) box19921_15_gram111 box19921_15_gram128
private theorem box19921_15_gram110_checked : box19921_15_gram110.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram110_run box19921_15_gram110_left_eq box19921_15_gram110_right_eq box19921_15_gram111_checked box19921_15_gram128_checked

private def box19921_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram109_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1))).map Grid.toRows)
private def box19921_15_gram133_run0 : Option (Grid 12) := box19921_15_gram133_run0Rows.map Grid.ofRows
private theorem box19921_15_gram133_run0_eq : (box19921_15_gram109_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1)) = box19921_15_gram133_run0 := by decide +kernel

private theorem box19921_15_gram133_run : box19921_15_gram109_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1) = box19921_15_gram133_run0 :=
  box19921_15_gram133_run0_eq

def box19921_15_gram133 : Tree 12 := .close 4 0xb031b3a8a8b787b1
private theorem box19921_15_gram133_checked : box19921_15_gram133.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram133_run (by decide +kernel)

def box19921_15_gram109 : Tree 12 := .split 3 0x72a3b253a3b7 1 11 (136711083994814) box19921_15_gram110 box19921_15_gram133
private theorem box19921_15_gram109_checked : box19921_15_gram109.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram109_run box19921_15_gram109_left_eq box19921_15_gram109_right_eq box19921_15_gram110_checked box19921_15_gram133_checked

def box19921_15_gram107 : Tree 12 := .split 0 0x0 3 11 (-89383561642011) box19921_15_gram108 box19921_15_gram109
private theorem box19921_15_gram107_checked : box19921_15_gram107.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram107_run box19921_15_gram107_left_eq box19921_15_gram107_right_eq box19921_15_gram108_checked box19921_15_gram109_checked

private def box19921_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram106_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram134_run0 : Option (Grid 12) := box19921_15_gram134_run0Rows.map Grid.ofRows
private theorem box19921_15_gram134_run0_eq : (box19921_15_gram106_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram134_run0 := by decide +kernel

private theorem box19921_15_gram134_run : box19921_15_gram106_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram134_run0 :=
  box19921_15_gram134_run0_eq

def box19921_15_gram134 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram134_checked : box19921_15_gram134.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram134_run (by decide +kernel)

def box19921_15_gram106 : Tree 12 := .split 10 0x4251502121303210215321303210215321303210 1 11 (158078026403057) box19921_15_gram107 box19921_15_gram134
theorem box19921_15_gram106_checked : box19921_15_gram106.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram106_run box19921_15_gram106_left_eq box19921_15_gram106_right_eq box19921_15_gram107_checked box19921_15_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
