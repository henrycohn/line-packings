module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

/-! # Gram checks for row 19921 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram0_right.bind (run row19921Orientation.signs 9 0x321021536052502121303210215321303210))).map Grid.toRows)
private def box19921_13_gram46_run0 : Option (Grid 12) := box19921_13_gram46_run0Rows.map Grid.ofRows
private theorem box19921_13_gram46_run0_eq : (box19921_13_gram0_right.bind (run row19921Orientation.signs 9 0x321021536052502121303210215321303210)) = box19921_13_gram46_run0 := by decide +kernel

private theorem box19921_13_gram46_run : box19921_13_gram0_right.bind (run row19921Orientation.signs 9 0x321021536052502121303210215321303210) = box19921_13_gram46_run0 :=
  box19921_13_gram46_run0_eq

private def box19921_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram46_run0 0 0 1 11 (158974129434860) false).map Grid.toRows)
private def box19921_13_gram46_left : Option (Grid 12) := box19921_13_gram46_leftRows.map Grid.ofRows
private theorem box19921_13_gram46_left_eq : splitChild? row19921Orientation.signs box19921_13_gram46_run0 0 0 1 11 (158974129434860) false = box19921_13_gram46_left := by decide +kernel

private def box19921_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram46_run0 0 0 1 11 (158974129434860) true).map Grid.toRows)
private def box19921_13_gram46_right : Option (Grid 12) := box19921_13_gram46_rightRows.map Grid.ofRows
private theorem box19921_13_gram46_right_eq : splitChild? row19921Orientation.signs box19921_13_gram46_run0 0 0 1 11 (158974129434860) true = box19921_13_gram46_right := by decide +kernel

private theorem box19921_13_gram47_run : box19921_13_gram46_left.bind (run row19921Orientation.signs 0 0x0) = box19921_13_gram46_left :=
  run_from_zero row19921Orientation.signs 0 box19921_13_gram46_left

private def box19921_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram46_left 0 0 3 11 (-87762685910392) false).map Grid.toRows)
private def box19921_13_gram47_left : Option (Grid 12) := box19921_13_gram47_leftRows.map Grid.ofRows
private theorem box19921_13_gram47_left_eq : splitChild? row19921Orientation.signs box19921_13_gram46_left 0 0 3 11 (-87762685910392) false = box19921_13_gram47_left := by decide +kernel

private def box19921_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram46_left 0 0 3 11 (-87762685910392) true).map Grid.toRows)
private def box19921_13_gram47_right : Option (Grid 12) := box19921_13_gram47_rightRows.map Grid.ofRows
private theorem box19921_13_gram47_right_eq : splitChild? row19921Orientation.signs box19921_13_gram46_left 0 0 3 11 (-87762685910392) true = box19921_13_gram47_right := by decide +kernel

private def box19921_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram47_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_13_gram48_run0 : Option (Grid 12) := box19921_13_gram48_run0Rows.map Grid.ofRows
private theorem box19921_13_gram48_run0_eq : (box19921_13_gram47_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_13_gram48_run0 := by decide +kernel

private theorem box19921_13_gram48_run : box19921_13_gram47_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_13_gram48_run0 :=
  box19921_13_gram48_run0_eq

def box19921_13_gram48 : Tree 12 := .close 1 0xb031
private theorem box19921_13_gram48_checked : box19921_13_gram48.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram48_run (by decide +kernel)

private def box19921_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram47_right.bind (run row19921Orientation.signs 5 0x72a363b8a3b7a2b3b253))).map Grid.toRows)
private def box19921_13_gram49_run0 : Option (Grid 12) := box19921_13_gram49_run0Rows.map Grid.ofRows
private theorem box19921_13_gram49_run0_eq : (box19921_13_gram47_right.bind (run row19921Orientation.signs 5 0x72a363b8a3b7a2b3b253)) = box19921_13_gram49_run0 := by decide +kernel

private theorem box19921_13_gram49_run : box19921_13_gram47_right.bind (run row19921Orientation.signs 5 0x72a363b8a3b7a2b3b253) = box19921_13_gram49_run0 :=
  box19921_13_gram49_run0_eq

private def box19921_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram49_run0 0 0 1 11 (137092156546104) false).map Grid.toRows)
private def box19921_13_gram49_left : Option (Grid 12) := box19921_13_gram49_leftRows.map Grid.ofRows
private theorem box19921_13_gram49_left_eq : splitChild? row19921Orientation.signs box19921_13_gram49_run0 0 0 1 11 (137092156546104) false = box19921_13_gram49_left := by decide +kernel

private def box19921_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram49_run0 0 0 1 11 (137092156546104) true).map Grid.toRows)
private def box19921_13_gram49_right : Option (Grid 12) := box19921_13_gram49_rightRows.map Grid.ofRows
private theorem box19921_13_gram49_right_eq : splitChild? row19921Orientation.signs box19921_13_gram49_run0 0 0 1 11 (137092156546104) true = box19921_13_gram49_right := by decide +kernel

private def box19921_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram49_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_13_gram50_run0 : Option (Grid 12) := box19921_13_gram50_run0Rows.map Grid.ofRows
private theorem box19921_13_gram50_run0_eq : (box19921_13_gram49_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_13_gram50_run0 := by decide +kernel

private theorem box19921_13_gram50_run : box19921_13_gram49_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_13_gram50_run0 :=
  box19921_13_gram50_run0_eq

private def box19921_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram50_run0 0 0 3 11 (-73686053206437) false).map Grid.toRows)
private def box19921_13_gram50_left : Option (Grid 12) := box19921_13_gram50_leftRows.map Grid.ofRows
private theorem box19921_13_gram50_left_eq : splitChild? row19921Orientation.signs box19921_13_gram50_run0 0 0 3 11 (-73686053206437) false = box19921_13_gram50_left := by decide +kernel

private def box19921_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram50_run0 0 0 3 11 (-73686053206437) true).map Grid.toRows)
private def box19921_13_gram50_right : Option (Grid 12) := box19921_13_gram50_rightRows.map Grid.ofRows
private theorem box19921_13_gram50_right_eq : splitChild? row19921Orientation.signs box19921_13_gram50_run0 0 0 3 11 (-73686053206437) true = box19921_13_gram50_right := by decide +kernel

private def box19921_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram50_left.bind (run row19921Orientation.signs 10 0x615286b9b9a864a8a8b365b27081a3b781b3b253))).map Grid.toRows)
private def box19921_13_gram51_run0 : Option (Grid 12) := box19921_13_gram51_run0Rows.map Grid.ofRows
private theorem box19921_13_gram51_run0_eq : (box19921_13_gram50_left.bind (run row19921Orientation.signs 10 0x615286b9b9a864a8a8b365b27081a3b781b3b253)) = box19921_13_gram51_run0 := by decide +kernel

private theorem box19921_13_gram51_run : box19921_13_gram50_left.bind (run row19921Orientation.signs 10 0x615286b9b9a864a8a8b365b27081a3b781b3b253) = box19921_13_gram51_run0 :=
  box19921_13_gram51_run0_eq

private def box19921_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram51_run0 0 0 1 11 (126151170101726) false).map Grid.toRows)
private def box19921_13_gram51_left : Option (Grid 12) := box19921_13_gram51_leftRows.map Grid.ofRows
private theorem box19921_13_gram51_left_eq : splitChild? row19921Orientation.signs box19921_13_gram51_run0 0 0 1 11 (126151170101726) false = box19921_13_gram51_left := by decide +kernel

private def box19921_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram51_run0 0 0 1 11 (126151170101726) true).map Grid.toRows)
private def box19921_13_gram51_right : Option (Grid 12) := box19921_13_gram51_rightRows.map Grid.ofRows
private theorem box19921_13_gram51_right_eq : splitChild? row19921Orientation.signs box19921_13_gram51_run0 0 0 1 11 (126151170101726) true = box19921_13_gram51_right := by decide +kernel

private def box19921_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram51_left.bind (run row19921Orientation.signs 2 0x213021b5))).map Grid.toRows)
private def box19921_13_gram52_run0 : Option (Grid 12) := box19921_13_gram52_run0Rows.map Grid.ofRows
private theorem box19921_13_gram52_run0_eq : (box19921_13_gram51_left.bind (run row19921Orientation.signs 2 0x213021b5)) = box19921_13_gram52_run0 := by decide +kernel

private theorem box19921_13_gram52_run : box19921_13_gram51_left.bind (run row19921Orientation.signs 2 0x213021b5) = box19921_13_gram52_run0 :=
  box19921_13_gram52_run0_eq

private def box19921_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram52_run0 0 0 3 11 (-80724369558415) false).map Grid.toRows)
private def box19921_13_gram52_left : Option (Grid 12) := box19921_13_gram52_leftRows.map Grid.ofRows
private theorem box19921_13_gram52_left_eq : splitChild? row19921Orientation.signs box19921_13_gram52_run0 0 0 3 11 (-80724369558415) false = box19921_13_gram52_left := by decide +kernel

private def box19921_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram52_run0 0 0 3 11 (-80724369558415) true).map Grid.toRows)
private def box19921_13_gram52_right : Option (Grid 12) := box19921_13_gram52_rightRows.map Grid.ofRows
private theorem box19921_13_gram52_right_eq : splitChild? row19921Orientation.signs box19921_13_gram52_run0 0 0 3 11 (-80724369558415) true = box19921_13_gram52_right := by decide +kernel

private def box19921_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram52_left.bind (run row19921Orientation.signs 25 0x63b2321021b561a4b25364b0b480603221303210a1b361b3807363b2a3b7a1b521b587b3a5b381b370b3b25353b1b0313210))).map Grid.toRows)
private def box19921_13_gram53_run0 : Option (Grid 12) := box19921_13_gram53_run0Rows.map Grid.ofRows
private theorem box19921_13_gram53_run0_eq : (box19921_13_gram52_left.bind (run row19921Orientation.signs 25 0x63b2321021b561a4b25364b0b480603221303210a1b361b3807363b2a3b7a1b521b587b3a5b381b370b3b25353b1b0313210)) = box19921_13_gram53_run0 := by decide +kernel

private theorem box19921_13_gram53_run : box19921_13_gram52_left.bind (run row19921Orientation.signs 25 0x63b2321021b561a4b25364b0b480603221303210a1b361b3807363b2a3b7a1b521b587b3a5b381b370b3b25353b1b0313210) = box19921_13_gram53_run0 :=
  box19921_13_gram53_run0_eq

private def box19921_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram53_run0 0 0 1 11 (120680676879537) false).map Grid.toRows)
private def box19921_13_gram53_left : Option (Grid 12) := box19921_13_gram53_leftRows.map Grid.ofRows
private theorem box19921_13_gram53_left_eq : splitChild? row19921Orientation.signs box19921_13_gram53_run0 0 0 1 11 (120680676879537) false = box19921_13_gram53_left := by decide +kernel

private def box19921_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram53_run0 0 0 1 11 (120680676879537) true).map Grid.toRows)
private def box19921_13_gram53_right : Option (Grid 12) := box19921_13_gram53_rightRows.map Grid.ofRows
private theorem box19921_13_gram53_right_eq : splitChild? row19921Orientation.signs box19921_13_gram53_run0 0 0 1 11 (120680676879537) true = box19921_13_gram53_right := by decide +kernel

private def box19921_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram53_left.bind (run row19921Orientation.signs 30 0x321021b52130321061a4b25363b264b12130321021b5b25361b254b161b0b4806180213061203210a1b521b5a5b3b253605253b160b150b1b051b031))).map Grid.toRows)
private def box19921_13_gram54_run0 : Option (Grid 12) := box19921_13_gram54_run0Rows.map Grid.ofRows
private theorem box19921_13_gram54_run0_eq : (box19921_13_gram53_left.bind (run row19921Orientation.signs 30 0x321021b52130321061a4b25363b264b12130321021b5b25361b254b161b0b4806180213061203210a1b521b5a5b3b253605253b160b150b1b051b031)) = box19921_13_gram54_run0 := by decide +kernel

private theorem box19921_13_gram54_run : box19921_13_gram53_left.bind (run row19921Orientation.signs 30 0x321021b52130321061a4b25363b264b12130321021b5b25361b254b161b0b4806180213061203210a1b521b5a5b3b253605253b160b150b1b051b031) = box19921_13_gram54_run0 :=
  box19921_13_gram54_run0_eq

private def box19921_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram54_run0 0 0 3 11 (-84243527734404) false).map Grid.toRows)
private def box19921_13_gram54_left : Option (Grid 12) := box19921_13_gram54_leftRows.map Grid.ofRows
private theorem box19921_13_gram54_left_eq : splitChild? row19921Orientation.signs box19921_13_gram54_run0 0 0 3 11 (-84243527734404) false = box19921_13_gram54_left := by decide +kernel

private def box19921_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram54_run0 0 0 3 11 (-84243527734404) true).map Grid.toRows)
private def box19921_13_gram54_right : Option (Grid 12) := box19921_13_gram54_rightRows.map Grid.ofRows
private theorem box19921_13_gram54_right_eq : splitChild? row19921Orientation.signs box19921_13_gram54_run0 0 0 3 11 (-84243527734404) true = box19921_13_gram54_right := by decide +kernel

private def box19921_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram54_left.bind (run row19921Orientation.signs 23 0xa43242b1b4a1a2414231432121303210a3b742a621a661b543a561a4a5b3a1b3b6a3a263b253a253653263b153b1))).map Grid.toRows)
private def box19921_13_gram55_run0 : Option (Grid 12) := box19921_13_gram55_run0Rows.map Grid.ofRows
private theorem box19921_13_gram55_run0_eq : (box19921_13_gram54_left.bind (run row19921Orientation.signs 23 0xa43242b1b4a1a2414231432121303210a3b742a621a661b543a561a4a5b3a1b3b6a3a263b253a253653263b153b1)) = box19921_13_gram55_run0 := by decide +kernel

private theorem box19921_13_gram55_run : box19921_13_gram54_left.bind (run row19921Orientation.signs 23 0xa43242b1b4a1a2414231432121303210a3b742a621a661b543a561a4a5b3a1b3b6a3a263b253a253653263b153b1) = box19921_13_gram55_run0 :=
  box19921_13_gram55_run0_eq

def box19921_13_gram55 : Tree 12 := .close 23 0xa43242b1b4a1a2414231432121303210a3b742a621a661b543a561a4a5b3a1b3b6a3a263b253a253653263b153b1
private theorem box19921_13_gram55_checked : box19921_13_gram55.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram55_run (by decide +kernel)

private def box19921_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram54_right.bind (run row19921Orientation.signs 25 0x43212130321043ba42a621a6a1b4a26363b1b4a1b421213042a661a4a1b3a263b253a25363b13210a3b7a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_13_gram56_run0 : Option (Grid 12) := box19921_13_gram56_run0Rows.map Grid.ofRows
private theorem box19921_13_gram56_run0_eq : (box19921_13_gram54_right.bind (run row19921Orientation.signs 25 0x43212130321043ba42a621a6a1b4a26363b1b4a1b421213042a661a4a1b3a263b253a25363b13210a3b7a1b521b5a5b3b253)) = box19921_13_gram56_run0 := by decide +kernel

private theorem box19921_13_gram56_run : box19921_13_gram54_right.bind (run row19921Orientation.signs 25 0x43212130321043ba42a621a6a1b4a26363b1b4a1b421213042a661a4a1b3a263b253a25363b13210a3b7a1b521b5a5b3b253) = box19921_13_gram56_run0 :=
  box19921_13_gram56_run0_eq

def box19921_13_gram56 : Tree 12 := .close 25 0x43212130321043ba42a621a6a1b4a26363b1b4a1b421213042a661a4a1b3a263b253a25363b13210a3b7a1b521b5a5b3b253
private theorem box19921_13_gram56_checked : box19921_13_gram56.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram56_run (by decide +kernel)

def box19921_13_gram54 : Tree 12 := .split 30 0x321021b52130321061a4b25363b264b12130321021b5b25361b254b161b0b4806180213061203210a1b521b5a5b3b253605253b160b150b1b051b031 3 11 (-84243527734404) box19921_13_gram55 box19921_13_gram56
private theorem box19921_13_gram54_checked : box19921_13_gram54.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram54_run box19921_13_gram54_left_eq box19921_13_gram54_right_eq box19921_13_gram55_checked box19921_13_gram56_checked

private def box19921_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram53_right.bind (run row19921Orientation.signs 20 0x504254b142b140b1b4a1b42042a6647575b3a1b376a3a263b253a253653254b163b153b150b1b031))).map Grid.toRows)
private def box19921_13_gram57_run0 : Option (Grid 12) := box19921_13_gram57_run0Rows.map Grid.ofRows
private theorem box19921_13_gram57_run0_eq : (box19921_13_gram53_right.bind (run row19921Orientation.signs 20 0x504254b142b140b1b4a1b42042a6647575b3a1b376a3a263b253a253653254b163b153b150b1b031)) = box19921_13_gram57_run0 := by decide +kernel

private theorem box19921_13_gram57_run : box19921_13_gram53_right.bind (run row19921Orientation.signs 20 0x504254b142b140b1b4a1b42042a6647575b3a1b376a3a263b253a253653254b163b153b150b1b031) = box19921_13_gram57_run0 :=
  box19921_13_gram57_run0_eq

def box19921_13_gram57 : Tree 12 := .close 20 0x504254b142b140b1b4a1b42042a6647575b3a1b376a3a263b253a253653254b163b153b150b1b031
private theorem box19921_13_gram57_checked : box19921_13_gram57.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram57_run (by decide +kernel)

def box19921_13_gram53 : Tree 12 := .split 25 0x63b2321021b561a4b25364b0b480603221303210a1b361b3807363b2a3b7a1b521b587b3a5b381b370b3b25353b1b0313210 1 11 (120680676879537) box19921_13_gram54 box19921_13_gram57
private theorem box19921_13_gram53_checked : box19921_13_gram53.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram53_run box19921_13_gram53_left_eq box19921_13_gram53_right_eq box19921_13_gram54_checked box19921_13_gram57_checked

private def box19921_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram52_right.bind (run row19921Orientation.signs 14 0x61722130321072b3a1b376a3b25363b221303210a3b721b5b2533210))).map Grid.toRows)
private def box19921_13_gram58_run0 : Option (Grid 12) := box19921_13_gram58_run0Rows.map Grid.ofRows
private theorem box19921_13_gram58_run0_eq : (box19921_13_gram52_right.bind (run row19921Orientation.signs 14 0x61722130321072b3a1b376a3b25363b221303210a3b721b5b2533210)) = box19921_13_gram58_run0 := by decide +kernel

private theorem box19921_13_gram58_run : box19921_13_gram52_right.bind (run row19921Orientation.signs 14 0x61722130321072b3a1b376a3b25363b221303210a3b721b5b2533210) = box19921_13_gram58_run0 :=
  box19921_13_gram58_run0_eq

private def box19921_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram58_run0 0 0 1 11 (120680676879537) false).map Grid.toRows)
private def box19921_13_gram58_left : Option (Grid 12) := box19921_13_gram58_leftRows.map Grid.ofRows
private theorem box19921_13_gram58_left_eq : splitChild? row19921Orientation.signs box19921_13_gram58_run0 0 0 1 11 (120680676879537) false = box19921_13_gram58_left := by decide +kernel

private def box19921_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram58_run0 0 0 1 11 (120680676879537) true).map Grid.toRows)
private def box19921_13_gram58_right : Option (Grid 12) := box19921_13_gram58_rightRows.map Grid.ofRows
private theorem box19921_13_gram58_right_eq : splitChild? row19921Orientation.signs box19921_13_gram58_run0 0 0 1 11 (120680676879537) true = box19921_13_gram58_right := by decide +kernel

private def box19921_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram58_left.bind (run row19921Orientation.signs 11 0x64b1321021b561a4b25361b2b4802130321021b5b051))).map Grid.toRows)
private def box19921_13_gram59_run0 : Option (Grid 12) := box19921_13_gram59_run0Rows.map Grid.ofRows
private theorem box19921_13_gram59_run0_eq : (box19921_13_gram58_left.bind (run row19921Orientation.signs 11 0x64b1321021b561a4b25361b2b4802130321021b5b051)) = box19921_13_gram59_run0 := by decide +kernel

private theorem box19921_13_gram59_run : box19921_13_gram58_left.bind (run row19921Orientation.signs 11 0x64b1321021b561a4b25361b2b4802130321021b5b051) = box19921_13_gram59_run0 :=
  box19921_13_gram59_run0_eq

private def box19921_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram59_run0 0 0 3 11 (-77205211382426) false).map Grid.toRows)
private def box19921_13_gram59_left : Option (Grid 12) := box19921_13_gram59_leftRows.map Grid.ofRows
private theorem box19921_13_gram59_left_eq : splitChild? row19921Orientation.signs box19921_13_gram59_run0 0 0 3 11 (-77205211382426) false = box19921_13_gram59_left := by decide +kernel

private def box19921_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram59_run0 0 0 3 11 (-77205211382426) true).map Grid.toRows)
private def box19921_13_gram59_right : Option (Grid 12) := box19921_13_gram59_rightRows.map Grid.ofRows
private theorem box19921_13_gram59_right_eq : splitChild? row19921Orientation.signs box19921_13_gram59_run0 0 0 3 11 (-77205211382426) true = box19921_13_gram59_right := by decide +kernel

private def box19921_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram59_left.bind (run row19921Orientation.signs 32 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253605265b164b1b961b2614231b4802130321021b561a4a8b3a1b38073b253a25361b264b150b1b48021303210a3b7a1b521b587b3a5b381b370b3b073b25353b1))).map Grid.toRows)
private def box19921_13_gram60_run0 : Option (Grid 12) := box19921_13_gram60_run0Rows.map Grid.ofRows
private theorem box19921_13_gram60_run0_eq : (box19921_13_gram59_left.bind (run row19921Orientation.signs 32 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253605265b164b1b961b2614231b4802130321021b561a4a8b3a1b38073b253a25361b264b150b1b48021303210a3b7a1b521b587b3a5b381b370b3b073b25353b1)) = box19921_13_gram60_run0 := by decide +kernel

private def box19921_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram60_run0.bind (run row19921Orientation.signs 20 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253))).map Grid.toRows)
private def box19921_13_gram60_run32 : Option (Grid 12) := box19921_13_gram60_run32Rows.map Grid.ofRows
private theorem box19921_13_gram60_run32_eq : (box19921_13_gram60_run0.bind (run row19921Orientation.signs 20 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253)) = box19921_13_gram60_run32 := by decide +kernel

private theorem box19921_13_gram60_run : box19921_13_gram59_left.bind (run row19921Orientation.signs 52 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253605265b164b1b961b2614231b4802130321021b561a4a8b3a1b38073b253a25361b264b150b1b48021303210a3b7a1b521b587b3a5b381b370b3b073b25353b1) = box19921_13_gram60_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253605265b164b1b961b2614231b4802130321021b561a4a8b3a1b38073b253a25361b264b150b1b48021303210a3b7a1b521b587b3a5b381b370b3b073b25353b1 box19921_13_gram60_run0_eq (box19921_13_gram60_run32_eq)

def box19921_13_gram60 : Tree 12 := .close 52 0x4062604264b160814231403143212130321043ba86b9b4a884b7b4212130321042a621b5a2b3b253605265b164b1b961b2614231b4802130321021b561a4a8b3a1b38073b253a25361b264b150b1b48021303210a3b7a1b521b587b3a5b381b370b3b073b25353b1
private theorem box19921_13_gram60_checked : box19921_13_gram60.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram60_run (by decide +kernel)

private def box19921_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram59_right.bind (run row19921Orientation.signs 23 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b370b3b25353b1b031))).map Grid.toRows)
private def box19921_13_gram61_run0 : Option (Grid 12) := box19921_13_gram61_run0Rows.map Grid.ofRows
private theorem box19921_13_gram61_run0_eq : (box19921_13_gram59_right.bind (run row19921Orientation.signs 23 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b370b3b25353b1b031)) = box19921_13_gram61_run0 := by decide +kernel

private theorem box19921_13_gram61_run : box19921_13_gram59_right.bind (run row19921Orientation.signs 23 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b370b3b25353b1b031) = box19921_13_gram61_run0 :=
  box19921_13_gram61_run0_eq

def box19921_13_gram61 : Tree 12 := .close 23 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b370b3b25353b1b031
private theorem box19921_13_gram61_checked : box19921_13_gram61.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram61_run (by decide +kernel)

def box19921_13_gram59 : Tree 12 := .split 11 0x64b1321021b561a4b25361b2b4802130321021b5b051 3 11 (-77205211382426) box19921_13_gram60 box19921_13_gram61
private theorem box19921_13_gram59_checked : box19921_13_gram59.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram59_run box19921_13_gram59_left_eq box19921_13_gram59_right_eq box19921_13_gram60_checked box19921_13_gram61_checked

private def box19921_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram58_right.bind (run row19921Orientation.signs 24 0x65b1321021b5b25361b22130321061a4b25364b154b1b48021303210a1b521b561a4a5b3a1b3b25361b253b1b0513210))).map Grid.toRows)
private def box19921_13_gram62_run0 : Option (Grid 12) := box19921_13_gram62_run0Rows.map Grid.ofRows
private theorem box19921_13_gram62_run0_eq : (box19921_13_gram58_right.bind (run row19921Orientation.signs 24 0x65b1321021b5b25361b22130321061a4b25364b154b1b48021303210a1b521b561a4a5b3a1b3b25361b253b1b0513210)) = box19921_13_gram62_run0 := by decide +kernel

private theorem box19921_13_gram62_run : box19921_13_gram58_right.bind (run row19921Orientation.signs 24 0x65b1321021b5b25361b22130321061a4b25364b154b1b48021303210a1b521b561a4a5b3a1b3b25361b253b1b0513210) = box19921_13_gram62_run0 :=
  box19921_13_gram62_run0_eq

private def box19921_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram62_run0 0 0 3 11 (-77205211382426) false).map Grid.toRows)
private def box19921_13_gram62_left : Option (Grid 12) := box19921_13_gram62_leftRows.map Grid.ofRows
private theorem box19921_13_gram62_left_eq : splitChild? row19921Orientation.signs box19921_13_gram62_run0 0 0 3 11 (-77205211382426) false = box19921_13_gram62_left := by decide +kernel

private def box19921_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram62_run0 0 0 3 11 (-77205211382426) true).map Grid.toRows)
private def box19921_13_gram62_right : Option (Grid 12) := box19921_13_gram62_rightRows.map Grid.ofRows
private theorem box19921_13_gram62_right_eq : splitChild? row19921Orientation.signs box19921_13_gram62_run0 0 0 3 11 (-77205211382426) true = box19921_13_gram62_right := by decide +kernel

private def box19921_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram62_left.bind (run row19921Orientation.signs 25 0x504254b1b4a14271403143212130321021b642a6a1b543a561a4a5b3a1b371b3b6a3a263b253a253635263b153b150b1b031))).map Grid.toRows)
private def box19921_13_gram63_run0 : Option (Grid 12) := box19921_13_gram63_run0Rows.map Grid.ofRows
private theorem box19921_13_gram63_run0_eq : (box19921_13_gram62_left.bind (run row19921Orientation.signs 25 0x504254b1b4a14271403143212130321021b642a6a1b543a561a4a5b3a1b371b3b6a3a263b253a253635263b153b150b1b031)) = box19921_13_gram63_run0 := by decide +kernel

private theorem box19921_13_gram63_run : box19921_13_gram62_left.bind (run row19921Orientation.signs 25 0x504254b1b4a14271403143212130321021b642a6a1b543a561a4a5b3a1b371b3b6a3a263b253a253635263b153b150b1b031) = box19921_13_gram63_run0 :=
  box19921_13_gram63_run0_eq

def box19921_13_gram63 : Tree 12 := .close 25 0x504254b1b4a14271403143212130321021b642a6a1b543a561a4a5b3a1b371b3b6a3a263b253a253635263b153b150b1b031
private theorem box19921_13_gram63_checked : box19921_13_gram63.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram63_run (by decide +kernel)

private def box19921_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram62_right.bind (run row19921Orientation.signs 31 0x43212130321043ba42a621a6a1b4a2b3a253b4a1b261b4212130321021b642a661a4a2b3a1b3b25364b1b4a1b471b26121303210a3b7a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_13_gram64_run0 : Option (Grid 12) := box19921_13_gram64_run0Rows.map Grid.ofRows
private theorem box19921_13_gram64_run0_eq : (box19921_13_gram62_right.bind (run row19921Orientation.signs 31 0x43212130321043ba42a621a6a1b4a2b3a253b4a1b261b4212130321021b642a661a4a2b3a1b3b25364b1b4a1b471b26121303210a3b7a1b521b5a5b3b253)) = box19921_13_gram64_run0 := by decide +kernel

private theorem box19921_13_gram64_run : box19921_13_gram62_right.bind (run row19921Orientation.signs 31 0x43212130321043ba42a621a6a1b4a2b3a253b4a1b261b4212130321021b642a661a4a2b3a1b3b25364b1b4a1b471b26121303210a3b7a1b521b5a5b3b253) = box19921_13_gram64_run0 :=
  box19921_13_gram64_run0_eq

def box19921_13_gram64 : Tree 12 := .close 31 0x43212130321043ba42a621a6a1b4a2b3a253b4a1b261b4212130321021b642a661a4a2b3a1b3b25364b1b4a1b471b26121303210a3b7a1b521b5a5b3b253
private theorem box19921_13_gram64_checked : box19921_13_gram64.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram64_run (by decide +kernel)

def box19921_13_gram62 : Tree 12 := .split 24 0x65b1321021b5b25361b22130321061a4b25364b154b1b48021303210a1b521b561a4a5b3a1b3b25361b253b1b0513210 3 11 (-77205211382426) box19921_13_gram63 box19921_13_gram64
private theorem box19921_13_gram62_checked : box19921_13_gram62.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram62_run box19921_13_gram62_left_eq box19921_13_gram62_right_eq box19921_13_gram63_checked box19921_13_gram64_checked

def box19921_13_gram58 : Tree 12 := .split 14 0x61722130321072b3a1b376a3b25363b221303210a3b721b5b2533210 1 11 (120680676879537) box19921_13_gram59 box19921_13_gram62
private theorem box19921_13_gram58_checked : box19921_13_gram58.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram58_run box19921_13_gram58_left_eq box19921_13_gram58_right_eq box19921_13_gram59_checked box19921_13_gram62_checked

def box19921_13_gram52 : Tree 12 := .split 2 0x213021b5 3 11 (-80724369558415) box19921_13_gram53 box19921_13_gram58
private theorem box19921_13_gram52_checked : box19921_13_gram52.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram52_run box19921_13_gram52_left_eq box19921_13_gram52_right_eq box19921_13_gram53_checked box19921_13_gram58_checked

private def box19921_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram51_right.bind (run row19921Orientation.signs 32 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253a25350626052653265b164b163b160b163b02130321061a4215361b264b1b4a161b061802130321061a4a5b3a1b381b3b253215360b253b150b1b471b051b031))).map Grid.toRows)
private def box19921_13_gram65_run0 : Option (Grid 12) := box19921_13_gram65_run0Rows.map Grid.ofRows
private theorem box19921_13_gram65_run0_eq : (box19921_13_gram51_right.bind (run row19921Orientation.signs 32 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253a25350626052653265b164b163b160b163b02130321061a4215361b264b1b4a161b061802130321061a4a5b3a1b381b3b253215360b253b150b1b471b051b031)) = box19921_13_gram65_run0 := by decide +kernel

private def box19921_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram65_run0.bind (run row19921Orientation.signs 24 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253))).map Grid.toRows)
private def box19921_13_gram65_run32 : Option (Grid 12) := box19921_13_gram65_run32Rows.map Grid.ofRows
private theorem box19921_13_gram65_run32_eq : (box19921_13_gram65_run0.bind (run row19921Orientation.signs 24 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253)) = box19921_13_gram65_run32 := by decide +kernel

private theorem box19921_13_gram65_run : box19921_13_gram51_right.bind (run row19921Orientation.signs 56 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253a25350626052653265b164b163b160b163b02130321061a4215361b264b1b4a161b061802130321061a4a5b3a1b381b3b253215360b253b150b1b471b051b031) = box19921_13_gram65_run32 :=
  run_from_eq row19921Orientation.signs 32 24 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253a25350626052653265b164b163b160b163b02130321061a4215361b264b1b4a161b061802130321061a4a5b3a1b381b3b253215360b253b150b1b471b051b031 box19921_13_gram65_run0_eq (box19921_13_gram65_run32_eq)

def box19921_13_gram65 : Tree 12 := .close 56 0x6520651061a4a16350626052653265b164b163b150616031b42161b0b4206310321021b642a661b561a4b2a3a263b253a25350626052653265b164b163b160b163b02130321061a4215361b264b1b4a161b061802130321061a4a5b3a1b381b3b253215360b253b150b1b471b051b031
private theorem box19921_13_gram65_checked : box19921_13_gram65.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram65_run (by decide +kernel)

def box19921_13_gram51 : Tree 12 := .split 10 0x615286b9b9a864a8a8b365b27081a3b781b3b253 1 11 (126151170101726) box19921_13_gram52 box19921_13_gram65
private theorem box19921_13_gram51_checked : box19921_13_gram51.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram51_run box19921_13_gram51_left_eq box19921_13_gram51_right_eq box19921_13_gram52_checked box19921_13_gram65_checked

private def box19921_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram50_right.bind (run row19921Orientation.signs 32 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b221303210b38721b587b3b38787b364b06180b38781b587b385a361a3a173b25363b260b22130321086b9a3b8b9a8b3a8a8b7a3b7b38721b587b3a5b3b083b253))).map Grid.toRows)
private def box19921_13_gram66_run0 : Option (Grid 12) := box19921_13_gram66_run0Rows.map Grid.ofRows
private theorem box19921_13_gram66_run0_eq : (box19921_13_gram50_right.bind (run row19921Orientation.signs 32 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b221303210b38721b587b3b38787b364b06180b38781b587b385a361a3a173b25363b260b22130321086b9a3b8b9a8b3a8a8b7a3b7b38721b587b3a5b3b083b253)) = box19921_13_gram66_run0 := by decide +kernel

private def box19921_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram66_run0.bind (run row19921Orientation.signs 28 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b2))).map Grid.toRows)
private def box19921_13_gram66_run32 : Option (Grid 12) := box19921_13_gram66_run32Rows.map Grid.ofRows
private theorem box19921_13_gram66_run32_eq : (box19921_13_gram66_run0.bind (run row19921Orientation.signs 28 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b2)) = box19921_13_gram66_run32 := by decide +kernel

private theorem box19921_13_gram66_run : box19921_13_gram50_right.bind (run row19921Orientation.signs 60 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b221303210b38721b587b3b38787b364b06180b38781b587b385a361a3a173b25363b260b22130321086b9a3b8b9a8b3a8a8b7a3b7b38721b587b3a5b3b083b253) = box19921_13_gram66_run32 :=
  run_from_eq row19921Orientation.signs 32 28 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b221303210b38721b587b3b38787b364b06180b38781b587b385a361a3a173b25363b260b22130321086b9a3b8b9a8b3a8a8b7a3b7b38721b587b3a5b3b083b253 box19921_13_gram66_run0_eq (box19921_13_gram66_run32_eq)

private def box19921_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram66_run32 0 0 1 11 (126151170101726) false).map Grid.toRows)
private def box19921_13_gram66_left : Option (Grid 12) := box19921_13_gram66_leftRows.map Grid.ofRows
private theorem box19921_13_gram66_left_eq : splitChild? row19921Orientation.signs box19921_13_gram66_run32 0 0 1 11 (126151170101726) false = box19921_13_gram66_left := by decide +kernel

private def box19921_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram66_run32 0 0 1 11 (126151170101726) true).map Grid.toRows)
private def box19921_13_gram66_right : Option (Grid 12) := box19921_13_gram66_rightRows.map Grid.ofRows
private theorem box19921_13_gram66_right_eq : splitChild? row19921Orientation.signs box19921_13_gram66_run32 0 0 1 11 (126151170101726) true = box19921_13_gram66_right := by decide +kernel

private def box19921_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram66_left.bind (run row19921Orientation.signs 32 0x40626042603264b1608142314031432143bab42121303210b4a884b742a621b561a4a2b3b253a25363b2b43264b121303210b4a8a8b743a742a6a1b521b5a2b3a25361b264b1))).map Grid.toRows)
private def box19921_13_gram67_run0 : Option (Grid 12) := box19921_13_gram67_run0Rows.map Grid.ofRows
private theorem box19921_13_gram67_run0_eq : (box19921_13_gram66_left.bind (run row19921Orientation.signs 32 0x40626042603264b1608142314031432143bab42121303210b4a884b742a621b561a4a2b3b253a25363b2b43264b121303210b4a8a8b743a742a6a1b521b5a2b3a25361b264b1)) = box19921_13_gram67_run0 := by decide +kernel

private def box19921_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram67_run0.bind (run row19921Orientation.signs 3 0x406260426032))).map Grid.toRows)
private def box19921_13_gram67_run32 : Option (Grid 12) := box19921_13_gram67_run32Rows.map Grid.ofRows
private theorem box19921_13_gram67_run32_eq : (box19921_13_gram67_run0.bind (run row19921Orientation.signs 3 0x406260426032)) = box19921_13_gram67_run32 := by decide +kernel

private theorem box19921_13_gram67_run : box19921_13_gram66_left.bind (run row19921Orientation.signs 35 0x40626042603264b1608142314031432143bab42121303210b4a884b742a621b561a4a2b3b253a25363b2b43264b121303210b4a8a8b743a742a6a1b521b5a2b3a25361b264b1) = box19921_13_gram67_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x40626042603264b1608142314031432143bab42121303210b4a884b742a621b561a4a2b3b253a25363b2b43264b121303210b4a8a8b743a742a6a1b521b5a2b3a25361b264b1 box19921_13_gram67_run0_eq (box19921_13_gram67_run32_eq)

def box19921_13_gram67 : Tree 12 := .close 35 0x40626042603264b1608142314031432143bab42121303210b4a884b742a621b561a4a2b3b253a25363b2b43264b121303210b4a8a8b743a742a6a1b521b5a2b3a25361b264b1
private theorem box19921_13_gram67_checked : box19921_13_gram67.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram67_run (by decide +kernel)

private def box19921_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram66_right.bind (run row19921Orientation.signs 22 0xb1626152653265b163b153b1b261b62121303210b38721b661a487b3a1b3b25361b264b153b1b47121303210))).map Grid.toRows)
private def box19921_13_gram68_run0 : Option (Grid 12) := box19921_13_gram68_run0Rows.map Grid.ofRows
private theorem box19921_13_gram68_run0_eq : (box19921_13_gram66_right.bind (run row19921Orientation.signs 22 0xb1626152653265b163b153b1b261b62121303210b38721b661a487b3a1b3b25361b264b153b1b47121303210)) = box19921_13_gram68_run0 := by decide +kernel

private theorem box19921_13_gram68_run : box19921_13_gram66_right.bind (run row19921Orientation.signs 22 0xb1626152653265b163b153b1b261b62121303210b38721b661a487b3a1b3b25361b264b153b1b47121303210) = box19921_13_gram68_run0 :=
  box19921_13_gram68_run0_eq

def box19921_13_gram68 : Tree 12 := .close 22 0xb1626152653265b163b153b1b261b62121303210b38721b661a487b3a1b3b25361b264b153b1b47121303210
private theorem box19921_13_gram68_checked : box19921_13_gram68.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram68_run (by decide +kernel)

def box19921_13_gram66 : Tree 12 := .split 60 0xb387a1b521b561a487b3a5b3b25321303210a3b7b387a1b521b587b3b25321303210b38721b587b3b25321303210b38721b587b3b25361b221303210b38721b587b3b38787b364b06180b38781b587b385a361a3a173b25363b260b22130321086b9a3b8b9a8b3a8a8b7a3b7b38721b587b3a5b3b083b253 1 11 (126151170101726) box19921_13_gram67 box19921_13_gram68
private theorem box19921_13_gram66_checked : box19921_13_gram66.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram66_run box19921_13_gram66_left_eq box19921_13_gram66_right_eq box19921_13_gram67_checked box19921_13_gram68_checked

def box19921_13_gram50 : Tree 12 := .split 1 0xb051 3 11 (-73686053206437) box19921_13_gram51 box19921_13_gram66
private theorem box19921_13_gram50_checked : box19921_13_gram50.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram50_run box19921_13_gram50_left_eq box19921_13_gram50_right_eq box19921_13_gram51_checked box19921_13_gram66_checked

private theorem box19921_13_gram69_run : box19921_13_gram49_right.bind (run row19921Orientation.signs 0 0x0) = box19921_13_gram49_right :=
  run_from_zero row19921Orientation.signs 0 box19921_13_gram49_right

private def box19921_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram49_right 0 0 3 11 (-74649862703392) false).map Grid.toRows)
private def box19921_13_gram69_left : Option (Grid 12) := box19921_13_gram69_leftRows.map Grid.ofRows
private theorem box19921_13_gram69_left_eq : splitChild? row19921Orientation.signs box19921_13_gram49_right 0 0 3 11 (-74649862703392) false = box19921_13_gram69_left := by decide +kernel

private def box19921_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram49_right 0 0 3 11 (-74649862703392) true).map Grid.toRows)
private def box19921_13_gram69_right : Option (Grid 12) := box19921_13_gram69_rightRows.map Grid.ofRows
private theorem box19921_13_gram69_right_eq : splitChild? row19921Orientation.signs box19921_13_gram49_right 0 0 3 11 (-74649862703392) true = box19921_13_gram69_right := by decide +kernel

private def box19921_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram69_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_13_gram70_run0 : Option (Grid 12) := box19921_13_gram70_run0Rows.map Grid.ofRows
private theorem box19921_13_gram70_run0_eq : (box19921_13_gram69_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_13_gram70_run0 := by decide +kernel

private theorem box19921_13_gram70_run : box19921_13_gram69_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_13_gram70_run0 :=
  box19921_13_gram70_run0_eq

def box19921_13_gram70 : Tree 12 := .close 1 0xb031
private theorem box19921_13_gram70_checked : box19921_13_gram70.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram70_run (by decide +kernel)

private def box19921_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram69_right.bind (run row19921Orientation.signs 3 0xb031b3a8a8b3))).map Grid.toRows)
private def box19921_13_gram71_run0 : Option (Grid 12) := box19921_13_gram71_run0Rows.map Grid.ofRows
private theorem box19921_13_gram71_run0_eq : (box19921_13_gram69_right.bind (run row19921Orientation.signs 3 0xb031b3a8a8b3)) = box19921_13_gram71_run0 := by decide +kernel

private theorem box19921_13_gram71_run : box19921_13_gram69_right.bind (run row19921Orientation.signs 3 0xb031b3a8a8b3) = box19921_13_gram71_run0 :=
  box19921_13_gram71_run0_eq

def box19921_13_gram71 : Tree 12 := .close 3 0xb031b3a8a8b3
private theorem box19921_13_gram71_checked : box19921_13_gram71.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram71_run (by decide +kernel)

def box19921_13_gram69 : Tree 12 := .split 0 0x0 3 11 (-74649862703392) box19921_13_gram70 box19921_13_gram71
private theorem box19921_13_gram69_checked : box19921_13_gram69.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram69_run box19921_13_gram69_left_eq box19921_13_gram69_right_eq box19921_13_gram70_checked box19921_13_gram71_checked

def box19921_13_gram49 : Tree 12 := .split 5 0x72a363b8a3b7a2b3b253 1 11 (137092156546104) box19921_13_gram50 box19921_13_gram69
private theorem box19921_13_gram49_checked : box19921_13_gram49.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram49_run box19921_13_gram49_left_eq box19921_13_gram49_right_eq box19921_13_gram50_checked box19921_13_gram69_checked

def box19921_13_gram47 : Tree 12 := .split 0 0x0 3 11 (-87762685910392) box19921_13_gram48 box19921_13_gram49
private theorem box19921_13_gram47_checked : box19921_13_gram47.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram47_run box19921_13_gram47_left_eq box19921_13_gram47_right_eq box19921_13_gram48_checked box19921_13_gram49_checked

private def box19921_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram46_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_13_gram72_run0 : Option (Grid 12) := box19921_13_gram72_run0Rows.map Grid.ofRows
private theorem box19921_13_gram72_run0_eq : (box19921_13_gram46_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_13_gram72_run0 := by decide +kernel

private theorem box19921_13_gram72_run : box19921_13_gram46_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_13_gram72_run0 :=
  box19921_13_gram72_run0_eq

def box19921_13_gram72 : Tree 12 := .close 1 0xb031
private theorem box19921_13_gram72_checked : box19921_13_gram72.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram72_run (by decide +kernel)

def box19921_13_gram46 : Tree 12 := .split 9 0x321021536052502121303210215321303210 1 11 (158974129434860) box19921_13_gram47 box19921_13_gram72
theorem box19921_13_gram46_checked : box19921_13_gram46.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram46_run box19921_13_gram46_left_eq box19921_13_gram46_right_eq box19921_13_gram47_checked box19921_13_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
