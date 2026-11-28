module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram3_right.bind (run row19921Orientation.signs 20 0xa05121303210a1b521b5a5b3b2533210b3a8a8b7a3b787b342312130321063b8b3a821b5a8b3b253))).map Grid.toRows)
private def box19921_14_gram45_run0 : Option (Grid 12) := box19921_14_gram45_run0Rows.map Grid.ofRows
private theorem box19921_14_gram45_run0_eq : (box19921_14_gram3_right.bind (run row19921Orientation.signs 20 0xa05121303210a1b521b5a5b3b2533210b3a8a8b7a3b787b342312130321063b8b3a821b5a8b3b253)) = box19921_14_gram45_run0 := by decide +kernel

private theorem box19921_14_gram45_run : box19921_14_gram3_right.bind (run row19921Orientation.signs 20 0xa05121303210a1b521b5a5b3b2533210b3a8a8b7a3b787b342312130321063b8b3a821b5a8b3b253) = box19921_14_gram45_run0 :=
  box19921_14_gram45_run0_eq

private def box19921_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram45_run0 0 0 1 11 (93654743833775) false).map Grid.toRows)
private def box19921_14_gram45_left : Option (Grid 12) := box19921_14_gram45_leftRows.map Grid.ofRows
private theorem box19921_14_gram45_left_eq : splitChild? row19921Orientation.signs box19921_14_gram45_run0 0 0 1 11 (93654743833775) false = box19921_14_gram45_left := by decide +kernel

private def box19921_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram45_run0 0 0 1 11 (93654743833775) true).map Grid.toRows)
private def box19921_14_gram45_right : Option (Grid 12) := box19921_14_gram45_rightRows.map Grid.ofRows
private theorem box19921_14_gram45_right_eq : splitChild? row19921Orientation.signs box19921_14_gram45_run0 0 0 1 11 (93654743833775) true = box19921_14_gram45_right := by decide +kernel

private def box19921_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram45_left.bind (run row19921Orientation.signs 5 0xb53253b132b1b2313210))).map Grid.toRows)
private def box19921_14_gram46_run0 : Option (Grid 12) := box19921_14_gram46_run0Rows.map Grid.ofRows
private theorem box19921_14_gram46_run0_eq : (box19921_14_gram45_left.bind (run row19921Orientation.signs 5 0xb53253b132b1b2313210)) = box19921_14_gram46_run0 := by decide +kernel

private theorem box19921_14_gram46_run : box19921_14_gram45_left.bind (run row19921Orientation.signs 5 0xb53253b132b1b2313210) = box19921_14_gram46_run0 :=
  box19921_14_gram46_run0_eq

def box19921_14_gram46 : Tree 12 := .close 5 0xb53253b132b1b2313210
private theorem box19921_14_gram46_checked : box19921_14_gram46.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram46_run (by decide +kernel)

private def box19921_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram45_right.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_14_gram47_run0 : Option (Grid 12) := box19921_14_gram47_run0Rows.map Grid.ofRows
private theorem box19921_14_gram47_run0_eq : (box19921_14_gram45_right.bind (run row19921Orientation.signs 1 0xb051)) = box19921_14_gram47_run0 := by decide +kernel

private theorem box19921_14_gram47_run : box19921_14_gram45_right.bind (run row19921Orientation.signs 1 0xb051) = box19921_14_gram47_run0 :=
  box19921_14_gram47_run0_eq

private def box19921_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram47_run0 0 0 3 11 (-74583828856029) false).map Grid.toRows)
private def box19921_14_gram47_left : Option (Grid 12) := box19921_14_gram47_leftRows.map Grid.ofRows
private theorem box19921_14_gram47_left_eq : splitChild? row19921Orientation.signs box19921_14_gram47_run0 0 0 3 11 (-74583828856029) false = box19921_14_gram47_left := by decide +kernel

private def box19921_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram47_run0 0 0 3 11 (-74583828856029) true).map Grid.toRows)
private def box19921_14_gram47_right : Option (Grid 12) := box19921_14_gram47_rightRows.map Grid.ofRows
private theorem box19921_14_gram47_right_eq : splitChild? row19921Orientation.signs box19921_14_gram47_run0 0 0 3 11 (-74583828856029) true = box19921_14_gram47_right := by decide +kernel

private def box19921_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram47_left.bind (run row19921Orientation.signs 12 0x2130321021b570a3b25321303210a3b721b5a0b3b073b253))).map Grid.toRows)
private def box19921_14_gram48_run0 : Option (Grid 12) := box19921_14_gram48_run0Rows.map Grid.ofRows
private theorem box19921_14_gram48_run0_eq : (box19921_14_gram47_left.bind (run row19921Orientation.signs 12 0x2130321021b570a3b25321303210a3b721b5a0b3b073b253)) = box19921_14_gram48_run0 := by decide +kernel

private theorem box19921_14_gram48_run : box19921_14_gram47_left.bind (run row19921Orientation.signs 12 0x2130321021b570a3b25321303210a3b721b5a0b3b073b253) = box19921_14_gram48_run0 :=
  box19921_14_gram48_run0_eq

private def box19921_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram48_run0 0 0 1 11 (104467474096286) false).map Grid.toRows)
private def box19921_14_gram48_left : Option (Grid 12) := box19921_14_gram48_leftRows.map Grid.ofRows
private theorem box19921_14_gram48_left_eq : splitChild? row19921Orientation.signs box19921_14_gram48_run0 0 0 1 11 (104467474096286) false = box19921_14_gram48_left := by decide +kernel

private def box19921_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram48_run0 0 0 1 11 (104467474096286) true).map Grid.toRows)
private def box19921_14_gram48_right : Option (Grid 12) := box19921_14_gram48_rightRows.map Grid.ofRows
private theorem box19921_14_gram48_right_eq : splitChild? row19921Orientation.signs box19921_14_gram48_run0 0 0 1 11 (104467474096286) true = box19921_14_gram48_right := by decide +kernel

private def box19921_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram48_left.bind (run row19921Orientation.signs 8 0xb2312130321021b3b253215353b1b251))).map Grid.toRows)
private def box19921_14_gram49_run0 : Option (Grid 12) := box19921_14_gram49_run0Rows.map Grid.ofRows
private theorem box19921_14_gram49_run0_eq : (box19921_14_gram48_left.bind (run row19921Orientation.signs 8 0xb2312130321021b3b253215353b1b251)) = box19921_14_gram49_run0 := by decide +kernel

private theorem box19921_14_gram49_run : box19921_14_gram48_left.bind (run row19921Orientation.signs 8 0xb2312130321021b3b253215353b1b251) = box19921_14_gram49_run0 :=
  box19921_14_gram49_run0_eq

def box19921_14_gram49 : Tree 12 := .close 8 0xb2312130321021b3b253215353b1b251
private theorem box19921_14_gram49_checked : box19921_14_gram49.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram49_run (by decide +kernel)

private def box19921_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram48_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_14_gram50_run0 : Option (Grid 12) := box19921_14_gram50_run0Rows.map Grid.ofRows
private theorem box19921_14_gram50_run0_eq : (box19921_14_gram48_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_14_gram50_run0 := by decide +kernel

private theorem box19921_14_gram50_run : box19921_14_gram48_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_14_gram50_run0 :=
  box19921_14_gram50_run0_eq

private def box19921_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram50_run0 0 0 3 11 (-81578028493072) false).map Grid.toRows)
private def box19921_14_gram50_left : Option (Grid 12) := box19921_14_gram50_leftRows.map Grid.ofRows
private theorem box19921_14_gram50_left_eq : splitChild? row19921Orientation.signs box19921_14_gram50_run0 0 0 3 11 (-81578028493072) false = box19921_14_gram50_left := by decide +kernel

private def box19921_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram50_run0 0 0 3 11 (-81578028493072) true).map Grid.toRows)
private def box19921_14_gram50_right : Option (Grid 12) := box19921_14_gram50_rightRows.map Grid.ofRows
private theorem box19921_14_gram50_right_eq : splitChild? row19921Orientation.signs box19921_14_gram50_run0 0 0 3 11 (-81578028493072) true = box19921_14_gram50_right := by decide +kernel

private def box19921_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram50_left.bind (run row19921Orientation.signs 8 0x615264b065b26032b480a3b7b07363b2))).map Grid.toRows)
private def box19921_14_gram51_run0 : Option (Grid 12) := box19921_14_gram51_run0Rows.map Grid.ofRows
private theorem box19921_14_gram51_run0_eq : (box19921_14_gram50_left.bind (run row19921Orientation.signs 8 0x615264b065b26032b480a3b7b07363b2)) = box19921_14_gram51_run0 := by decide +kernel

private theorem box19921_14_gram51_run : box19921_14_gram50_left.bind (run row19921Orientation.signs 8 0x615264b065b26032b480a3b7b07363b2) = box19921_14_gram51_run0 :=
  box19921_14_gram51_run0_eq

private def box19921_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram51_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
private def box19921_14_gram51_left : Option (Grid 12) := box19921_14_gram51_leftRows.map Grid.ofRows
private theorem box19921_14_gram51_left_eq : splitChild? row19921Orientation.signs box19921_14_gram51_run0 0 0 1 11 (109873839227541) false = box19921_14_gram51_left := by decide +kernel

private def box19921_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram51_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
private def box19921_14_gram51_right : Option (Grid 12) := box19921_14_gram51_rightRows.map Grid.ofRows
private theorem box19921_14_gram51_right_eq : splitChild? row19921Orientation.signs box19921_14_gram51_run0 0 0 1 11 (109873839227541) true = box19921_14_gram51_right := by decide +kernel

private def box19921_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram51_left.bind (run row19921Orientation.signs 18 0x21a661a4a2b3a1b361b264b1b4a1b251b23121303210a1b7a1b521b561a4a5b3b25353b1))).map Grid.toRows)
private def box19921_14_gram52_run0 : Option (Grid 12) := box19921_14_gram52_run0Rows.map Grid.ofRows
private theorem box19921_14_gram52_run0_eq : (box19921_14_gram51_left.bind (run row19921Orientation.signs 18 0x21a661a4a2b3a1b361b264b1b4a1b251b23121303210a1b7a1b521b561a4a5b3b25353b1)) = box19921_14_gram52_run0 := by decide +kernel

private theorem box19921_14_gram52_run : box19921_14_gram51_left.bind (run row19921Orientation.signs 18 0x21a661a4a2b3a1b361b264b1b4a1b251b23121303210a1b7a1b521b561a4a5b3b25353b1) = box19921_14_gram52_run0 :=
  box19921_14_gram52_run0_eq

def box19921_14_gram52 : Tree 12 := .close 18 0x21a661a4a2b3a1b361b264b1b4a1b251b23121303210a1b7a1b521b561a4a5b3b25353b1
private theorem box19921_14_gram52_checked : box19921_14_gram52.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram52_run (by decide +kernel)

private def box19921_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram51_right.bind (run row19921Orientation.signs 6 0x61b261b060b161a4a1b3b051))).map Grid.toRows)
private def box19921_14_gram53_run0 : Option (Grid 12) := box19921_14_gram53_run0Rows.map Grid.ofRows
private theorem box19921_14_gram53_run0_eq : (box19921_14_gram51_right.bind (run row19921Orientation.signs 6 0x61b261b060b161a4a1b3b051)) = box19921_14_gram53_run0 := by decide +kernel

private theorem box19921_14_gram53_run : box19921_14_gram51_right.bind (run row19921Orientation.signs 6 0x61b261b060b161a4a1b3b051) = box19921_14_gram53_run0 :=
  box19921_14_gram53_run0_eq

private def box19921_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram53_run0 0 0 3 11 (-85075128311593) false).map Grid.toRows)
private def box19921_14_gram53_left : Option (Grid 12) := box19921_14_gram53_leftRows.map Grid.ofRows
private theorem box19921_14_gram53_left_eq : splitChild? row19921Orientation.signs box19921_14_gram53_run0 0 0 3 11 (-85075128311593) false = box19921_14_gram53_left := by decide +kernel

private def box19921_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram53_run0 0 0 3 11 (-85075128311593) true).map Grid.toRows)
private def box19921_14_gram53_right : Option (Grid 12) := box19921_14_gram53_rightRows.map Grid.ofRows
private theorem box19921_14_gram53_right_eq : splitChild? row19921Orientation.signs box19921_14_gram53_run0 0 0 3 11 (-85075128311593) true = box19921_14_gram53_right := by decide +kernel

private def box19921_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram53_left.bind (run row19921Orientation.signs 17 0xa2636320321060b143a721b561a4a1b3b25364b1b4a1a3b7a1b5a5b3a1b3b07353b1))).map Grid.toRows)
private def box19921_14_gram54_run0 : Option (Grid 12) := box19921_14_gram54_run0Rows.map Grid.ofRows
private theorem box19921_14_gram54_run0_eq : (box19921_14_gram53_left.bind (run row19921Orientation.signs 17 0xa2636320321060b143a721b561a4a1b3b25364b1b4a1a3b7a1b5a5b3a1b3b07353b1)) = box19921_14_gram54_run0 := by decide +kernel

private theorem box19921_14_gram54_run : box19921_14_gram53_left.bind (run row19921Orientation.signs 17 0xa2636320321060b143a721b561a4a1b3b25364b1b4a1a3b7a1b5a5b3a1b3b07353b1) = box19921_14_gram54_run0 :=
  box19921_14_gram54_run0_eq

private def box19921_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram54_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box19921_14_gram54_left : Option (Grid 12) := box19921_14_gram54_leftRows.map Grid.ofRows
private theorem box19921_14_gram54_left_eq : splitChild? row19921Orientation.signs box19921_14_gram54_run0 0 0 1 11 (112577021793169) false = box19921_14_gram54_left := by decide +kernel

private def box19921_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram54_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box19921_14_gram54_right : Option (Grid 12) := box19921_14_gram54_rightRows.map Grid.ofRows
private theorem box19921_14_gram54_right_eq : splitChild? row19921Orientation.signs box19921_14_gram54_run0 0 0 1 11 (112577021793169) true = box19921_14_gram54_right := by decide +kernel

private def box19921_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram54_left.bind (run row19921Orientation.signs 25 0xa243423143212130321043ba42a621b5a263b253a253b42121306320321042a621b5a5b3b253a25364b153b160b1b4a1b051))).map Grid.toRows)
private def box19921_14_gram55_run0 : Option (Grid 12) := box19921_14_gram55_run0Rows.map Grid.ofRows
private theorem box19921_14_gram55_run0_eq : (box19921_14_gram54_left.bind (run row19921Orientation.signs 25 0xa243423143212130321043ba42a621b5a263b253a253b42121306320321042a621b5a5b3b253a25364b153b160b1b4a1b051)) = box19921_14_gram55_run0 := by decide +kernel

private theorem box19921_14_gram55_run : box19921_14_gram54_left.bind (run row19921Orientation.signs 25 0xa243423143212130321043ba42a621b5a263b253a253b42121306320321042a621b5a5b3b253a25364b153b160b1b4a1b051) = box19921_14_gram55_run0 :=
  box19921_14_gram55_run0_eq

def box19921_14_gram55 : Tree 12 := .close 25 0xa243423143212130321043ba42a621b5a263b253a253b42121306320321042a621b5a5b3b253a25364b153b160b1b4a1b051
private theorem box19921_14_gram55_checked : box19921_14_gram55.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram55_run (by decide +kernel)

private def box19921_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram54_right.bind (run row19921Orientation.signs 11 0xa54354324321213042a6a5b3a263a25354b163b153b1))).map Grid.toRows)
private def box19921_14_gram56_run0 : Option (Grid 12) := box19921_14_gram56_run0Rows.map Grid.ofRows
private theorem box19921_14_gram56_run0_eq : (box19921_14_gram54_right.bind (run row19921Orientation.signs 11 0xa54354324321213042a6a5b3a263a25354b163b153b1)) = box19921_14_gram56_run0 := by decide +kernel

private theorem box19921_14_gram56_run : box19921_14_gram54_right.bind (run row19921Orientation.signs 11 0xa54354324321213042a6a5b3a263a25354b163b153b1) = box19921_14_gram56_run0 :=
  box19921_14_gram56_run0_eq

def box19921_14_gram56 : Tree 12 := .close 11 0xa54354324321213042a6a5b3a263a25354b163b153b1
private theorem box19921_14_gram56_checked : box19921_14_gram56.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram56_run (by decide +kernel)

def box19921_14_gram54 : Tree 12 := .split 17 0xa2636320321060b143a721b561a4a1b3b25364b1b4a1a3b7a1b5a5b3a1b3b07353b1 1 11 (112577021793169) box19921_14_gram55 box19921_14_gram56
private theorem box19921_14_gram54_checked : box19921_14_gram54.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram54_run box19921_14_gram54_left_eq box19921_14_gram54_right_eq box19921_14_gram55_checked box19921_14_gram56_checked

private def box19921_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram53_right.bind (run row19921Orientation.signs 9 0x61b221303210a3b7a1b521b5a5b3b073b253))).map Grid.toRows)
private def box19921_14_gram57_run0 : Option (Grid 12) := box19921_14_gram57_run0Rows.map Grid.ofRows
private theorem box19921_14_gram57_run0_eq : (box19921_14_gram53_right.bind (run row19921Orientation.signs 9 0x61b221303210a3b7a1b521b5a5b3b073b253)) = box19921_14_gram57_run0 := by decide +kernel

private theorem box19921_14_gram57_run : box19921_14_gram53_right.bind (run row19921Orientation.signs 9 0x61b221303210a3b7a1b521b5a5b3b073b253) = box19921_14_gram57_run0 :=
  box19921_14_gram57_run0_eq

private def box19921_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram57_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box19921_14_gram57_left : Option (Grid 12) := box19921_14_gram57_leftRows.map Grid.ofRows
private theorem box19921_14_gram57_left_eq : splitChild? row19921Orientation.signs box19921_14_gram57_run0 0 0 1 11 (112577021793169) false = box19921_14_gram57_left := by decide +kernel

private def box19921_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram57_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box19921_14_gram57_right : Option (Grid 12) := box19921_14_gram57_rightRows.map Grid.ofRows
private theorem box19921_14_gram57_right_eq : splitChild? row19921Orientation.signs box19921_14_gram57_run0 0 0 1 11 (112577021793169) true = box19921_14_gram57_right := by decide +kernel

private def box19921_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram57_left.bind (run row19921Orientation.signs 16 0x7241723071302130321042a621b5a2b372b370b3b253a25364b153b1b251b031))).map Grid.toRows)
private def box19921_14_gram58_run0 : Option (Grid 12) := box19921_14_gram58_run0Rows.map Grid.ofRows
private theorem box19921_14_gram58_run0_eq : (box19921_14_gram57_left.bind (run row19921Orientation.signs 16 0x7241723071302130321042a621b5a2b372b370b3b253a25364b153b1b251b031)) = box19921_14_gram58_run0 := by decide +kernel

private theorem box19921_14_gram58_run : box19921_14_gram57_left.bind (run row19921Orientation.signs 16 0x7241723071302130321042a621b5a2b372b370b3b253a25364b153b1b251b031) = box19921_14_gram58_run0 :=
  box19921_14_gram58_run0_eq

def box19921_14_gram58 : Tree 12 := .close 16 0x7241723071302130321042a621b5a2b372b370b3b253a25364b153b1b251b031
private theorem box19921_14_gram58_checked : box19921_14_gram58.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram58_run (by decide +kernel)

private def box19921_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram57_right.bind (run row19921Orientation.signs 32 0x40626042643242314031432143ba42a6a263605265b1b42121306320321042a661a4a263a25361b263b160b1b4a121303210a1b521b561a4a5b3a1b3b25364b153b150b1))).map Grid.toRows)
private def box19921_14_gram59_run0 : Option (Grid 12) := box19921_14_gram59_run0Rows.map Grid.ofRows
private theorem box19921_14_gram59_run0_eq : (box19921_14_gram57_right.bind (run row19921Orientation.signs 32 0x40626042643242314031432143ba42a6a263605265b1b42121306320321042a661a4a263a25361b263b160b1b4a121303210a1b521b561a4a5b3a1b3b25364b153b150b1)) = box19921_14_gram59_run0 := by decide +kernel

private def box19921_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram59_run0.bind (run row19921Orientation.signs 2 0x40626042))).map Grid.toRows)
private def box19921_14_gram59_run32 : Option (Grid 12) := box19921_14_gram59_run32Rows.map Grid.ofRows
private theorem box19921_14_gram59_run32_eq : (box19921_14_gram59_run0.bind (run row19921Orientation.signs 2 0x40626042)) = box19921_14_gram59_run32 := by decide +kernel

private theorem box19921_14_gram59_run : box19921_14_gram57_right.bind (run row19921Orientation.signs 34 0x40626042643242314031432143ba42a6a263605265b1b42121306320321042a661a4a263a25361b263b160b1b4a121303210a1b521b561a4a5b3a1b3b25364b153b150b1) = box19921_14_gram59_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x40626042643242314031432143ba42a6a263605265b1b42121306320321042a661a4a263a25361b263b160b1b4a121303210a1b521b561a4a5b3a1b3b25364b153b150b1 box19921_14_gram59_run0_eq (box19921_14_gram59_run32_eq)

def box19921_14_gram59 : Tree 12 := .close 34 0x40626042643242314031432143ba42a6a263605265b1b42121306320321042a661a4a263a25361b263b160b1b4a121303210a1b521b561a4a5b3a1b3b25364b153b150b1
private theorem box19921_14_gram59_checked : box19921_14_gram59.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram59_run (by decide +kernel)

def box19921_14_gram57 : Tree 12 := .split 9 0x61b221303210a3b7a1b521b5a5b3b073b253 1 11 (112577021793169) box19921_14_gram58 box19921_14_gram59
private theorem box19921_14_gram57_checked : box19921_14_gram57.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram57_run box19921_14_gram57_left_eq box19921_14_gram57_right_eq box19921_14_gram58_checked box19921_14_gram59_checked

def box19921_14_gram53 : Tree 12 := .split 6 0x61b261b060b161a4a1b3b051 3 11 (-85075128311593) box19921_14_gram54 box19921_14_gram57
private theorem box19921_14_gram53_checked : box19921_14_gram53.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram53_run box19921_14_gram53_left_eq box19921_14_gram53_right_eq box19921_14_gram54_checked box19921_14_gram57_checked

def box19921_14_gram51 : Tree 12 := .split 8 0x615264b065b26032b480a3b7b07363b2 1 11 (109873839227541) box19921_14_gram52 box19921_14_gram53
private theorem box19921_14_gram51_checked : box19921_14_gram51.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram51_run box19921_14_gram51_left_eq box19921_14_gram51_right_eq box19921_14_gram52_checked box19921_14_gram53_checked

private def box19921_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram50_right.bind (run row19921Orientation.signs 28 0x21a661a4a2b3a1b361b264724271b2517251b231423164b0b480a180723071302130321021b5a0b380b370b376a3b073b25363b253b1b031))).map Grid.toRows)
private def box19921_14_gram60_run0 : Option (Grid 12) := box19921_14_gram60_run0Rows.map Grid.ofRows
private theorem box19921_14_gram60_run0_eq : (box19921_14_gram50_right.bind (run row19921Orientation.signs 28 0x21a661a4a2b3a1b361b264724271b2517251b231423164b0b480a180723071302130321021b5a0b380b370b376a3b073b25363b253b1b031)) = box19921_14_gram60_run0 := by decide +kernel

private theorem box19921_14_gram60_run : box19921_14_gram50_right.bind (run row19921Orientation.signs 28 0x21a661a4a2b3a1b361b264724271b2517251b231423164b0b480a180723071302130321021b5a0b380b370b376a3b073b25363b253b1b031) = box19921_14_gram60_run0 :=
  box19921_14_gram60_run0_eq

def box19921_14_gram60 : Tree 12 := .close 28 0x21a661a4a2b3a1b361b264724271b2517251b231423164b0b480a180723071302130321021b5a0b380b370b376a3b073b25363b253b1b031
private theorem box19921_14_gram60_checked : box19921_14_gram60.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram60_run (by decide +kernel)

def box19921_14_gram50 : Tree 12 := .split 2 0xa1b7b051 3 11 (-81578028493072) box19921_14_gram51 box19921_14_gram60
private theorem box19921_14_gram50_checked : box19921_14_gram50.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram50_run box19921_14_gram50_left_eq box19921_14_gram50_right_eq box19921_14_gram51_checked box19921_14_gram60_checked

def box19921_14_gram48 : Tree 12 := .split 12 0x2130321021b570a3b25321303210a3b721b5a0b3b073b253 1 11 (104467474096286) box19921_14_gram49 box19921_14_gram50
private theorem box19921_14_gram48_checked : box19921_14_gram48.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram48_run box19921_14_gram48_left_eq box19921_14_gram48_right_eq box19921_14_gram49_checked box19921_14_gram50_checked

private def box19921_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram47_right.bind (run row19921Orientation.signs 6 0xb2312130321021b3b25353b1))).map Grid.toRows)
private def box19921_14_gram61_run0 : Option (Grid 12) := box19921_14_gram61_run0Rows.map Grid.ofRows
private theorem box19921_14_gram61_run0_eq : (box19921_14_gram47_right.bind (run row19921Orientation.signs 6 0xb2312130321021b3b25353b1)) = box19921_14_gram61_run0 := by decide +kernel

private theorem box19921_14_gram61_run : box19921_14_gram47_right.bind (run row19921Orientation.signs 6 0xb2312130321021b3b25353b1) = box19921_14_gram61_run0 :=
  box19921_14_gram61_run0_eq

def box19921_14_gram61 : Tree 12 := .close 6 0xb2312130321021b3b25353b1
private theorem box19921_14_gram61_checked : box19921_14_gram61.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram61_run (by decide +kernel)

def box19921_14_gram47 : Tree 12 := .split 1 0xb051 3 11 (-74583828856029) box19921_14_gram48 box19921_14_gram61
private theorem box19921_14_gram47_checked : box19921_14_gram47.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram47_run box19921_14_gram47_left_eq box19921_14_gram47_right_eq box19921_14_gram48_checked box19921_14_gram61_checked

def box19921_14_gram45 : Tree 12 := .split 20 0xa05121303210a1b521b5a5b3b2533210b3a8a8b7a3b787b342312130321063b8b3a821b5a8b3b253 1 11 (93654743833775) box19921_14_gram46 box19921_14_gram47
theorem box19921_14_gram45_checked : box19921_14_gram45.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram45_run box19921_14_gram45_left_eq box19921_14_gram45_right_eq box19921_14_gram46_checked box19921_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
