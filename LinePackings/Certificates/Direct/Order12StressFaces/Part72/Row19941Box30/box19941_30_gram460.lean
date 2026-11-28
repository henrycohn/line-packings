module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram304_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_30_gram460_run0 : Option (Grid 12) := box19941_30_gram460_run0Rows.map Grid.ofRows
private theorem box19941_30_gram460_run0_eq : (box19941_30_gram304_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_30_gram460_run0 := by decide +kernel

private theorem box19941_30_gram460_run : box19941_30_gram304_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_30_gram460_run0 :=
  box19941_30_gram460_run0_eq

private def box19941_30_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram460_run0 0 0 4 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram460_left : Option (Grid 12) := box19941_30_gram460_leftRows.map Grid.ofRows
private theorem box19941_30_gram460_left_eq : splitChild? row19941Orientation.signs box19941_30_gram460_run0 0 0 4 11 (74785813889194) false = box19941_30_gram460_left := by decide +kernel

private def box19941_30_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram460_run0 0 0 4 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram460_right : Option (Grid 12) := box19941_30_gram460_rightRows.map Grid.ofRows
private theorem box19941_30_gram460_right_eq : splitChild? row19941Orientation.signs box19941_30_gram460_run0 0 0 4 11 (74785813889194) true = box19941_30_gram460_right := by decide +kernel

private def box19941_30_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram460_left.bind (run row19941Orientation.signs 20 0x43b1435154ba43bab4a5a5b3a5434351b341a341534143b554b3b341543143ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram461_run0 : Option (Grid 12) := box19941_30_gram461_run0Rows.map Grid.ofRows
private theorem box19941_30_gram461_run0_eq : (box19941_30_gram460_left.bind (run row19941Orientation.signs 20 0x43b1435154ba43bab4a5a5b3a5434351b341a341534143b554b3b341543143ba43b5a5b4a1b454b1)) = box19941_30_gram461_run0 := by decide +kernel

private theorem box19941_30_gram461_run : box19941_30_gram460_left.bind (run row19941Orientation.signs 20 0x43b1435154ba43bab4a5a5b3a5434351b341a341534143b554b3b341543143ba43b5a5b4a1b454b1) = box19941_30_gram461_run0 :=
  box19941_30_gram461_run0_eq

def box19941_30_gram461 : Tree 12 := .close 20 0x43b1435154ba43bab4a5a5b3a5434351b341a341534143b554b3b341543143ba43b5a5b4a1b454b1
private theorem box19941_30_gram461_checked : box19941_30_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram460_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram461_run (by decide +kernel)

private theorem box19941_30_gram462_run : box19941_30_gram460_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram460_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram460_right

private def box19941_30_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram460_right 0 0 1 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram462_left : Option (Grid 12) := box19941_30_gram462_leftRows.map Grid.ofRows
private theorem box19941_30_gram462_left_eq : splitChild? row19941Orientation.signs box19941_30_gram460_right 0 0 1 11 (97240534856990) false = box19941_30_gram462_left := by decide +kernel

private def box19941_30_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram460_right 0 0 1 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram462_right : Option (Grid 12) := box19941_30_gram462_rightRows.map Grid.ofRows
private theorem box19941_30_gram462_right_eq : splitChild? row19941Orientation.signs box19941_30_gram460_right 0 0 1 11 (97240534856990) true = box19941_30_gram462_right := by decide +kernel

private def box19941_30_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram462_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram463_run0 : Option (Grid 12) := box19941_30_gram463_run0Rows.map Grid.ofRows
private theorem box19941_30_gram463_run0_eq : (box19941_30_gram462_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram463_run0 := by decide +kernel

private theorem box19941_30_gram463_run : box19941_30_gram462_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram463_run0 :=
  box19941_30_gram463_run0_eq

def box19941_30_gram463 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram463_checked : box19941_30_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram462_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram463_run (by decide +kernel)

private def box19941_30_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram462_right.bind (run row19941Orientation.signs 23 0xb362b63232b1b671b251b231b7217230213063206120321021b5b683b2535362653260326320321021b5b253b251))).map Grid.toRows)
private def box19941_30_gram464_run0 : Option (Grid 12) := box19941_30_gram464_run0Rows.map Grid.ofRows
private theorem box19941_30_gram464_run0_eq : (box19941_30_gram462_right.bind (run row19941Orientation.signs 23 0xb362b63232b1b671b251b231b7217230213063206120321021b5b683b2535362653260326320321021b5b253b251)) = box19941_30_gram464_run0 := by decide +kernel

private theorem box19941_30_gram464_run : box19941_30_gram462_right.bind (run row19941Orientation.signs 23 0xb362b63232b1b671b251b231b7217230213063206120321021b5b683b2535362653260326320321021b5b253b251) = box19941_30_gram464_run0 :=
  box19941_30_gram464_run0_eq

def box19941_30_gram464 : Tree 12 := .close 23 0xb362b63232b1b671b251b231b7217230213063206120321021b5b683b2535362653260326320321021b5b253b251
private theorem box19941_30_gram464_checked : box19941_30_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram462_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram464_run (by decide +kernel)

def box19941_30_gram462 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram463 box19941_30_gram464
private theorem box19941_30_gram462_checked : box19941_30_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram460_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram462_run box19941_30_gram462_left_eq box19941_30_gram462_right_eq box19941_30_gram463_checked box19941_30_gram464_checked

def box19941_30_gram460 : Tree 12 := .split 1 0xb083 4 11 (74785813889194) box19941_30_gram461 box19941_30_gram462
theorem box19941_30_gram460_checked : box19941_30_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram304_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram460_run box19941_30_gram460_left_eq box19941_30_gram460_right_eq box19941_30_gram461_checked box19941_30_gram462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
