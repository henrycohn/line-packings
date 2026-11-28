module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram292_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_29_gram432_run0 : Option (Grid 12) := box19941_29_gram432_run0Rows.map Grid.ofRows
private theorem box19941_29_gram432_run0_eq : (box19941_29_gram292_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_29_gram432_run0 := by decide +kernel

private theorem box19941_29_gram432_run : box19941_29_gram292_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_29_gram432_run0 :=
  box19941_29_gram432_run0_eq

private def box19941_29_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram432_run0 0 0 4 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram432_left : Option (Grid 12) := box19941_29_gram432_leftRows.map Grid.ofRows
private theorem box19941_29_gram432_left_eq : splitChild? row19941Orientation.signs box19941_29_gram432_run0 0 0 4 11 (74327698933506) false = box19941_29_gram432_left := by decide +kernel

private def box19941_29_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram432_run0 0 0 4 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram432_right : Option (Grid 12) := box19941_29_gram432_rightRows.map Grid.ofRows
private theorem box19941_29_gram432_right_eq : splitChild? row19941Orientation.signs box19941_29_gram432_run0 0 0 4 11 (74327698933506) true = box19941_29_gram432_right := by decide +kernel

private def box19941_29_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram432_left.bind (run row19941Orientation.signs 20 0x41b5b4a5a5b4a5b354b343b1b341a3415341b431543143b553b454b3b341543143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_29_gram433_run0 : Option (Grid 12) := box19941_29_gram433_run0Rows.map Grid.ofRows
private theorem box19941_29_gram433_run0_eq : (box19941_29_gram432_left.bind (run row19941Orientation.signs 20 0x41b5b4a5a5b4a5b354b343b1b341a3415341b431543143b553b454b3b341543143ba43b5a1b454b1)) = box19941_29_gram433_run0 := by decide +kernel

private theorem box19941_29_gram433_run : box19941_29_gram432_left.bind (run row19941Orientation.signs 20 0x41b5b4a5a5b4a5b354b343b1b341a3415341b431543143b553b454b3b341543143ba43b5a1b454b1) = box19941_29_gram433_run0 :=
  box19941_29_gram433_run0_eq

def box19941_29_gram433 : Tree 12 := .close 20 0x41b5b4a5a5b4a5b354b343b1b341a3415341b431543143b553b454b3b341543143ba43b5a1b454b1
private theorem box19941_29_gram433_checked : box19941_29_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram432_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram433_run (by decide +kernel)

private theorem box19941_29_gram434_run : box19941_29_gram432_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram432_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram432_right

private def box19941_29_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram432_right 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram434_left : Option (Grid 12) := box19941_29_gram434_leftRows.map Grid.ofRows
private theorem box19941_29_gram434_left_eq : splitChild? row19941Orientation.signs box19941_29_gram432_right 0 0 1 11 (96827986068339) false = box19941_29_gram434_left := by decide +kernel

private def box19941_29_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram432_right 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram434_right : Option (Grid 12) := box19941_29_gram434_rightRows.map Grid.ofRows
private theorem box19941_29_gram434_right_eq : splitChild? row19941Orientation.signs box19941_29_gram432_right 0 0 1 11 (96827986068339) true = box19941_29_gram434_right := by decide +kernel

private def box19941_29_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram434_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram435_run0 : Option (Grid 12) := box19941_29_gram435_run0Rows.map Grid.ofRows
private theorem box19941_29_gram435_run0_eq : (box19941_29_gram434_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram435_run0 := by decide +kernel

private theorem box19941_29_gram435_run : box19941_29_gram434_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram435_run0 :=
  box19941_29_gram435_run0_eq

def box19941_29_gram435 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram435_checked : box19941_29_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram434_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram435_run (by decide +kernel)

private def box19941_29_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram434_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251))).map Grid.toRows)
private def box19941_29_gram436_run0 : Option (Grid 12) := box19941_29_gram436_run0Rows.map Grid.ofRows
private theorem box19941_29_gram436_run0_eq : (box19941_29_gram434_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251)) = box19941_29_gram436_run0 := by decide +kernel

private theorem box19941_29_gram436_run : box19941_29_gram434_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251) = box19941_29_gram436_run0 :=
  box19941_29_gram436_run0_eq

def box19941_29_gram436 : Tree 12 := .close 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251
private theorem box19941_29_gram436_checked : box19941_29_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram436_run (by decide +kernel)

def box19941_29_gram434 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram435 box19941_29_gram436
private theorem box19941_29_gram434_checked : box19941_29_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram432_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram434_run box19941_29_gram434_left_eq box19941_29_gram434_right_eq box19941_29_gram435_checked box19941_29_gram436_checked

def box19941_29_gram432 : Tree 12 := .split 1 0xb083 4 11 (74327698933506) box19941_29_gram433 box19941_29_gram434
theorem box19941_29_gram432_checked : box19941_29_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram292_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram432_run box19941_29_gram432_left_eq box19941_29_gram432_right_eq box19941_29_gram433_checked box19941_29_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
