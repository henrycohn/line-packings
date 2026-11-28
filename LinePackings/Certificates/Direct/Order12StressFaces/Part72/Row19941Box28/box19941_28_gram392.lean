module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram202_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_28_gram392_run0 : Option (Grid 12) := box19941_28_gram392_run0Rows.map Grid.ofRows
private theorem box19941_28_gram392_run0_eq : (box19941_28_gram202_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_28_gram392_run0 := by decide +kernel

private theorem box19941_28_gram392_run : box19941_28_gram202_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_28_gram392_run0 :=
  box19941_28_gram392_run0_eq

private def box19941_28_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram392_run0 0 0 1 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram392_left : Option (Grid 12) := box19941_28_gram392_leftRows.map Grid.ofRows
private theorem box19941_28_gram392_left_eq : splitChild? row19941Orientation.signs box19941_28_gram392_run0 0 0 1 11 (73869947641292) false = box19941_28_gram392_left := by decide +kernel

private def box19941_28_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram392_run0 0 0 1 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram392_right : Option (Grid 12) := box19941_28_gram392_rightRows.map Grid.ofRows
private theorem box19941_28_gram392_right_eq : splitChild? row19941Orientation.signs box19941_28_gram392_run0 0 0 1 11 (73869947641292) true = box19941_28_gram392_right := by decide +kernel

private def box19941_28_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram392_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_28_gram393_run0 : Option (Grid 12) := box19941_28_gram393_run0Rows.map Grid.ofRows
private theorem box19941_28_gram393_run0_eq : (box19941_28_gram392_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_28_gram393_run0 := by decide +kernel

private theorem box19941_28_gram393_run : box19941_28_gram392_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_28_gram393_run0 :=
  box19941_28_gram393_run0_eq

def box19941_28_gram393 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_28_gram393_checked : box19941_28_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram392_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram393_run (by decide +kernel)

private def box19941_28_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram392_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram394_run0 : Option (Grid 12) := box19941_28_gram394_run0Rows.map Grid.ofRows
private theorem box19941_28_gram394_run0_eq : (box19941_28_gram392_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram394_run0 := by decide +kernel

private theorem box19941_28_gram394_run : box19941_28_gram392_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram394_run0 :=
  box19941_28_gram394_run0_eq

private def box19941_28_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram394_run0 0 0 4 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram394_left : Option (Grid 12) := box19941_28_gram394_leftRows.map Grid.ofRows
private theorem box19941_28_gram394_left_eq : splitChild? row19941Orientation.signs box19941_28_gram394_run0 0 0 4 11 (73869947641292) false = box19941_28_gram394_left := by decide +kernel

private def box19941_28_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram394_run0 0 0 4 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram394_right : Option (Grid 12) := box19941_28_gram394_rightRows.map Grid.ofRows
private theorem box19941_28_gram394_right_eq : splitChild? row19941Orientation.signs box19941_28_gram394_run0 0 0 4 11 (73869947641292) true = box19941_28_gram394_right := by decide +kernel

private def box19941_28_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram394_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1))).map Grid.toRows)
private def box19941_28_gram395_run0 : Option (Grid 12) := box19941_28_gram395_run0Rows.map Grid.ofRows
private theorem box19941_28_gram395_run0_eq : (box19941_28_gram394_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1)) = box19941_28_gram395_run0 := by decide +kernel

private theorem box19941_28_gram395_run : box19941_28_gram394_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1) = box19941_28_gram395_run0 :=
  box19941_28_gram395_run0_eq

def box19941_28_gram395 : Tree 12 := .close 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1
private theorem box19941_28_gram395_checked : box19941_28_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram394_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram395_run (by decide +kernel)

private theorem box19941_28_gram396_run : box19941_28_gram394_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram394_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram394_right

private def box19941_28_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram394_right 0 0 3 11 (-51324154950002) false).map Grid.toRows)
private def box19941_28_gram396_left : Option (Grid 12) := box19941_28_gram396_leftRows.map Grid.ofRows
private theorem box19941_28_gram396_left_eq : splitChild? row19941Orientation.signs box19941_28_gram394_right 0 0 3 11 (-51324154950002) false = box19941_28_gram396_left := by decide +kernel

private def box19941_28_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram394_right 0 0 3 11 (-51324154950002) true).map Grid.toRows)
private def box19941_28_gram396_right : Option (Grid 12) := box19941_28_gram396_rightRows.map Grid.ofRows
private theorem box19941_28_gram396_right_eq : splitChild? row19941Orientation.signs box19941_28_gram394_right 0 0 3 11 (-51324154950002) true = box19941_28_gram396_right := by decide +kernel

private theorem box19941_28_gram397_run : box19941_28_gram396_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram396_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram396_left

private def box19941_28_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram396_left 0 0 1 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram397_left : Option (Grid 12) := box19941_28_gram397_leftRows.map Grid.ofRows
private theorem box19941_28_gram397_left_eq : splitChild? row19941Orientation.signs box19941_28_gram396_left 0 0 1 11 (96415740332583) false = box19941_28_gram397_left := by decide +kernel

private def box19941_28_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram396_left 0 0 1 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram397_right : Option (Grid 12) := box19941_28_gram397_rightRows.map Grid.ofRows
private theorem box19941_28_gram397_right_eq : splitChild? row19941Orientation.signs box19941_28_gram396_left 0 0 1 11 (96415740332583) true = box19941_28_gram397_right := by decide +kernel

private def box19941_28_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram397_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram398_run0 : Option (Grid 12) := box19941_28_gram398_run0Rows.map Grid.ofRows
private theorem box19941_28_gram398_run0_eq : (box19941_28_gram397_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram398_run0 := by decide +kernel

private theorem box19941_28_gram398_run : box19941_28_gram397_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram398_run0 :=
  box19941_28_gram398_run0_eq

def box19941_28_gram398 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram398_checked : box19941_28_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram397_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram398_run (by decide +kernel)

private def box19941_28_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram397_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051))).map Grid.toRows)
private def box19941_28_gram399_run0 : Option (Grid 12) := box19941_28_gram399_run0Rows.map Grid.ofRows
private theorem box19941_28_gram399_run0_eq : (box19941_28_gram397_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051)) = box19941_28_gram399_run0 := by decide +kernel

private theorem box19941_28_gram399_run : box19941_28_gram397_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051) = box19941_28_gram399_run0 :=
  box19941_28_gram399_run0_eq

def box19941_28_gram399 : Tree 12 := .close 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051
private theorem box19941_28_gram399_checked : box19941_28_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram397_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram399_run (by decide +kernel)

def box19941_28_gram397 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram398 box19941_28_gram399
private theorem box19941_28_gram397_checked : box19941_28_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram396_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram397_run box19941_28_gram397_left_eq box19941_28_gram397_right_eq box19941_28_gram398_checked box19941_28_gram399_checked

private def box19941_28_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram396_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram400_run0 : Option (Grid 12) := box19941_28_gram400_run0Rows.map Grid.ofRows
private theorem box19941_28_gram400_run0_eq : (box19941_28_gram396_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram400_run0 := by decide +kernel

private theorem box19941_28_gram400_run : box19941_28_gram396_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram400_run0 :=
  box19941_28_gram400_run0_eq

def box19941_28_gram400 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram400_checked : box19941_28_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram400_run (by decide +kernel)

def box19941_28_gram396 : Tree 12 := .split 0 0x0 3 11 (-51324154950002) box19941_28_gram397 box19941_28_gram400
private theorem box19941_28_gram396_checked : box19941_28_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram394_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram396_run box19941_28_gram396_left_eq box19941_28_gram396_right_eq box19941_28_gram397_checked box19941_28_gram400_checked

def box19941_28_gram394 : Tree 12 := .split 1 0xb051 4 11 (73869947641292) box19941_28_gram395 box19941_28_gram396
private theorem box19941_28_gram394_checked : box19941_28_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram394_run box19941_28_gram394_left_eq box19941_28_gram394_right_eq box19941_28_gram395_checked box19941_28_gram396_checked

def box19941_28_gram392 : Tree 12 := .split 1 0xb083 1 11 (73869947641292) box19941_28_gram393 box19941_28_gram394
theorem box19941_28_gram392_checked : box19941_28_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram202_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram392_run box19941_28_gram392_left_eq box19941_28_gram392_right_eq box19941_28_gram393_checked box19941_28_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
