module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba758765a6b765b775a6ba7565b775a665a7))).map Grid.toRows)
private def box30328_26_gram98_run0 : Option (Grid 12) := box30328_26_gram98_run0Rows.map Grid.ofRows
private theorem box30328_26_gram98_run0_eq : (box30328_26_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba758765a6b765b775a6ba7565b775a665a7)) = box30328_26_gram98_run0 := by decide +kernel

private theorem box30328_26_gram98_run : box30328_26_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba758765a6b765b775a6ba7565b775a665a7) = box30328_26_gram98_run0 :=
  box30328_26_gram98_run0_eq

private def box30328_26_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram98_run0 0 0 0 5 (72955536047272) false).map Grid.toRows)
private def box30328_26_gram98_left : Option (Grid 12) := box30328_26_gram98_leftRows.map Grid.ofRows
private theorem box30328_26_gram98_left_eq : splitChild? row30328Orientation.signs box30328_26_gram98_run0 0 0 0 5 (72955536047272) false = box30328_26_gram98_left := by decide +kernel

private def box30328_26_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram98_run0 0 0 0 5 (72955536047272) true).map Grid.toRows)
private def box30328_26_gram98_right : Option (Grid 12) := box30328_26_gram98_rightRows.map Grid.ofRows
private theorem box30328_26_gram98_right_eq : splitChild? row30328Orientation.signs box30328_26_gram98_run0 0 0 0 5 (72955536047272) true = box30328_26_gram98_right := by decide +kernel

private def box30328_26_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram98_left.bind (run row30328Orientation.signs 9 0x657076506520607560525021215050212150))).map Grid.toRows)
private def box30328_26_gram99_run0 : Option (Grid 12) := box30328_26_gram99_run0Rows.map Grid.ofRows
private theorem box30328_26_gram99_run0_eq : (box30328_26_gram98_left.bind (run row30328Orientation.signs 9 0x657076506520607560525021215050212150)) = box30328_26_gram99_run0 := by decide +kernel

private theorem box30328_26_gram99_run : box30328_26_gram98_left.bind (run row30328Orientation.signs 9 0x657076506520607560525021215050212150) = box30328_26_gram99_run0 :=
  box30328_26_gram99_run0_eq

def box30328_26_gram99 : Tree 12 := .close 9 0x657076506520607560525021215050212150
private theorem box30328_26_gram99_checked : box30328_26_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram99_run (by decide +kernel)

private def box30328_26_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram98_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_26_gram100_run0 : Option (Grid 12) := box30328_26_gram100_run0Rows.map Grid.ofRows
private theorem box30328_26_gram100_run0_eq : (box30328_26_gram98_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_26_gram100_run0 := by decide +kernel

private theorem box30328_26_gram100_run : box30328_26_gram98_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_26_gram100_run0 :=
  box30328_26_gram100_run0_eq

private def box30328_26_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram100_run0 0 0 0 7 (72955536047272) false).map Grid.toRows)
private def box30328_26_gram100_left : Option (Grid 12) := box30328_26_gram100_leftRows.map Grid.ofRows
private theorem box30328_26_gram100_left_eq : splitChild? row30328Orientation.signs box30328_26_gram100_run0 0 0 0 7 (72955536047272) false = box30328_26_gram100_left := by decide +kernel

private def box30328_26_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram100_run0 0 0 0 7 (72955536047272) true).map Grid.toRows)
private def box30328_26_gram100_right : Option (Grid 12) := box30328_26_gram100_rightRows.map Grid.ofRows
private theorem box30328_26_gram100_right_eq : splitChild? row30328Orientation.signs box30328_26_gram100_run0 0 0 0 7 (72955536047272) true = box30328_26_gram100_right := by decide +kernel

private def box30328_26_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram100_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_26_gram101_run0 : Option (Grid 12) := box30328_26_gram101_run0Rows.map Grid.ofRows
private theorem box30328_26_gram101_run0_eq : (box30328_26_gram100_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_26_gram101_run0 := by decide +kernel

private theorem box30328_26_gram101_run : box30328_26_gram100_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_26_gram101_run0 :=
  box30328_26_gram101_run0_eq

def box30328_26_gram101 : Tree 12 := .close 2 0x60526570
private theorem box30328_26_gram101_checked : box30328_26_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram100_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram101_run (by decide +kernel)

private def box30328_26_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram100_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_26_gram102_run0 : Option (Grid 12) := box30328_26_gram102_run0Rows.map Grid.ofRows
private theorem box30328_26_gram102_run0_eq : (box30328_26_gram100_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_26_gram102_run0 := by decide +kernel

private theorem box30328_26_gram102_run : box30328_26_gram100_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_26_gram102_run0 :=
  box30328_26_gram102_run0_eq

private def box30328_26_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram102_run0 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram102_left : Option (Grid 12) := box30328_26_gram102_leftRows.map Grid.ofRows
private theorem box30328_26_gram102_left_eq : splitChild? row30328Orientation.signs box30328_26_gram102_run0 0 0 5 7 (-89617450408747) false = box30328_26_gram102_left := by decide +kernel

private def box30328_26_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram102_run0 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram102_right : Option (Grid 12) := box30328_26_gram102_rightRows.map Grid.ofRows
private theorem box30328_26_gram102_right_eq : splitChild? row30328Orientation.signs box30328_26_gram102_run0 0 0 5 7 (-89617450408747) true = box30328_26_gram102_right := by decide +kernel

private def box30328_26_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram102_left.bind (run row30328Orientation.signs 12 0x60526570762072b56075607265b7b2a672a6a6b572b5ba75))).map Grid.toRows)
private def box30328_26_gram103_run0 : Option (Grid 12) := box30328_26_gram103_run0Rows.map Grid.ofRows
private theorem box30328_26_gram103_run0_eq : (box30328_26_gram102_left.bind (run row30328Orientation.signs 12 0x60526570762072b56075607265b7b2a672a6a6b572b5ba75)) = box30328_26_gram103_run0 := by decide +kernel

private theorem box30328_26_gram103_run : box30328_26_gram102_left.bind (run row30328Orientation.signs 12 0x60526570762072b56075607265b7b2a672a6a6b572b5ba75) = box30328_26_gram103_run0 :=
  box30328_26_gram103_run0_eq

def box30328_26_gram103 : Tree 12 := .close 12 0x60526570762072b56075607265b7b2a672a6a6b572b5ba75
private theorem box30328_26_gram103_checked : box30328_26_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram102_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram103_run (by decide +kernel)

private def box30328_26_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram102_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_26_gram104_run0 : Option (Grid 12) := box30328_26_gram104_run0Rows.map Grid.ofRows
private theorem box30328_26_gram104_run0_eq : (box30328_26_gram102_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_26_gram104_run0 := by decide +kernel

private theorem box30328_26_gram104_run : box30328_26_gram102_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_26_gram104_run0 :=
  box30328_26_gram104_run0_eq

def box30328_26_gram104 : Tree 12 := .close 3 0x807580738750
private theorem box30328_26_gram104_checked : box30328_26_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram104_run (by decide +kernel)

def box30328_26_gram102 : Tree 12 := .split 1 0x8073 5 7 (-89617450408747) box30328_26_gram103 box30328_26_gram104
private theorem box30328_26_gram102_checked : box30328_26_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram102_run box30328_26_gram102_left_eq box30328_26_gram102_right_eq box30328_26_gram103_checked box30328_26_gram104_checked

def box30328_26_gram100 : Tree 12 := .split 2 0x60756052 0 7 (72955536047272) box30328_26_gram101 box30328_26_gram102
private theorem box30328_26_gram100_checked : box30328_26_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram98_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram100_run box30328_26_gram100_left_eq box30328_26_gram100_right_eq box30328_26_gram101_checked box30328_26_gram102_checked

def box30328_26_gram98 : Tree 12 := .split 10 0xb2a6ba758765a6b765b775a6ba7565b775a665a7 0 5 (72955536047272) box30328_26_gram99 box30328_26_gram100
theorem box30328_26_gram98_checked : box30328_26_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram98_run box30328_26_gram98_left_eq box30328_26_gram98_right_eq box30328_26_gram99_checked box30328_26_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
