module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75))).map Grid.toRows)
private def box30328_12_gram46_run0 : Option (Grid 12) := box30328_12_gram46_run0Rows.map Grid.ofRows
private theorem box30328_12_gram46_run0_eq : (box30328_12_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75)) = box30328_12_gram46_run0 := by decide +kernel

private theorem box30328_12_gram46_run : box30328_12_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75) = box30328_12_gram46_run0 :=
  box30328_12_gram46_run0_eq

private def box30328_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram46_run0 0 0 0 5 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram46_left : Option (Grid 12) := box30328_12_gram46_leftRows.map Grid.ofRows
private theorem box30328_12_gram46_left_eq : splitChild? row30328Orientation.signs box30328_12_gram46_run0 0 0 0 5 (66595385197877) false = box30328_12_gram46_left := by decide +kernel

private def box30328_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram46_run0 0 0 0 5 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram46_right : Option (Grid 12) := box30328_12_gram46_rightRows.map Grid.ofRows
private theorem box30328_12_gram46_right_eq : splitChild? row30328Orientation.signs box30328_12_gram46_run0 0 0 0 5 (66595385197877) true = box30328_12_gram46_right := by decide +kernel

private def box30328_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram46_left.bind (run row30328Orientation.signs 5 0x60756052502165702150))).map Grid.toRows)
private def box30328_12_gram47_run0 : Option (Grid 12) := box30328_12_gram47_run0Rows.map Grid.ofRows
private theorem box30328_12_gram47_run0_eq : (box30328_12_gram46_left.bind (run row30328Orientation.signs 5 0x60756052502165702150)) = box30328_12_gram47_run0 := by decide +kernel

private theorem box30328_12_gram47_run : box30328_12_gram46_left.bind (run row30328Orientation.signs 5 0x60756052502165702150) = box30328_12_gram47_run0 :=
  box30328_12_gram47_run0_eq

def box30328_12_gram47 : Tree 12 := .close 5 0x60756052502165702150
private theorem box30328_12_gram47_checked : box30328_12_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram47_run (by decide +kernel)

private def box30328_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram46_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520))).map Grid.toRows)
private def box30328_12_gram48_run0 : Option (Grid 12) := box30328_12_gram48_run0Rows.map Grid.ofRows
private theorem box30328_12_gram48_run0_eq : (box30328_12_gram46_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520)) = box30328_12_gram48_run0 := by decide +kernel

private theorem box30328_12_gram48_run : box30328_12_gram46_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520) = box30328_12_gram48_run0 :=
  box30328_12_gram48_run0_eq

def box30328_12_gram48 : Tree 12 := .close 7 0x6570756076506520607560526520
private theorem box30328_12_gram48_checked : box30328_12_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram48_run (by decide +kernel)

def box30328_12_gram46 : Tree 12 := .split 10 0x607265b775a672a66075a6b765b765a772a5ba75 0 5 (66595385197877) box30328_12_gram47 box30328_12_gram48
theorem box30328_12_gram46_checked : box30328_12_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram46_run box30328_12_gram46_left_eq box30328_12_gram46_right_eq box30328_12_gram47_checked box30328_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
