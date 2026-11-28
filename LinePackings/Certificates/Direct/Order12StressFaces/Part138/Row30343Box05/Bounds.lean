module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30343_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30343_5_start : Option (Grid 12) := box30343_5_startRows.map Grid.ofRows
theorem box30343_5_start_eq : (some (angleStart row30343Pattern row30343Cuts (205635062673177, 206004498580110))) = box30343_5_start := by decide +kernel

def box30343_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_start.bind (run row30343Orientation.signs 11 0x54b1b15454b174ba6398ba8671b4b154719354b17230))).map Grid.toRows)
def box30343_5_gram0_run0 : Option (Grid 12) := box30343_5_gram0_run0Rows.map Grid.ofRows
theorem box30343_5_gram0_run0_eq : (box30343_5_start.bind (run row30343Orientation.signs 11 0x54b1b15454b174ba6398ba8671b4b154719354b17230)) = box30343_5_gram0_run0 := by decide +kernel

theorem box30343_5_gram0_run : box30343_5_start.bind (run row30343Orientation.signs 11 0x54b1b15454b174ba6398ba8671b4b154719354b17230) = box30343_5_gram0_run0 :=
  box30343_5_gram0_run0_eq

def box30343_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_run0 0 0 1 7 (-74029172487655) false).map Grid.toRows)
def box30343_5_gram0_left : Option (Grid 12) := box30343_5_gram0_leftRows.map Grid.ofRows
theorem box30343_5_gram0_left_eq : splitChild? row30343Orientation.signs box30343_5_gram0_run0 0 0 1 7 (-74029172487655) false = box30343_5_gram0_left := by decide +kernel

def box30343_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_run0 0 0 1 7 (-74029172487655) true).map Grid.toRows)
def box30343_5_gram0_right : Option (Grid 12) := box30343_5_gram0_rightRows.map Grid.ofRows
theorem box30343_5_gram0_right_eq : splitChild? row30343Orientation.signs box30343_5_gram0_run0 0 0 1 7 (-74029172487655) true = box30343_5_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
