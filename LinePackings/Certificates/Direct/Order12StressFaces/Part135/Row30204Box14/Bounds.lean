module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30204_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30204_14_start : Option (Grid 12) := box30204_14_startRows.map Grid.ofRows
theorem box30204_14_start_eq : (some (angleStart row30204Pattern row30204Cuts (209329421742506, 209698857649439))) = box30204_14_start := by decide +kernel

def box30204_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_14_start.bind (run row30204Orientation.signs 5 0x9864439798a642a66194))).map Grid.toRows)
def box30204_14_gram0_run0 : Option (Grid 12) := box30204_14_gram0_run0Rows.map Grid.ofRows
theorem box30204_14_gram0_run0_eq : (box30204_14_start.bind (run row30204Orientation.signs 5 0x9864439798a642a66194)) = box30204_14_gram0_run0 := by decide +kernel

theorem box30204_14_gram0_run : box30204_14_start.bind (run row30204Orientation.signs 5 0x9864439798a642a66194) = box30204_14_gram0_run0 :=
  box30204_14_gram0_run0_eq

def box30204_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram0_run0 0 0 3 4 (80320130954010) false).map Grid.toRows)
def box30204_14_gram0_left : Option (Grid 12) := box30204_14_gram0_leftRows.map Grid.ofRows
theorem box30204_14_gram0_left_eq : splitChild? row30204Orientation.signs box30204_14_gram0_run0 0 0 3 4 (80320130954010) false = box30204_14_gram0_left := by decide +kernel

def box30204_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram0_run0 0 0 3 4 (80320130954010) true).map Grid.toRows)
def box30204_14_gram0_right : Option (Grid 12) := box30204_14_gram0_rightRows.map Grid.ofRows
theorem box30204_14_gram0_right_eq : splitChild? row30204Orientation.signs box30204_14_gram0_run0 0 0 3 4 (80320130954010) true = box30204_14_gram0_right := by decide +kernel

def box30204_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_14_gram0_left.bind (run row30204Orientation.signs 1 0xa394))).map Grid.toRows)
def box30204_14_gram1_run0 : Option (Grid 12) := box30204_14_gram1_run0Rows.map Grid.ofRows
theorem box30204_14_gram1_run0_eq : (box30204_14_gram0_left.bind (run row30204Orientation.signs 1 0xa394)) = box30204_14_gram1_run0 := by decide +kernel

theorem box30204_14_gram1_run : box30204_14_gram0_left.bind (run row30204Orientation.signs 1 0xa394) = box30204_14_gram1_run0 :=
  box30204_14_gram1_run0_eq

def box30204_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram1_run0 0 0 3 4 (55098251453806) false).map Grid.toRows)
def box30204_14_gram1_left : Option (Grid 12) := box30204_14_gram1_leftRows.map Grid.ofRows
theorem box30204_14_gram1_left_eq : splitChild? row30204Orientation.signs box30204_14_gram1_run0 0 0 3 4 (55098251453806) false = box30204_14_gram1_left := by decide +kernel

def box30204_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram1_run0 0 0 3 4 (55098251453806) true).map Grid.toRows)
def box30204_14_gram1_right : Option (Grid 12) := box30204_14_gram1_rightRows.map Grid.ofRows
theorem box30204_14_gram1_right_eq : splitChild? row30204Orientation.signs box30204_14_gram1_run0 0 0 3 4 (55098251453806) true = box30204_14_gram1_right := by decide +kernel

def box30204_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_14_gram1_left.bind (run row30204Orientation.signs 7 0x4063607240313140769393a6a364))).map Grid.toRows)
def box30204_14_gram2_run0 : Option (Grid 12) := box30204_14_gram2_run0Rows.map Grid.ofRows
theorem box30204_14_gram2_run0_eq : (box30204_14_gram1_left.bind (run row30204Orientation.signs 7 0x4063607240313140769393a6a364)) = box30204_14_gram2_run0 := by decide +kernel

theorem box30204_14_gram2_run : box30204_14_gram1_left.bind (run row30204Orientation.signs 7 0x4063607240313140769393a6a364) = box30204_14_gram2_run0 :=
  box30204_14_gram2_run0_eq

def box30204_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram2_run0 0 0 3 4 (42487311703704) false).map Grid.toRows)
def box30204_14_gram2_left : Option (Grid 12) := box30204_14_gram2_leftRows.map Grid.ofRows
theorem box30204_14_gram2_left_eq : splitChild? row30204Orientation.signs box30204_14_gram2_run0 0 0 3 4 (42487311703704) false = box30204_14_gram2_left := by decide +kernel

def box30204_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram2_run0 0 0 3 4 (42487311703704) true).map Grid.toRows)
def box30204_14_gram2_right : Option (Grid 12) := box30204_14_gram2_rightRows.map Grid.ofRows
theorem box30204_14_gram2_right_eq : splitChild? row30204Orientation.signs box30204_14_gram2_run0 0 0 3 4 (42487311703704) true = box30204_14_gram2_right := by decide +kernel

theorem box30204_14_gram15_run : box30204_14_gram1_right.bind (run row30204Orientation.signs 0 0x0) = box30204_14_gram1_right :=
  run_from_zero row30204Orientation.signs 0 box30204_14_gram1_right

def box30204_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram1_right 0 0 3 4 (67709191203908) false).map Grid.toRows)
def box30204_14_gram15_left : Option (Grid 12) := box30204_14_gram15_leftRows.map Grid.ofRows
theorem box30204_14_gram15_left_eq : splitChild? row30204Orientation.signs box30204_14_gram1_right 0 0 3 4 (67709191203908) false = box30204_14_gram15_left := by decide +kernel

def box30204_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_14_gram1_right 0 0 3 4 (67709191203908) true).map Grid.toRows)
def box30204_14_gram15_right : Option (Grid 12) := box30204_14_gram15_rightRows.map Grid.ofRows
theorem box30204_14_gram15_right_eq : splitChild? row30204Orientation.signs box30204_14_gram1_right 0 0 3 4 (67709191203908) true = box30204_14_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
