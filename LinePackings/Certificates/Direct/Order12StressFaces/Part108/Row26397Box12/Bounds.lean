module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26397_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box26397_12_start : Option (Grid 12) := box26397_12_startRows.map Grid.ofRows
theorem box26397_12_start_eq : (some (angleStart row26397Pattern row26397Cuts (208221114021707, 208590549928640))) = box26397_12_start := by decide +kernel

def box26397_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_start.bind (run row26397Orientation.signs 10 0xb165216075a971b8a78495a3a04390435261b061))).map Grid.toRows)
def box26397_12_gram0_run0 : Option (Grid 12) := box26397_12_gram0_run0Rows.map Grid.ofRows
theorem box26397_12_gram0_run0_eq : (box26397_12_start.bind (run row26397Orientation.signs 10 0xb165216075a971b8a78495a3a04390435261b061)) = box26397_12_gram0_run0 := by decide +kernel

theorem box26397_12_gram0_run : box26397_12_start.bind (run row26397Orientation.signs 10 0xb165216075a971b8a78495a3a04390435261b061) = box26397_12_gram0_run0 :=
  box26397_12_gram0_run0_eq

def box26397_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram0_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
def box26397_12_gram0_left : Option (Grid 12) := box26397_12_gram0_leftRows.map Grid.ofRows
theorem box26397_12_gram0_left_eq : splitChild? row26397Orientation.signs box26397_12_gram0_run0 0 0 4 7 (-117589355706549) false = box26397_12_gram0_left := by decide +kernel

def box26397_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram0_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
def box26397_12_gram0_right : Option (Grid 12) := box26397_12_gram0_rightRows.map Grid.ofRows
theorem box26397_12_gram0_right_eq : splitChild? row26397Orientation.signs box26397_12_gram0_run0 0 0 4 7 (-117589355706549) true = box26397_12_gram0_right := by decide +kernel

theorem box26397_12_gram22_run : box26397_12_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram0_right

def box26397_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram0_right 0 0 2 4 (-105930352600688) false).map Grid.toRows)
def box26397_12_gram22_left : Option (Grid 12) := box26397_12_gram22_leftRows.map Grid.ofRows
theorem box26397_12_gram22_left_eq : splitChild? row26397Orientation.signs box26397_12_gram0_right 0 0 2 4 (-105930352600688) false = box26397_12_gram22_left := by decide +kernel

def box26397_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram0_right 0 0 2 4 (-105930352600688) true).map Grid.toRows)
def box26397_12_gram22_right : Option (Grid 12) := box26397_12_gram22_rightRows.map Grid.ofRows
theorem box26397_12_gram22_right_eq : splitChild? row26397Orientation.signs box26397_12_gram0_right 0 0 2 4 (-105930352600688) true = box26397_12_gram22_right := by decide +kernel

def box26397_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram22_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26397_12_gram23_run0 : Option (Grid 12) := box26397_12_gram23_run0Rows.map Grid.ofRows
theorem box26397_12_gram23_run0_eq : (box26397_12_gram22_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_12_gram23_run0 := by decide +kernel

theorem box26397_12_gram23_run : box26397_12_gram22_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_12_gram23_run0 :=
  box26397_12_gram23_run0_eq

def box26397_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
def box26397_12_gram23_left : Option (Grid 12) := box26397_12_gram23_leftRows.map Grid.ofRows
theorem box26397_12_gram23_left_eq : splitChild? row26397Orientation.signs box26397_12_gram23_run0 0 0 4 7 (-72088758595504) false = box26397_12_gram23_left := by decide +kernel

def box26397_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
def box26397_12_gram23_right : Option (Grid 12) := box26397_12_gram23_rightRows.map Grid.ofRows
theorem box26397_12_gram23_right_eq : splitChild? row26397Orientation.signs box26397_12_gram23_run0 0 0 4 7 (-72088758595504) true = box26397_12_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
