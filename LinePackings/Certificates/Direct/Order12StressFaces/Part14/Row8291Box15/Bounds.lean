module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8291_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box8291_15_start : Option (Grid 12) := box8291_15_startRows.map Grid.ofRows
theorem box8291_15_start_eq : (some (angleStart row8291Pattern row8291Cuts (209329421742506, 209698857649439))) = box8291_15_start := by decide +kernel

def box8291_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_start.bind (run row8291Orientation.signs 14 0x321087a9b4a8b69892a682a6a28651a4b374a864b25460428341a041))).map Grid.toRows)
def box8291_15_gram0_run0 : Option (Grid 12) := box8291_15_gram0_run0Rows.map Grid.ofRows
theorem box8291_15_gram0_run0_eq : (box8291_15_start.bind (run row8291Orientation.signs 14 0x321087a9b4a8b69892a682a6a28651a4b374a864b25460428341a041)) = box8291_15_gram0_run0 := by decide +kernel

theorem box8291_15_gram0_run : box8291_15_start.bind (run row8291Orientation.signs 14 0x321087a9b4a8b69892a682a6a28651a4b374a864b25460428341a041) = box8291_15_gram0_run0 :=
  box8291_15_gram0_run0_eq

def box8291_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram0_run0 0 0 0 6 (115344141586572) false).map Grid.toRows)
def box8291_15_gram0_left : Option (Grid 12) := box8291_15_gram0_leftRows.map Grid.ofRows
theorem box8291_15_gram0_left_eq : splitChild? row8291Orientation.signs box8291_15_gram0_run0 0 0 0 6 (115344141586572) false = box8291_15_gram0_left := by decide +kernel

def box8291_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram0_run0 0 0 0 6 (115344141586572) true).map Grid.toRows)
def box8291_15_gram0_right : Option (Grid 12) := box8291_15_gram0_rightRows.map Grid.ofRows
theorem box8291_15_gram0_right_eq : splitChild? row8291Orientation.signs box8291_15_gram0_run0 0 0 0 6 (115344141586572) true = box8291_15_gram0_right := by decide +kernel

def box8291_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram0_right.bind (run row8291Orientation.signs 3 0x908480a64061))).map Grid.toRows)
def box8291_15_gram20_run0 : Option (Grid 12) := box8291_15_gram20_run0Rows.map Grid.ofRows
theorem box8291_15_gram20_run0_eq : (box8291_15_gram0_right.bind (run row8291Orientation.signs 3 0x908480a64061)) = box8291_15_gram20_run0 := by decide +kernel

theorem box8291_15_gram20_run : box8291_15_gram0_right.bind (run row8291Orientation.signs 3 0x908480a64061) = box8291_15_gram20_run0 :=
  box8291_15_gram20_run0_eq

def box8291_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram20_run0 0 0 0 4 (78556232749259) false).map Grid.toRows)
def box8291_15_gram20_left : Option (Grid 12) := box8291_15_gram20_leftRows.map Grid.ofRows
theorem box8291_15_gram20_left_eq : splitChild? row8291Orientation.signs box8291_15_gram20_run0 0 0 0 4 (78556232749259) false = box8291_15_gram20_left := by decide +kernel

def box8291_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram20_run0 0 0 0 4 (78556232749259) true).map Grid.toRows)
def box8291_15_gram20_right : Option (Grid 12) := box8291_15_gram20_rightRows.map Grid.ofRows
theorem box8291_15_gram20_right_eq : splitChild? row8291Orientation.signs box8291_15_gram20_run0 0 0 0 4 (78556232749259) true = box8291_15_gram20_right := by decide +kernel

theorem box8291_15_gram21_run : box8291_15_gram20_left.bind (run row8291Orientation.signs 0 0x0) = box8291_15_gram20_left :=
  run_from_zero row8291Orientation.signs 0 box8291_15_gram20_left

def box8291_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram20_left 0 0 0 6 (158078026403057) false).map Grid.toRows)
def box8291_15_gram21_left : Option (Grid 12) := box8291_15_gram21_leftRows.map Grid.ofRows
theorem box8291_15_gram21_left_eq : splitChild? row8291Orientation.signs box8291_15_gram20_left 0 0 0 6 (158078026403057) false = box8291_15_gram21_left := by decide +kernel

def box8291_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram20_left 0 0 0 6 (158078026403057) true).map Grid.toRows)
def box8291_15_gram21_right : Option (Grid 12) := box8291_15_gram21_rightRows.map Grid.ofRows
theorem box8291_15_gram21_right_eq : splitChild? row8291Orientation.signs box8291_15_gram20_left 0 0 0 6 (158078026403057) true = box8291_15_gram21_right := by decide +kernel

theorem box8291_15_gram22_run : box8291_15_gram21_left.bind (run row8291Orientation.signs 0 0x0) = box8291_15_gram21_left :=
  run_from_zero row8291Orientation.signs 0 box8291_15_gram21_left

def box8291_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram21_left 0 0 0 4 (54216302351430) false).map Grid.toRows)
def box8291_15_gram22_left : Option (Grid 12) := box8291_15_gram22_leftRows.map Grid.ofRows
theorem box8291_15_gram22_left_eq : splitChild? row8291Orientation.signs box8291_15_gram21_left 0 0 0 4 (54216302351430) false = box8291_15_gram22_left := by decide +kernel

def box8291_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram21_left 0 0 0 4 (54216302351430) true).map Grid.toRows)
def box8291_15_gram22_right : Option (Grid 12) := box8291_15_gram22_rightRows.map Grid.ofRows
theorem box8291_15_gram22_right_eq : splitChild? row8291Orientation.signs box8291_15_gram21_left 0 0 0 4 (54216302351430) true = box8291_15_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
