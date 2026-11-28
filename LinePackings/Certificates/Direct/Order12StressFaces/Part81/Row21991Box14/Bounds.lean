module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21991_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21991_14_start : Option (Grid 12) := box21991_14_startRows.map Grid.ofRows
theorem box21991_14_start_eq : (some (angleStart row21991Pattern row21991Cuts (209329421742506, 209698857649439))) = box21991_14_start := by decide +kernel

def box21991_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_start.bind (run row21991Orientation.signs 14 0x7185805150212130321097bab3a9a5b785b7a5877385218521303210))).map Grid.toRows)
def box21991_14_gram0_run0 : Option (Grid 12) := box21991_14_gram0_run0Rows.map Grid.ofRows
theorem box21991_14_gram0_run0_eq : (box21991_14_start.bind (run row21991Orientation.signs 14 0x7185805150212130321097bab3a9a5b785b7a5877385218521303210)) = box21991_14_gram0_run0 := by decide +kernel

theorem box21991_14_gram0_run : box21991_14_start.bind (run row21991Orientation.signs 14 0x7185805150212130321097bab3a9a5b785b7a5877385218521303210) = box21991_14_gram0_run0 :=
  box21991_14_gram0_run0_eq

def box21991_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram0_run0 0 0 0 7 (137199473289623) false).map Grid.toRows)
def box21991_14_gram0_left : Option (Grid 12) := box21991_14_gram0_leftRows.map Grid.ofRows
theorem box21991_14_gram0_left_eq : splitChild? row21991Orientation.signs box21991_14_gram0_run0 0 0 0 7 (137199473289623) false = box21991_14_gram0_left := by decide +kernel

def box21991_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram0_run0 0 0 0 7 (137199473289623) true).map Grid.toRows)
def box21991_14_gram0_right : Option (Grid 12) := box21991_14_gram0_rightRows.map Grid.ofRows
theorem box21991_14_gram0_right_eq : splitChild? row21991Orientation.signs box21991_14_gram0_run0 0 0 0 7 (137199473289623) true = box21991_14_gram0_right := by decide +kernel

def box21991_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram0_right.bind (run row21991Orientation.signs 3 0x21303210a253))).map Grid.toRows)
def box21991_14_gram4_run0 : Option (Grid 12) := box21991_14_gram4_run0Rows.map Grid.ofRows
theorem box21991_14_gram4_run0_eq : (box21991_14_gram0_right.bind (run row21991Orientation.signs 3 0x21303210a253)) = box21991_14_gram4_run0 := by decide +kernel

theorem box21991_14_gram4_run : box21991_14_gram0_right.bind (run row21991Orientation.signs 3 0x21303210a253) = box21991_14_gram4_run0 :=
  box21991_14_gram4_run0_eq

def box21991_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram4_run0 0 0 0 8 (146946454810280) false).map Grid.toRows)
def box21991_14_gram4_left : Option (Grid 12) := box21991_14_gram4_leftRows.map Grid.ofRows
theorem box21991_14_gram4_left_eq : splitChild? row21991Orientation.signs box21991_14_gram4_run0 0 0 0 8 (146946454810280) false = box21991_14_gram4_left := by decide +kernel

def box21991_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram4_run0 0 0 0 8 (146946454810280) true).map Grid.toRows)
def box21991_14_gram4_right : Option (Grid 12) := box21991_14_gram4_rightRows.map Grid.ofRows
theorem box21991_14_gram4_right_eq : splitChild? row21991Orientation.signs box21991_14_gram4_run0 0 0 0 8 (146946454810280) true = box21991_14_gram4_right := by decide +kernel

theorem box21991_14_gram20_run : box21991_14_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_14_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_14_gram4_right

def box21991_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram4_right 0 0 0 7 (173449165469531) false).map Grid.toRows)
def box21991_14_gram20_left : Option (Grid 12) := box21991_14_gram20_leftRows.map Grid.ofRows
theorem box21991_14_gram20_left_eq : splitChild? row21991Orientation.signs box21991_14_gram4_right 0 0 0 7 (173449165469531) false = box21991_14_gram20_left := by decide +kernel

def box21991_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram4_right 0 0 0 7 (173449165469531) true).map Grid.toRows)
def box21991_14_gram20_right : Option (Grid 12) := box21991_14_gram20_rightRows.map Grid.ofRows
theorem box21991_14_gram20_right_eq : splitChild? row21991Orientation.signs box21991_14_gram4_right 0 0 0 7 (173449165469531) true = box21991_14_gram20_right := by decide +kernel

theorem box21991_14_gram26_run : box21991_14_gram20_right.bind (run row21991Orientation.signs 0 0x0) = box21991_14_gram20_right :=
  run_from_zero row21991Orientation.signs 0 box21991_14_gram20_right

def box21991_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram20_right 0 0 0 8 (178322656229859) false).map Grid.toRows)
def box21991_14_gram26_left : Option (Grid 12) := box21991_14_gram26_leftRows.map Grid.ofRows
theorem box21991_14_gram26_left_eq : splitChild? row21991Orientation.signs box21991_14_gram20_right 0 0 0 8 (178322656229859) false = box21991_14_gram26_left := by decide +kernel

def box21991_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram20_right 0 0 0 8 (178322656229859) true).map Grid.toRows)
def box21991_14_gram26_right : Option (Grid 12) := box21991_14_gram26_rightRows.map Grid.ofRows
theorem box21991_14_gram26_right_eq : splitChild? row21991Orientation.signs box21991_14_gram20_right 0 0 0 8 (178322656229859) true = box21991_14_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
