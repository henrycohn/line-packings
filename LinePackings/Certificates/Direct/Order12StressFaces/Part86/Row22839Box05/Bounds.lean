module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box22839_5_start : Option (Grid 12) := box22839_5_startRows.map Grid.ofRows
theorem box22839_5_start_eq : (some (angleStart row22839Pattern row22839Cuts (205635062673177, 206004498580110))) = box22839_5_start := by decide +kernel

def box22839_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_start.bind (run row22839Orientation.signs 8 0x98a3a398b8a9a0938571735185316490))).map Grid.toRows)
def box22839_5_gram0_run0 : Option (Grid 12) := box22839_5_gram0_run0Rows.map Grid.ofRows
theorem box22839_5_gram0_run0_eq : (box22839_5_start.bind (run row22839Orientation.signs 8 0x98a3a398b8a9a0938571735185316490)) = box22839_5_gram0_run0 := by decide +kernel

theorem box22839_5_gram0_run : box22839_5_start.bind (run row22839Orientation.signs 8 0x98a3a398b8a9a0938571735185316490) = box22839_5_gram0_run0 :=
  box22839_5_gram0_run0_eq

def box22839_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram0_run0 0 0 4 5 (114756288986714) false).map Grid.toRows)
def box22839_5_gram0_left : Option (Grid 12) := box22839_5_gram0_leftRows.map Grid.ofRows
theorem box22839_5_gram0_left_eq : splitChild? row22839Orientation.signs box22839_5_gram0_run0 0 0 4 5 (114756288986714) false = box22839_5_gram0_left := by decide +kernel

def box22839_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram0_run0 0 0 4 5 (114756288986714) true).map Grid.toRows)
def box22839_5_gram0_right : Option (Grid 12) := box22839_5_gram0_rightRows.map Grid.ofRows
theorem box22839_5_gram0_right_eq : splitChild? row22839Orientation.signs box22839_5_gram0_run0 0 0 4 5 (114756288986714) true = box22839_5_gram0_right := by decide +kernel

def box22839_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box22839_5_gram28_run0 : Option (Grid 12) := box22839_5_gram28_run0Rows.map Grid.ofRows
theorem box22839_5_gram28_run0_eq : (box22839_5_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box22839_5_gram28_run0 := by decide +kernel

theorem box22839_5_gram28_run : box22839_5_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box22839_5_gram28_run0 :=
  box22839_5_gram28_run0_eq

def box22839_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram28_run0 0 0 4 5 (160380393783412) false).map Grid.toRows)
def box22839_5_gram28_left : Option (Grid 12) := box22839_5_gram28_leftRows.map Grid.ofRows
theorem box22839_5_gram28_left_eq : splitChild? row22839Orientation.signs box22839_5_gram28_run0 0 0 4 5 (160380393783412) false = box22839_5_gram28_left := by decide +kernel

def box22839_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram28_run0 0 0 4 5 (160380393783412) true).map Grid.toRows)
def box22839_5_gram28_right : Option (Grid 12) := box22839_5_gram28_rightRows.map Grid.ofRows
theorem box22839_5_gram28_right_eq : splitChild? row22839Orientation.signs box22839_5_gram28_run0 0 0 4 5 (160380393783412) true = box22839_5_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
