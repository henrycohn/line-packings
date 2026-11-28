module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27702_12_start : Option (Grid 12) := box27702_12_startRows.map Grid.ofRows
theorem box27702_12_start_eq : (some (angleStart row27702Pattern row27702Cuts (208221114021707, 208590549928640))) = box27702_12_start := by decide +kernel

def box27702_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_start.bind (run row27702Orientation.signs 8 0xb29692b6b2962130321092b6b296b041))).map Grid.toRows)
def box27702_12_gram0_run0 : Option (Grid 12) := box27702_12_gram0_run0Rows.map Grid.ofRows
theorem box27702_12_gram0_run0_eq : (box27702_12_start.bind (run row27702Orientation.signs 8 0xb29692b6b2962130321092b6b296b041)) = box27702_12_gram0_run0 := by decide +kernel

theorem box27702_12_gram0_run : box27702_12_start.bind (run row27702Orientation.signs 8 0xb29692b6b2962130321092b6b296b041) = box27702_12_gram0_run0 :=
  box27702_12_gram0_run0_eq

def box27702_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram0_run0 0 0 1 11 (106754226827830) false).map Grid.toRows)
def box27702_12_gram0_left : Option (Grid 12) := box27702_12_gram0_leftRows.map Grid.ofRows
theorem box27702_12_gram0_left_eq : splitChild? row27702Orientation.signs box27702_12_gram0_run0 0 0 1 11 (106754226827830) false = box27702_12_gram0_left := by decide +kernel

def box27702_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram0_run0 0 0 1 11 (106754226827830) true).map Grid.toRows)
def box27702_12_gram0_right : Option (Grid 12) := box27702_12_gram0_rightRows.map Grid.ofRows
theorem box27702_12_gram0_right_eq : splitChild? row27702Orientation.signs box27702_12_gram0_run0 0 0 1 11 (106754226827830) true = box27702_12_gram0_right := by decide +kernel

theorem box27702_12_gram1_run : box27702_12_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram0_left

def box27702_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram0_left 0 0 3 11 (-129216384023914) false).map Grid.toRows)
def box27702_12_gram1_left : Option (Grid 12) := box27702_12_gram1_leftRows.map Grid.ofRows
theorem box27702_12_gram1_left_eq : splitChild? row27702Orientation.signs box27702_12_gram0_left 0 0 3 11 (-129216384023914) false = box27702_12_gram1_left := by decide +kernel

def box27702_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram0_left 0 0 3 11 (-129216384023914) true).map Grid.toRows)
def box27702_12_gram1_right : Option (Grid 12) := box27702_12_gram1_rightRows.map Grid.ofRows
theorem box27702_12_gram1_right_eq : splitChild? row27702Orientation.signs box27702_12_gram0_left 0 0 3 11 (-129216384023914) true = box27702_12_gram1_right := by decide +kernel

def box27702_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3))).map Grid.toRows)
def box27702_12_gram33_run0 : Option (Grid 12) := box27702_12_gram33_run0Rows.map Grid.ofRows
theorem box27702_12_gram33_run0_eq : (box27702_12_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3)) = box27702_12_gram33_run0 := by decide +kernel

theorem box27702_12_gram33_run : box27702_12_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3) = box27702_12_gram33_run0 :=
  box27702_12_gram33_run0_eq

def box27702_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram33_run0 0 0 1 11 (66671194156144) false).map Grid.toRows)
def box27702_12_gram33_left : Option (Grid 12) := box27702_12_gram33_leftRows.map Grid.ofRows
theorem box27702_12_gram33_left_eq : splitChild? row27702Orientation.signs box27702_12_gram33_run0 0 0 1 11 (66671194156144) false = box27702_12_gram33_left := by decide +kernel

def box27702_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram33_run0 0 0 1 11 (66671194156144) true).map Grid.toRows)
def box27702_12_gram33_right : Option (Grid 12) := box27702_12_gram33_rightRows.map Grid.ofRows
theorem box27702_12_gram33_right_eq : splitChild? row27702Orientation.signs box27702_12_gram33_run0 0 0 1 11 (66671194156144) true = box27702_12_gram33_right := by decide +kernel

def box27702_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram33_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_12_gram51_run0 : Option (Grid 12) := box27702_12_gram51_run0Rows.map Grid.ofRows
theorem box27702_12_gram51_run0_eq : (box27702_12_gram33_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_12_gram51_run0 := by decide +kernel

theorem box27702_12_gram51_run : box27702_12_gram33_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_12_gram51_run0 :=
  box27702_12_gram51_run0_eq

def box27702_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram51_run0 0 0 3 11 (-89529301071551) false).map Grid.toRows)
def box27702_12_gram51_left : Option (Grid 12) := box27702_12_gram51_leftRows.map Grid.ofRows
theorem box27702_12_gram51_left_eq : splitChild? row27702Orientation.signs box27702_12_gram51_run0 0 0 3 11 (-89529301071551) false = box27702_12_gram51_left := by decide +kernel

def box27702_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram51_run0 0 0 3 11 (-89529301071551) true).map Grid.toRows)
def box27702_12_gram51_right : Option (Grid 12) := box27702_12_gram51_rightRows.map Grid.ofRows
theorem box27702_12_gram51_right_eq : splitChild? row27702Orientation.signs box27702_12_gram51_run0 0 0 3 11 (-89529301071551) true = box27702_12_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
