module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27702_11_start : Option (Grid 12) := box27702_11_startRows.map Grid.ofRows
theorem box27702_11_start_eq : (some (angleStart row27702Pattern row27702Cuts (207851678114774, 208221114021707))) = box27702_11_start := by decide +kernel

def box27702_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_start.bind (run row27702Orientation.signs 14 0xb296321092b621303210b2962130321092b621303210b2962130b041))).map Grid.toRows)
def box27702_11_gram0_run0 : Option (Grid 12) := box27702_11_gram0_run0Rows.map Grid.ofRows
theorem box27702_11_gram0_run0_eq : (box27702_11_start.bind (run row27702Orientation.signs 14 0xb296321092b621303210b2962130321092b621303210b2962130b041)) = box27702_11_gram0_run0 := by decide +kernel

theorem box27702_11_gram0_run : box27702_11_start.bind (run row27702Orientation.signs 14 0xb296321092b621303210b2962130321092b621303210b2962130b041) = box27702_11_gram0_run0 :=
  box27702_11_gram0_run0_eq

def box27702_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram0_run0 0 0 1 11 (106607909574686) false).map Grid.toRows)
def box27702_11_gram0_left : Option (Grid 12) := box27702_11_gram0_leftRows.map Grid.ofRows
theorem box27702_11_gram0_left_eq : splitChild? row27702Orientation.signs box27702_11_gram0_run0 0 0 1 11 (106607909574686) false = box27702_11_gram0_left := by decide +kernel

def box27702_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram0_run0 0 0 1 11 (106607909574686) true).map Grid.toRows)
def box27702_11_gram0_right : Option (Grid 12) := box27702_11_gram0_rightRows.map Grid.ofRows
theorem box27702_11_gram0_right_eq : splitChild? row27702Orientation.signs box27702_11_gram0_run0 0 0 1 11 (106607909574686) true = box27702_11_gram0_right := by decide +kernel

theorem box27702_11_gram1_run : box27702_11_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram0_left

def box27702_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram0_left 0 0 3 11 (-128646254042440) false).map Grid.toRows)
def box27702_11_gram1_left : Option (Grid 12) := box27702_11_gram1_leftRows.map Grid.ofRows
theorem box27702_11_gram1_left_eq : splitChild? row27702Orientation.signs box27702_11_gram0_left 0 0 3 11 (-128646254042440) false = box27702_11_gram1_left := by decide +kernel

def box27702_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram0_left 0 0 3 11 (-128646254042440) true).map Grid.toRows)
def box27702_11_gram1_right : Option (Grid 12) := box27702_11_gram1_rightRows.map Grid.ofRows
theorem box27702_11_gram1_right_eq : splitChild? row27702Orientation.signs box27702_11_gram0_left 0 0 3 11 (-128646254042440) true = box27702_11_gram1_right := by decide +kernel

def box27702_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3))).map Grid.toRows)
def box27702_11_gram33_run0 : Option (Grid 12) := box27702_11_gram33_run0Rows.map Grid.ofRows
theorem box27702_11_gram33_run0_eq : (box27702_11_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3)) = box27702_11_gram33_run0 := by decide +kernel

theorem box27702_11_gram33_run : box27702_11_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3) = box27702_11_gram33_run0 :=
  box27702_11_gram33_run0_eq

def box27702_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram33_run0 0 0 1 11 (66051939989892) false).map Grid.toRows)
def box27702_11_gram33_left : Option (Grid 12) := box27702_11_gram33_leftRows.map Grid.ofRows
theorem box27702_11_gram33_left_eq : splitChild? row27702Orientation.signs box27702_11_gram33_run0 0 0 1 11 (66051939989892) false = box27702_11_gram33_left := by decide +kernel

def box27702_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram33_run0 0 0 1 11 (66051939989892) true).map Grid.toRows)
def box27702_11_gram33_right : Option (Grid 12) := box27702_11_gram33_rightRows.map Grid.ofRows
theorem box27702_11_gram33_right_eq : splitChild? row27702Orientation.signs box27702_11_gram33_run0 0 0 1 11 (66051939989892) true = box27702_11_gram33_right := by decide +kernel

def box27702_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram33_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_11_gram47_run0 : Option (Grid 12) := box27702_11_gram47_run0Rows.map Grid.ofRows
theorem box27702_11_gram47_run0_eq : (box27702_11_gram33_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_11_gram47_run0 := by decide +kernel

theorem box27702_11_gram47_run : box27702_11_gram33_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_11_gram47_run0 :=
  box27702_11_gram47_run0_eq

def box27702_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram47_run0 0 0 3 11 (-88858824052807) false).map Grid.toRows)
def box27702_11_gram47_left : Option (Grid 12) := box27702_11_gram47_leftRows.map Grid.ofRows
theorem box27702_11_gram47_left_eq : splitChild? row27702Orientation.signs box27702_11_gram47_run0 0 0 3 11 (-88858824052807) false = box27702_11_gram47_left := by decide +kernel

def box27702_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram47_run0 0 0 3 11 (-88858824052807) true).map Grid.toRows)
def box27702_11_gram47_right : Option (Grid 12) := box27702_11_gram47_rightRows.map Grid.ofRows
theorem box27702_11_gram47_right_eq : splitChild? row27702Orientation.signs box27702_11_gram47_run0 0 0 3 11 (-88858824052807) true = box27702_11_gram47_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
