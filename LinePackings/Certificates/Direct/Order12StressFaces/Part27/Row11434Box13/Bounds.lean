module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11434_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11434_13_start : Option (Grid 12) := box11434_13_startRows.map Grid.ofRows
theorem box11434_13_start_eq : (some (angleStart row11434Pattern row11434Cuts (208590549928640, 208959985835573))) = box11434_13_start := by decide +kernel

def box11434_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_start.bind (run row11434Orientation.signs 6 0x213086baa9b8937260723270))).map Grid.toRows)
def box11434_13_gram0_run0 : Option (Grid 12) := box11434_13_gram0_run0Rows.map Grid.ofRows
theorem box11434_13_gram0_run0_eq : (box11434_13_start.bind (run row11434Orientation.signs 6 0x213086baa9b8937260723270)) = box11434_13_gram0_run0 := by decide +kernel

theorem box11434_13_gram0_run : box11434_13_start.bind (run row11434Orientation.signs 6 0x213086baa9b8937260723270) = box11434_13_gram0_run0 :=
  box11434_13_gram0_run0_eq

def box11434_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram0_run0 0 0 5 6 (112337282663606) false).map Grid.toRows)
def box11434_13_gram0_left : Option (Grid 12) := box11434_13_gram0_leftRows.map Grid.ofRows
theorem box11434_13_gram0_left_eq : splitChild? row11434Orientation.signs box11434_13_gram0_run0 0 0 5 6 (112337282663606) false = box11434_13_gram0_left := by decide +kernel

def box11434_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram0_run0 0 0 5 6 (112337282663606) true).map Grid.toRows)
def box11434_13_gram0_right : Option (Grid 12) := box11434_13_gram0_rightRows.map Grid.ofRows
theorem box11434_13_gram0_right_eq : splitChild? row11434Orientation.signs box11434_13_gram0_run0 0 0 5 6 (112337282663606) true = box11434_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
