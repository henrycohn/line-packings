module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11434_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11434_12_start : Option (Grid 12) := box11434_12_startRows.map Grid.ofRows
theorem box11434_12_start_eq : (some (angleStart row11434Pattern row11434Cuts (208221114021707, 208590549928640))) = box11434_12_start := by decide +kernel

def box11434_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_start.bind (run row11434Orientation.signs 7 0x213086baa9b89372b07260723270))).map Grid.toRows)
def box11434_12_gram0_run0 : Option (Grid 12) := box11434_12_gram0_run0Rows.map Grid.ofRows
theorem box11434_12_gram0_run0_eq : (box11434_12_start.bind (run row11434Orientation.signs 7 0x213086baa9b89372b07260723270)) = box11434_12_gram0_run0 := by decide +kernel

theorem box11434_12_gram0_run : box11434_12_start.bind (run row11434Orientation.signs 7 0x213086baa9b89372b07260723270) = box11434_12_gram0_run0 :=
  box11434_12_gram0_run0_eq

def box11434_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram0_run0 0 0 5 6 (112755368637840) false).map Grid.toRows)
def box11434_12_gram0_left : Option (Grid 12) := box11434_12_gram0_leftRows.map Grid.ofRows
theorem box11434_12_gram0_left_eq : splitChild? row11434Orientation.signs box11434_12_gram0_run0 0 0 5 6 (112755368637840) false = box11434_12_gram0_left := by decide +kernel

def box11434_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram0_run0 0 0 5 6 (112755368637840) true).map Grid.toRows)
def box11434_12_gram0_right : Option (Grid 12) := box11434_12_gram0_rightRows.map Grid.ofRows
theorem box11434_12_gram0_right_eq : splitChild? row11434Orientation.signs box11434_12_gram0_run0 0 0 5 6 (112755368637840) true = box11434_12_gram0_right := by decide +kernel

def box11434_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box11434_12_gram1_run0 : Option (Grid 12) := box11434_12_gram1_run0Rows.map Grid.ofRows
theorem box11434_12_gram1_run0_eq : (box11434_12_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_12_gram1_run0 := by decide +kernel

theorem box11434_12_gram1_run : box11434_12_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_12_gram1_run0 :=
  box11434_12_gram1_run0_eq

def box11434_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram1_run0 0 0 5 9 (99827378051376) false).map Grid.toRows)
def box11434_12_gram1_left : Option (Grid 12) := box11434_12_gram1_leftRows.map Grid.ofRows
theorem box11434_12_gram1_left_eq : splitChild? row11434Orientation.signs box11434_12_gram1_run0 0 0 5 9 (99827378051376) false = box11434_12_gram1_left := by decide +kernel

def box11434_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram1_run0 0 0 5 9 (99827378051376) true).map Grid.toRows)
def box11434_12_gram1_right : Option (Grid 12) := box11434_12_gram1_rightRows.map Grid.ofRows
theorem box11434_12_gram1_right_eq : splitChild? row11434Orientation.signs box11434_12_gram1_run0 0 0 5 9 (99827378051376) true = box11434_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
