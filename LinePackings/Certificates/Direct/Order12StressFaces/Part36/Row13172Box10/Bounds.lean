module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box13172_10_start : Option (Grid 12) := box13172_10_startRows.map Grid.ofRows
theorem box13172_10_start_eq : (some (angleStart row13172Pattern row13172Cuts (207482242207841, 207851678114774))) = box13172_10_start := by decide +kernel

def box13172_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b942a7a9b6b085b7a2a3726372a072))).map Grid.toRows)
def box13172_10_gram0_run0 : Option (Grid 12) := box13172_10_gram0_run0Rows.map Grid.ofRows
theorem box13172_10_gram0_run0_eq : (box13172_10_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b942a7a9b6b085b7a2a3726372a072)) = box13172_10_gram0_run0 := by decide +kernel

theorem box13172_10_gram0_run : box13172_10_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b942a7a9b6b085b7a2a3726372a072) = box13172_10_gram0_run0 :=
  box13172_10_gram0_run0_eq

def box13172_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram0_run0 0 0 3 4 (110472211389600) false).map Grid.toRows)
def box13172_10_gram0_left : Option (Grid 12) := box13172_10_gram0_leftRows.map Grid.ofRows
theorem box13172_10_gram0_left_eq : splitChild? row13172Orientation.signs box13172_10_gram0_run0 0 0 3 4 (110472211389600) false = box13172_10_gram0_left := by decide +kernel

def box13172_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram0_run0 0 0 3 4 (110472211389600) true).map Grid.toRows)
def box13172_10_gram0_right : Option (Grid 12) := box13172_10_gram0_rightRows.map Grid.ofRows
theorem box13172_10_gram0_right_eq : splitChild? row13172Orientation.signs box13172_10_gram0_run0 0 0 3 4 (110472211389600) true = box13172_10_gram0_right := by decide +kernel

def box13172_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram0_left.bind (run row13172Orientation.signs 9 0xa57454baa57454baa57454baa57454baa574))).map Grid.toRows)
def box13172_10_gram1_run0 : Option (Grid 12) := box13172_10_gram1_run0Rows.map Grid.ofRows
theorem box13172_10_gram1_run0_eq : (box13172_10_gram0_left.bind (run row13172Orientation.signs 9 0xa57454baa57454baa57454baa57454baa574)) = box13172_10_gram1_run0 := by decide +kernel

theorem box13172_10_gram1_run : box13172_10_gram0_left.bind (run row13172Orientation.signs 9 0xa57454baa57454baa57454baa57454baa574) = box13172_10_gram1_run0 :=
  box13172_10_gram1_run0_eq

def box13172_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram1_run0 0 0 3 10 (-122562726221777) false).map Grid.toRows)
def box13172_10_gram1_left : Option (Grid 12) := box13172_10_gram1_leftRows.map Grid.ofRows
theorem box13172_10_gram1_left_eq : splitChild? row13172Orientation.signs box13172_10_gram1_run0 0 0 3 10 (-122562726221777) false = box13172_10_gram1_left := by decide +kernel

def box13172_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram1_run0 0 0 3 10 (-122562726221777) true).map Grid.toRows)
def box13172_10_gram1_right : Option (Grid 12) := box13172_10_gram1_rightRows.map Grid.ofRows
theorem box13172_10_gram1_right_eq : splitChild? row13172Orientation.signs box13172_10_gram1_run0 0 0 3 10 (-122562726221777) true = box13172_10_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
