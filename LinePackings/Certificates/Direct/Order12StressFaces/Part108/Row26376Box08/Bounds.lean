module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26376_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box26376_8_start : Option (Grid 12) := box26376_8_startRows.map Grid.ofRows
theorem box26376_8_start_eq : (some (angleStart row26376Pattern row26376Cuts (206743370393976, 207112806300908))) = box26376_8_start := by decide +kernel

def box26376_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_start.bind (run row26376Orientation.signs 2 0xb3959043))).map Grid.toRows)
def box26376_8_gram0_run0 : Option (Grid 12) := box26376_8_gram0_run0Rows.map Grid.ofRows
theorem box26376_8_gram0_run0_eq : (box26376_8_start.bind (run row26376Orientation.signs 2 0xb3959043)) = box26376_8_gram0_run0 := by decide +kernel

theorem box26376_8_gram0_run : box26376_8_start.bind (run row26376Orientation.signs 2 0xb3959043) = box26376_8_gram0_run0 :=
  box26376_8_gram0_run0_eq

def box26376_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram0_run0 0 0 3 11 (-103821683281858) false).map Grid.toRows)
def box26376_8_gram0_left : Option (Grid 12) := box26376_8_gram0_leftRows.map Grid.ofRows
theorem box26376_8_gram0_left_eq : splitChild? row26376Orientation.signs box26376_8_gram0_run0 0 0 3 11 (-103821683281858) false = box26376_8_gram0_left := by decide +kernel

def box26376_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram0_run0 0 0 3 11 (-103821683281858) true).map Grid.toRows)
def box26376_8_gram0_right : Option (Grid 12) := box26376_8_gram0_rightRows.map Grid.ofRows
theorem box26376_8_gram0_right_eq : splitChild? row26376Orientation.signs box26376_8_gram0_run0 0 0 3 11 (-103821683281858) true = box26376_8_gram0_right := by decide +kernel

theorem box26376_8_gram4_run : box26376_8_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_8_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_8_gram0_right

def box26376_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram0_right 0 0 1 11 (85044692290696) false).map Grid.toRows)
def box26376_8_gram4_left : Option (Grid 12) := box26376_8_gram4_leftRows.map Grid.ofRows
theorem box26376_8_gram4_left_eq : splitChild? row26376Orientation.signs box26376_8_gram0_right 0 0 1 11 (85044692290696) false = box26376_8_gram4_left := by decide +kernel

def box26376_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram0_right 0 0 1 11 (85044692290696) true).map Grid.toRows)
def box26376_8_gram4_right : Option (Grid 12) := box26376_8_gram4_rightRows.map Grid.ofRows
theorem box26376_8_gram4_right_eq : splitChild? row26376Orientation.signs box26376_8_gram0_right 0 0 1 11 (85044692290696) true = box26376_8_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
