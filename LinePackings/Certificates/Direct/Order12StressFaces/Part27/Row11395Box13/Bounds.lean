module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11395_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11395_13_start : Option (Grid 12) := box11395_13_startRows.map Grid.ofRows
theorem box11395_13_start_eq : (some (angleStart row11395Pattern row11395Cuts (208590549928640, 208959985835573))) = box11395_13_start := by decide +kernel

def box11395_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_start.bind (run row11395Orientation.signs 8 0x814343817081a1834253814363724381))).map Grid.toRows)
def box11395_13_gram0_run0 : Option (Grid 12) := box11395_13_gram0_run0Rows.map Grid.ofRows
theorem box11395_13_gram0_run0_eq : (box11395_13_start.bind (run row11395Orientation.signs 8 0x814343817081a1834253814363724381)) = box11395_13_gram0_run0 := by decide +kernel

theorem box11395_13_gram0_run : box11395_13_start.bind (run row11395Orientation.signs 8 0x814343817081a1834253814363724381) = box11395_13_gram0_run0 :=
  box11395_13_gram0_run0_eq

def box11395_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_run0 0 0 3 6 (71047258992863) false).map Grid.toRows)
def box11395_13_gram0_left : Option (Grid 12) := box11395_13_gram0_leftRows.map Grid.ofRows
theorem box11395_13_gram0_left_eq : splitChild? row11395Orientation.signs box11395_13_gram0_run0 0 0 3 6 (71047258992863) false = box11395_13_gram0_left := by decide +kernel

def box11395_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_run0 0 0 3 6 (71047258992863) true).map Grid.toRows)
def box11395_13_gram0_right : Option (Grid 12) := box11395_13_gram0_rightRows.map Grid.ofRows
theorem box11395_13_gram0_right_eq : splitChild? row11395Orientation.signs box11395_13_gram0_run0 0 0 3 6 (71047258992863) true = box11395_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
