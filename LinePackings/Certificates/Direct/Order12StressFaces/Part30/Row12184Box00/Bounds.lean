module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box12184_0_start : Option (Grid 12) := box12184_0_startRows.map Grid.ofRows
theorem box12184_0_start_eq : (some (angleStart row12184Pattern row12184Cuts (203787883138514, 204157319045446))) = box12184_0_start := by decide +kernel

def box12184_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_start.bind (run row12184Orientation.signs 9 0x65b23210a2b5b2652130321086b953a782b6))).map Grid.toRows)
def box12184_0_gram0_run0 : Option (Grid 12) := box12184_0_gram0_run0Rows.map Grid.ofRows
theorem box12184_0_gram0_run0_eq : (box12184_0_start.bind (run row12184Orientation.signs 9 0x65b23210a2b5b2652130321086b953a782b6)) = box12184_0_gram0_run0 := by decide +kernel

theorem box12184_0_gram0_run : box12184_0_start.bind (run row12184Orientation.signs 9 0x65b23210a2b5b2652130321086b953a782b6) = box12184_0_gram0_run0 :=
  box12184_0_gram0_run0_eq

def box12184_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
def box12184_0_gram0_left : Option (Grid 12) := box12184_0_gram0_leftRows.map Grid.ofRows
theorem box12184_0_gram0_left_eq : splitChild? row12184Orientation.signs box12184_0_gram0_run0 0 0 0 5 (108883598559678) false = box12184_0_gram0_left := by decide +kernel

def box12184_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
def box12184_0_gram0_right : Option (Grid 12) := box12184_0_gram0_rightRows.map Grid.ofRows
theorem box12184_0_gram0_right_eq : splitChild? row12184Orientation.signs box12184_0_gram0_run0 0 0 0 5 (108883598559678) true = box12184_0_gram0_right := by decide +kernel

def box12184_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram0_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
def box12184_0_gram6_run0 : Option (Grid 12) := box12184_0_gram6_run0Rows.map Grid.ofRows
theorem box12184_0_gram6_run0_eq : (box12184_0_gram0_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_0_gram6_run0 := by decide +kernel

theorem box12184_0_gram6_run : box12184_0_gram0_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_0_gram6_run0 :=
  box12184_0_gram6_run0_eq

def box12184_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram6_run0 0 0 0 7 (111320701832466) false).map Grid.toRows)
def box12184_0_gram6_left : Option (Grid 12) := box12184_0_gram6_leftRows.map Grid.ofRows
theorem box12184_0_gram6_left_eq : splitChild? row12184Orientation.signs box12184_0_gram6_run0 0 0 0 7 (111320701832466) false = box12184_0_gram6_left := by decide +kernel

def box12184_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram6_run0 0 0 0 7 (111320701832466) true).map Grid.toRows)
def box12184_0_gram6_right : Option (Grid 12) := box12184_0_gram6_rightRows.map Grid.ofRows
theorem box12184_0_gram6_right_eq : splitChild? row12184Orientation.signs box12184_0_gram6_run0 0 0 0 7 (111320701832466) true = box12184_0_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
