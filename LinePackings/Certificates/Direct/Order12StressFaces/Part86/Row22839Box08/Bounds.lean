module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box22839_8_start : Option (Grid 12) := box22839_8_startRows.map Grid.ofRows
theorem box22839_8_start_eq : (some (angleStart row22839Pattern row22839Cuts (206743370393976, 207112806300908))) = box22839_8_start := by decide +kernel

def box22839_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_start.bind (run row22839Orientation.signs 15 0x2130321098a321533210a398b3a9a0932153857153717351853164904390))).map Grid.toRows)
def box22839_8_gram0_run0 : Option (Grid 12) := box22839_8_gram0_run0Rows.map Grid.ofRows
theorem box22839_8_gram0_run0_eq : (box22839_8_start.bind (run row22839Orientation.signs 15 0x2130321098a321533210a398b3a9a0932153857153717351853164904390)) = box22839_8_gram0_run0 := by decide +kernel

theorem box22839_8_gram0_run : box22839_8_start.bind (run row22839Orientation.signs 15 0x2130321098a321533210a398b3a9a0932153857153717351853164904390) = box22839_8_gram0_run0 :=
  box22839_8_gram0_run0_eq

def box22839_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram0_run0 0 0 4 5 (116833522949415) false).map Grid.toRows)
def box22839_8_gram0_left : Option (Grid 12) := box22839_8_gram0_leftRows.map Grid.ofRows
theorem box22839_8_gram0_left_eq : splitChild? row22839Orientation.signs box22839_8_gram0_run0 0 0 4 5 (116833522949415) false = box22839_8_gram0_left := by decide +kernel

def box22839_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram0_run0 0 0 4 5 (116833522949415) true).map Grid.toRows)
def box22839_8_gram0_right : Option (Grid 12) := box22839_8_gram0_rightRows.map Grid.ofRows
theorem box22839_8_gram0_right_eq : splitChild? row22839Orientation.signs box22839_8_gram0_run0 0 0 4 5 (116833522949415) true = box22839_8_gram0_right := by decide +kernel

def box22839_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box22839_8_gram36_run0 : Option (Grid 12) := box22839_8_gram36_run0Rows.map Grid.ofRows
theorem box22839_8_gram36_run0_eq : (box22839_8_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box22839_8_gram36_run0 := by decide +kernel

theorem box22839_8_gram36_run : box22839_8_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box22839_8_gram36_run0 :=
  box22839_8_gram36_run0_eq

def box22839_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram36_run0 0 0 4 5 (161973164625161) false).map Grid.toRows)
def box22839_8_gram36_left : Option (Grid 12) := box22839_8_gram36_leftRows.map Grid.ofRows
theorem box22839_8_gram36_left_eq : splitChild? row22839Orientation.signs box22839_8_gram36_run0 0 0 4 5 (161973164625161) false = box22839_8_gram36_left := by decide +kernel

def box22839_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram36_run0 0 0 4 5 (161973164625161) true).map Grid.toRows)
def box22839_8_gram36_right : Option (Grid 12) := box22839_8_gram36_rightRows.map Grid.ofRows
theorem box22839_8_gram36_right_eq : splitChild? row22839Orientation.signs box22839_8_gram36_run0 0 0 4 5 (161973164625161) true = box22839_8_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
