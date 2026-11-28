module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box22839_9_start : Option (Grid 12) := box22839_9_startRows.map Grid.ofRows
theorem box22839_9_start_eq : (some (angleStart row22839Pattern row22839Cuts (207112806300908, 207482242207841))) = box22839_9_start := by decide +kernel

def box22839_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_start.bind (run row22839Orientation.signs 15 0x5031502121303210b3a92153857154715371735132518531649021303210))).map Grid.toRows)
def box22839_9_gram0_run0 : Option (Grid 12) := box22839_9_gram0_run0Rows.map Grid.ofRows
theorem box22839_9_gram0_run0_eq : (box22839_9_start.bind (run row22839Orientation.signs 15 0x5031502121303210b3a92153857154715371735132518531649021303210)) = box22839_9_gram0_run0 := by decide +kernel

theorem box22839_9_gram0_run : box22839_9_start.bind (run row22839Orientation.signs 15 0x5031502121303210b3a92153857154715371735132518531649021303210) = box22839_9_gram0_run0 :=
  box22839_9_gram0_run0_eq

def box22839_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram0_run0 0 0 4 5 (117001101917044) false).map Grid.toRows)
def box22839_9_gram0_left : Option (Grid 12) := box22839_9_gram0_leftRows.map Grid.ofRows
theorem box22839_9_gram0_left_eq : splitChild? row22839Orientation.signs box22839_9_gram0_run0 0 0 4 5 (117001101917044) false = box22839_9_gram0_left := by decide +kernel

def box22839_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram0_run0 0 0 4 5 (117001101917044) true).map Grid.toRows)
def box22839_9_gram0_right : Option (Grid 12) := box22839_9_gram0_rightRows.map Grid.ofRows
theorem box22839_9_gram0_right_eq : splitChild? row22839Orientation.signs box22839_9_gram0_run0 0 0 4 5 (117001101917044) true = box22839_9_gram0_right := by decide +kernel

def box22839_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram0_right.bind (run row22839Orientation.signs 16 0x2130321021533210213032102153753221303210215321303210215321303210))).map Grid.toRows)
def box22839_9_gram40_run0 : Option (Grid 12) := box22839_9_gram40_run0Rows.map Grid.ofRows
theorem box22839_9_gram40_run0_eq : (box22839_9_gram0_right.bind (run row22839Orientation.signs 16 0x2130321021533210213032102153753221303210215321303210215321303210)) = box22839_9_gram40_run0 := by decide +kernel

theorem box22839_9_gram40_run : box22839_9_gram0_right.bind (run row22839Orientation.signs 16 0x2130321021533210213032102153753221303210215321303210215321303210) = box22839_9_gram40_run0 :=
  box22839_9_gram40_run0_eq

def box22839_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram40_run0 0 0 4 5 (161714204899518) false).map Grid.toRows)
def box22839_9_gram40_left : Option (Grid 12) := box22839_9_gram40_leftRows.map Grid.ofRows
theorem box22839_9_gram40_left_eq : splitChild? row22839Orientation.signs box22839_9_gram40_run0 0 0 4 5 (161714204899518) false = box22839_9_gram40_left := by decide +kernel

def box22839_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram40_run0 0 0 4 5 (161714204899518) true).map Grid.toRows)
def box22839_9_gram40_right : Option (Grid 12) := box22839_9_gram40_rightRows.map Grid.ofRows
theorem box22839_9_gram40_right_eq : splitChild? row22839Orientation.signs box22839_9_gram40_run0 0 0 4 5 (161714204899518) true = box22839_9_gram40_right := by decide +kernel

def box22839_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram40_left.bind (run row22839Orientation.signs 1 0x9541))).map Grid.toRows)
def box22839_9_gram41_run0 : Option (Grid 12) := box22839_9_gram41_run0Rows.map Grid.ofRows
theorem box22839_9_gram41_run0_eq : (box22839_9_gram40_left.bind (run row22839Orientation.signs 1 0x9541)) = box22839_9_gram41_run0 := by decide +kernel

theorem box22839_9_gram41_run : box22839_9_gram40_left.bind (run row22839Orientation.signs 1 0x9541) = box22839_9_gram41_run0 :=
  box22839_9_gram41_run0_eq

def box22839_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram41_run0 0 0 0 5 (166794288464647) false).map Grid.toRows)
def box22839_9_gram41_left : Option (Grid 12) := box22839_9_gram41_leftRows.map Grid.ofRows
theorem box22839_9_gram41_left_eq : splitChild? row22839Orientation.signs box22839_9_gram41_run0 0 0 0 5 (166794288464647) false = box22839_9_gram41_left := by decide +kernel

def box22839_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram41_run0 0 0 0 5 (166794288464647) true).map Grid.toRows)
def box22839_9_gram41_right : Option (Grid 12) := box22839_9_gram41_rightRows.map Grid.ofRows
theorem box22839_9_gram41_right_eq : splitChild? row22839Orientation.signs box22839_9_gram41_run0 0 0 0 5 (166794288464647) true = box22839_9_gram41_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
