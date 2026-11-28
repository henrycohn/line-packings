module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27029_9_start : Option (Grid 12) := box27029_9_startRows.map Grid.ofRows
theorem box27029_9_start_eq : (some (angleStart row27029Pattern row27029Cuts (207112806300908, 207482242207841))) = box27029_9_start := by decide +kernel

def box27029_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_start.bind (run row27029Orientation.signs 8 0x5410502121505021a3b5b35261528271))).map Grid.toRows)
def box27029_9_gram0_run0 : Option (Grid 12) := box27029_9_gram0_run0Rows.map Grid.ofRows
theorem box27029_9_gram0_run0_eq : (box27029_9_start.bind (run row27029Orientation.signs 8 0x5410502121505021a3b5b35261528271)) = box27029_9_gram0_run0 := by decide +kernel

theorem box27029_9_gram0_run : box27029_9_start.bind (run row27029Orientation.signs 8 0x5410502121505021a3b5b35261528271) = box27029_9_gram0_run0 :=
  box27029_9_gram0_run0_eq

def box27029_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram0_run0 0 0 1 11 (121260085306656) false).map Grid.toRows)
def box27029_9_gram0_left : Option (Grid 12) := box27029_9_gram0_leftRows.map Grid.ofRows
theorem box27029_9_gram0_left_eq : splitChild? row27029Orientation.signs box27029_9_gram0_run0 0 0 1 11 (121260085306656) false = box27029_9_gram0_left := by decide +kernel

def box27029_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram0_run0 0 0 1 11 (121260085306656) true).map Grid.toRows)
def box27029_9_gram0_right : Option (Grid 12) := box27029_9_gram0_rightRows.map Grid.ofRows
theorem box27029_9_gram0_right_eq : splitChild? row27029Orientation.signs box27029_9_gram0_run0 0 0 1 11 (121260085306656) true = box27029_9_gram0_right := by decide +kernel

def box27029_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
def box27029_9_gram42_run0 : Option (Grid 12) := box27029_9_gram42_run0Rows.map Grid.ofRows
theorem box27029_9_gram42_run0_eq : (box27029_9_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_9_gram42_run0 := by decide +kernel

theorem box27029_9_gram42_run : box27029_9_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_9_gram42_run0 :=
  box27029_9_gram42_run0_eq

def box27029_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram42_run0 0 0 3 11 (-76852480779378) false).map Grid.toRows)
def box27029_9_gram42_left : Option (Grid 12) := box27029_9_gram42_leftRows.map Grid.ofRows
theorem box27029_9_gram42_left_eq : splitChild? row27029Orientation.signs box27029_9_gram42_run0 0 0 3 11 (-76852480779378) false = box27029_9_gram42_left := by decide +kernel

def box27029_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram42_run0 0 0 3 11 (-76852480779378) true).map Grid.toRows)
def box27029_9_gram42_right : Option (Grid 12) := box27029_9_gram42_rightRows.map Grid.ofRows
theorem box27029_9_gram42_right_eq : splitChild? row27029Orientation.signs box27029_9_gram42_run0 0 0 3 11 (-76852480779378) true = box27029_9_gram42_right := by decide +kernel

theorem box27029_9_gram44_run : box27029_9_gram42_right.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram42_right :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram42_right

def box27029_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram42_right 0 0 1 11 (164371163757248) false).map Grid.toRows)
def box27029_9_gram44_left : Option (Grid 12) := box27029_9_gram44_leftRows.map Grid.ofRows
theorem box27029_9_gram44_left_eq : splitChild? row27029Orientation.signs box27029_9_gram42_right 0 0 1 11 (164371163757248) false = box27029_9_gram44_left := by decide +kernel

def box27029_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram42_right 0 0 1 11 (164371163757248) true).map Grid.toRows)
def box27029_9_gram44_right : Option (Grid 12) := box27029_9_gram44_rightRows.map Grid.ofRows
theorem box27029_9_gram44_right_eq : splitChild? row27029Orientation.signs box27029_9_gram42_right 0 0 1 11 (164371163757248) true = box27029_9_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
