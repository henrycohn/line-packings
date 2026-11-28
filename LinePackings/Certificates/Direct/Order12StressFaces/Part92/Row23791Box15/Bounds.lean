module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23791_15_start : Option (Grid 12) := box23791_15_startRows.map Grid.ofRows
theorem box23791_15_start_eq : (some (angleStart row23791Pattern row23791Cuts (209329421742506, 209698857649439))) = box23791_15_start := by decide +kernel

def box23791_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_start.bind (run row23791Orientation.signs 1 0x7382))).map Grid.toRows)
def box23791_15_gram0_run0 : Option (Grid 12) := box23791_15_gram0_run0Rows.map Grid.ofRows
theorem box23791_15_gram0_run0_eq : (box23791_15_start.bind (run row23791Orientation.signs 1 0x7382)) = box23791_15_gram0_run0 := by decide +kernel

theorem box23791_15_gram0_run : box23791_15_start.bind (run row23791Orientation.signs 1 0x7382) = box23791_15_gram0_run0 :=
  box23791_15_gram0_run0_eq

def box23791_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram0_run0 0 0 0 7 (127817359282374) false).map Grid.toRows)
def box23791_15_gram0_left : Option (Grid 12) := box23791_15_gram0_leftRows.map Grid.ofRows
theorem box23791_15_gram0_left_eq : splitChild? row23791Orientation.signs box23791_15_gram0_run0 0 0 0 7 (127817359282374) false = box23791_15_gram0_left := by decide +kernel

def box23791_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram0_run0 0 0 0 7 (127817359282374) true).map Grid.toRows)
def box23791_15_gram0_right : Option (Grid 12) := box23791_15_gram0_rightRows.map Grid.ofRows
theorem box23791_15_gram0_right_eq : splitChild? row23791Orientation.signs box23791_15_gram0_run0 0 0 0 7 (127817359282374) true = box23791_15_gram0_right := by decide +kernel

def box23791_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram0_left.bind (run row23791Orientation.signs 11 0x80617082615232102130321021303210216021303210))).map Grid.toRows)
def box23791_15_gram1_run0 : Option (Grid 12) := box23791_15_gram1_run0Rows.map Grid.ofRows
theorem box23791_15_gram1_run0_eq : (box23791_15_gram0_left.bind (run row23791Orientation.signs 11 0x80617082615232102130321021303210216021303210)) = box23791_15_gram1_run0 := by decide +kernel

theorem box23791_15_gram1_run : box23791_15_gram0_left.bind (run row23791Orientation.signs 11 0x80617082615232102130321021303210216021303210) = box23791_15_gram1_run0 :=
  box23791_15_gram1_run0_eq

def box23791_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram1_run0 0 0 0 7 (86876681391933) false).map Grid.toRows)
def box23791_15_gram1_left : Option (Grid 12) := box23791_15_gram1_leftRows.map Grid.ofRows
theorem box23791_15_gram1_left_eq : splitChild? row23791Orientation.signs box23791_15_gram1_run0 0 0 0 7 (86876681391933) false = box23791_15_gram1_left := by decide +kernel

def box23791_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram1_run0 0 0 0 7 (86876681391933) true).map Grid.toRows)
def box23791_15_gram1_right : Option (Grid 12) := box23791_15_gram1_rightRows.map Grid.ofRows
theorem box23791_15_gram1_right_eq : splitChild? row23791Orientation.signs box23791_15_gram1_run0 0 0 0 7 (86876681391933) true = box23791_15_gram1_right := by decide +kernel

theorem box23791_15_gram3_run : box23791_15_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram1_right

def box23791_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram1_right 0 0 1 2 (89422336404581) false).map Grid.toRows)
def box23791_15_gram3_left : Option (Grid 12) := box23791_15_gram3_leftRows.map Grid.ofRows
theorem box23791_15_gram3_left_eq : splitChild? row23791Orientation.signs box23791_15_gram1_right 0 0 1 2 (89422336404581) false = box23791_15_gram3_left := by decide +kernel

def box23791_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram1_right 0 0 1 2 (89422336404581) true).map Grid.toRows)
def box23791_15_gram3_right : Option (Grid 12) := box23791_15_gram3_rightRows.map Grid.ofRows
theorem box23791_15_gram3_right_eq : splitChild? row23791Orientation.signs box23791_15_gram1_right 0 0 1 2 (89422336404581) true = box23791_15_gram3_right := by decide +kernel

theorem box23791_15_gram44_run : box23791_15_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram0_right

def box23791_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram0_right 0 0 0 7 (168758108465906) false).map Grid.toRows)
def box23791_15_gram44_left : Option (Grid 12) := box23791_15_gram44_leftRows.map Grid.ofRows
theorem box23791_15_gram44_left_eq : splitChild? row23791Orientation.signs box23791_15_gram0_right 0 0 0 7 (168758108465906) false = box23791_15_gram44_left := by decide +kernel

def box23791_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram0_right 0 0 0 7 (168758108465906) true).map Grid.toRows)
def box23791_15_gram44_right : Option (Grid 12) := box23791_15_gram44_rightRows.map Grid.ofRows
theorem box23791_15_gram44_right_eq : splitChild? row23791Orientation.signs box23791_15_gram0_right 0 0 0 7 (168758108465906) true = box23791_15_gram44_right := by decide +kernel

theorem box23791_15_gram45_run : box23791_15_gram44_left.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram44_left :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram44_left

def box23791_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram44_left 0 0 1 2 (89422336404581) false).map Grid.toRows)
def box23791_15_gram45_left : Option (Grid 12) := box23791_15_gram45_leftRows.map Grid.ofRows
theorem box23791_15_gram45_left_eq : splitChild? row23791Orientation.signs box23791_15_gram44_left 0 0 1 2 (89422336404581) false = box23791_15_gram45_left := by decide +kernel

def box23791_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram44_left 0 0 1 2 (89422336404581) true).map Grid.toRows)
def box23791_15_gram45_right : Option (Grid 12) := box23791_15_gram45_rightRows.map Grid.ofRows
theorem box23791_15_gram45_right_eq : splitChild? row23791Orientation.signs box23791_15_gram44_left 0 0 1 2 (89422336404581) true = box23791_15_gram45_right := by decide +kernel

theorem box23791_15_gram74_run : box23791_15_gram44_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram44_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram44_right

def box23791_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram44_right 0 0 1 2 (89422336404581) false).map Grid.toRows)
def box23791_15_gram74_left : Option (Grid 12) := box23791_15_gram74_leftRows.map Grid.ofRows
theorem box23791_15_gram74_left_eq : splitChild? row23791Orientation.signs box23791_15_gram44_right 0 0 1 2 (89422336404581) false = box23791_15_gram74_left := by decide +kernel

def box23791_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram44_right 0 0 1 2 (89422336404581) true).map Grid.toRows)
def box23791_15_gram74_right : Option (Grid 12) := box23791_15_gram74_rightRows.map Grid.ofRows
theorem box23791_15_gram74_right_eq : splitChild? row23791Orientation.signs box23791_15_gram44_right 0 0 1 2 (89422336404581) true = box23791_15_gram74_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
