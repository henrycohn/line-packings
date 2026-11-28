module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12898_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12898_13_start : Option (Grid 12) := box12898_13_startRows.map Grid.ofRows
theorem box12898_13_start_eq : (some (angleStart row12898Pattern row12898Cuts (208590549928640, 208959985835573))) = box12898_13_start := by decide +kernel

def box12898_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_start.bind (run row12898Orientation.signs 12 0x21306032326060323260a9426032b29564a3a2637263a063))).map Grid.toRows)
def box12898_13_gram0_run0 : Option (Grid 12) := box12898_13_gram0_run0Rows.map Grid.ofRows
theorem box12898_13_gram0_run0_eq : (box12898_13_start.bind (run row12898Orientation.signs 12 0x21306032326060323260a9426032b29564a3a2637263a063)) = box12898_13_gram0_run0 := by decide +kernel

theorem box12898_13_gram0_run : box12898_13_start.bind (run row12898Orientation.signs 12 0x21306032326060323260a9426032b29564a3a2637263a063) = box12898_13_gram0_run0 :=
  box12898_13_gram0_run0_eq

def box12898_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram0_run0 0 0 6 7 (118321138968950) false).map Grid.toRows)
def box12898_13_gram0_left : Option (Grid 12) := box12898_13_gram0_leftRows.map Grid.ofRows
theorem box12898_13_gram0_left_eq : splitChild? row12898Orientation.signs box12898_13_gram0_run0 0 0 6 7 (118321138968950) false = box12898_13_gram0_left := by decide +kernel

def box12898_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram0_run0 0 0 6 7 (118321138968950) true).map Grid.toRows)
def box12898_13_gram0_right : Option (Grid 12) := box12898_13_gram0_rightRows.map Grid.ofRows
theorem box12898_13_gram0_right_eq : splitChild? row12898Orientation.signs box12898_13_gram0_run0 0 0 6 7 (118321138968950) true = box12898_13_gram0_right := by decide +kernel

theorem box12898_13_gram1_run : box12898_13_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram0_left

def box12898_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram0_left 0 0 7 8 (117210918677219) false).map Grid.toRows)
def box12898_13_gram1_left : Option (Grid 12) := box12898_13_gram1_leftRows.map Grid.ofRows
theorem box12898_13_gram1_left_eq : splitChild? row12898Orientation.signs box12898_13_gram0_left 0 0 7 8 (117210918677219) false = box12898_13_gram1_left := by decide +kernel

def box12898_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram0_left 0 0 7 8 (117210918677219) true).map Grid.toRows)
def box12898_13_gram1_right : Option (Grid 12) := box12898_13_gram1_rightRows.map Grid.ofRows
theorem box12898_13_gram1_right_eq : splitChild? row12898Orientation.signs box12898_13_gram0_left 0 0 7 8 (117210918677219) true = box12898_13_gram1_right := by decide +kernel

theorem box12898_13_gram37_run : box12898_13_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram1_right

def box12898_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram1_right 0 0 6 7 (73001715535639) false).map Grid.toRows)
def box12898_13_gram37_left : Option (Grid 12) := box12898_13_gram37_leftRows.map Grid.ofRows
theorem box12898_13_gram37_left_eq : splitChild? row12898Orientation.signs box12898_13_gram1_right 0 0 6 7 (73001715535639) false = box12898_13_gram37_left := by decide +kernel

def box12898_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram1_right 0 0 6 7 (73001715535639) true).map Grid.toRows)
def box12898_13_gram37_right : Option (Grid 12) := box12898_13_gram37_rightRows.map Grid.ofRows
theorem box12898_13_gram37_right_eq : splitChild? row12898Orientation.signs box12898_13_gram1_right 0 0 6 7 (73001715535639) true = box12898_13_gram37_right := by decide +kernel

theorem box12898_13_gram38_run : box12898_13_gram37_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram37_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram37_left

def box12898_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram37_left 0 0 7 8 (159974496944795) false).map Grid.toRows)
def box12898_13_gram38_left : Option (Grid 12) := box12898_13_gram38_leftRows.map Grid.ofRows
theorem box12898_13_gram38_left_eq : splitChild? row12898Orientation.signs box12898_13_gram37_left 0 0 7 8 (159974496944795) false = box12898_13_gram38_left := by decide +kernel

def box12898_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram37_left 0 0 7 8 (159974496944795) true).map Grid.toRows)
def box12898_13_gram38_right : Option (Grid 12) := box12898_13_gram38_rightRows.map Grid.ofRows
theorem box12898_13_gram38_right_eq : splitChild? row12898Orientation.signs box12898_13_gram37_left 0 0 7 8 (159974496944795) true = box12898_13_gram38_right := by decide +kernel

theorem box12898_13_gram39_run : box12898_13_gram38_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram38_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram38_left

def box12898_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram38_left 0 0 6 7 (50342003818983) false).map Grid.toRows)
def box12898_13_gram39_left : Option (Grid 12) := box12898_13_gram39_leftRows.map Grid.ofRows
theorem box12898_13_gram39_left_eq : splitChild? row12898Orientation.signs box12898_13_gram38_left 0 0 6 7 (50342003818983) false = box12898_13_gram39_left := by decide +kernel

def box12898_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram38_left 0 0 6 7 (50342003818983) true).map Grid.toRows)
def box12898_13_gram39_right : Option (Grid 12) := box12898_13_gram39_rightRows.map Grid.ofRows
theorem box12898_13_gram39_right_eq : splitChild? row12898Orientation.signs box12898_13_gram38_left 0 0 6 7 (50342003818983) true = box12898_13_gram39_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
