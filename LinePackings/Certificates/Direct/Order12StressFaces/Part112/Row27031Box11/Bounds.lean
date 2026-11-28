module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27031_11_start : Option (Grid 12) := box27031_11_startRows.map Grid.ofRows
theorem box27031_11_start_eq : (some (angleStart row27031Pattern row27031Cuts (207851678114774, 208221114021707))) = box27031_11_start := by decide +kernel

def box27031_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083))).map Grid.toRows)
def box27031_11_gram0_run0 : Option (Grid 12) := box27031_11_gram0_run0Rows.map Grid.ofRows
theorem box27031_11_gram0_run0_eq : (box27031_11_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083)) = box27031_11_gram0_run0 := by decide +kernel

theorem box27031_11_gram0_run : box27031_11_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083) = box27031_11_gram0_run0 :=
  box27031_11_gram0_run0_eq

def box27031_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_run0 0 0 0 10 (-21083029927479) false).map Grid.toRows)
def box27031_11_gram0_left : Option (Grid 12) := box27031_11_gram0_leftRows.map Grid.ofRows
theorem box27031_11_gram0_left_eq : splitChild? row27031Orientation.signs box27031_11_gram0_run0 0 0 0 10 (-21083029927479) false = box27031_11_gram0_left := by decide +kernel

def box27031_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_run0 0 0 0 10 (-21083029927479) true).map Grid.toRows)
def box27031_11_gram0_right : Option (Grid 12) := box27031_11_gram0_rightRows.map Grid.ofRows
theorem box27031_11_gram0_right_eq : splitChild? row27031Orientation.signs box27031_11_gram0_run0 0 0 0 10 (-21083029927479) true = box27031_11_gram0_right := by decide +kernel

theorem box27031_11_gram1_run : box27031_11_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram0_left

def box27031_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_left 0 0 0 10 (-114652071974593) false).map Grid.toRows)
def box27031_11_gram1_left : Option (Grid 12) := box27031_11_gram1_leftRows.map Grid.ofRows
theorem box27031_11_gram1_left_eq : splitChild? row27031Orientation.signs box27031_11_gram0_left 0 0 0 10 (-114652071974593) false = box27031_11_gram1_left := by decide +kernel

def box27031_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_left 0 0 0 10 (-114652071974593) true).map Grid.toRows)
def box27031_11_gram1_right : Option (Grid 12) := box27031_11_gram1_rightRows.map Grid.ofRows
theorem box27031_11_gram1_right_eq : splitChild? row27031Orientation.signs box27031_11_gram0_left 0 0 0 10 (-114652071974593) true = box27031_11_gram1_right := by decide +kernel

theorem box27031_11_gram2_run : box27031_11_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram1_left

def box27031_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram1_left 0 0 0 7 (116858542213402) false).map Grid.toRows)
def box27031_11_gram2_left : Option (Grid 12) := box27031_11_gram2_leftRows.map Grid.ofRows
theorem box27031_11_gram2_left_eq : splitChild? row27031Orientation.signs box27031_11_gram1_left 0 0 0 7 (116858542213402) false = box27031_11_gram2_left := by decide +kernel

def box27031_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram1_left 0 0 0 7 (116858542213402) true).map Grid.toRows)
def box27031_11_gram2_right : Option (Grid 12) := box27031_11_gram2_rightRows.map Grid.ofRows
theorem box27031_11_gram2_right_eq : splitChild? row27031Orientation.signs box27031_11_gram1_left 0 0 0 7 (116858542213402) true = box27031_11_gram2_right := by decide +kernel

theorem box27031_11_gram111_run : box27031_11_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram1_right

def box27031_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram1_right 0 0 0 7 (116858542213402) false).map Grid.toRows)
def box27031_11_gram111_left : Option (Grid 12) := box27031_11_gram111_leftRows.map Grid.ofRows
theorem box27031_11_gram111_left_eq : splitChild? row27031Orientation.signs box27031_11_gram1_right 0 0 0 7 (116858542213402) false = box27031_11_gram111_left := by decide +kernel

def box27031_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram1_right 0 0 0 7 (116858542213402) true).map Grid.toRows)
def box27031_11_gram111_right : Option (Grid 12) := box27031_11_gram111_rightRows.map Grid.ofRows
theorem box27031_11_gram111_right_eq : splitChild? row27031Orientation.signs box27031_11_gram1_right 0 0 0 7 (116858542213402) true = box27031_11_gram111_right := by decide +kernel

def box27031_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram111_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_11_gram211_run0 : Option (Grid 12) := box27031_11_gram211_run0Rows.map Grid.ofRows
theorem box27031_11_gram211_run0_eq : (box27031_11_gram111_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_11_gram211_run0 := by decide +kernel

theorem box27031_11_gram211_run : box27031_11_gram111_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_11_gram211_run0 :=
  box27031_11_gram211_run0_eq

def box27031_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram211_run0 0 0 4 7 (-116858542213403) false).map Grid.toRows)
def box27031_11_gram211_left : Option (Grid 12) := box27031_11_gram211_leftRows.map Grid.ofRows
theorem box27031_11_gram211_left_eq : splitChild? row27031Orientation.signs box27031_11_gram211_run0 0 0 4 7 (-116858542213403) false = box27031_11_gram211_left := by decide +kernel

def box27031_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram211_run0 0 0 4 7 (-116858542213403) true).map Grid.toRows)
def box27031_11_gram211_right : Option (Grid 12) := box27031_11_gram211_rightRows.map Grid.ofRows
theorem box27031_11_gram211_right_eq : splitChild? row27031Orientation.signs box27031_11_gram211_run0 0 0 4 7 (-116858542213403) true = box27031_11_gram211_right := by decide +kernel

theorem box27031_11_gram356_run : box27031_11_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram0_right

def box27031_11_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_right 0 0 0 10 (72486012119635) false).map Grid.toRows)
def box27031_11_gram356_left : Option (Grid 12) := box27031_11_gram356_leftRows.map Grid.ofRows
theorem box27031_11_gram356_left_eq : splitChild? row27031Orientation.signs box27031_11_gram0_right 0 0 0 10 (72486012119635) false = box27031_11_gram356_left := by decide +kernel

def box27031_11_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram0_right 0 0 0 10 (72486012119635) true).map Grid.toRows)
def box27031_11_gram356_right : Option (Grid 12) := box27031_11_gram356_rightRows.map Grid.ofRows
theorem box27031_11_gram356_right_eq : splitChild? row27031Orientation.signs box27031_11_gram0_right 0 0 0 10 (72486012119635) true = box27031_11_gram356_right := by decide +kernel

theorem box27031_11_gram357_run : box27031_11_gram356_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram356_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram356_left

def box27031_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram356_left 0 0 4 7 (-116858542213403) false).map Grid.toRows)
def box27031_11_gram357_left : Option (Grid 12) := box27031_11_gram357_leftRows.map Grid.ofRows
theorem box27031_11_gram357_left_eq : splitChild? row27031Orientation.signs box27031_11_gram356_left 0 0 4 7 (-116858542213403) false = box27031_11_gram357_left := by decide +kernel

def box27031_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram356_left 0 0 4 7 (-116858542213403) true).map Grid.toRows)
def box27031_11_gram357_right : Option (Grid 12) := box27031_11_gram357_rightRows.map Grid.ofRows
theorem box27031_11_gram357_right_eq : splitChild? row27031Orientation.signs box27031_11_gram356_left 0 0 4 7 (-116858542213403) true = box27031_11_gram357_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
