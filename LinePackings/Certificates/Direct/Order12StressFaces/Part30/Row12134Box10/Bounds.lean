module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box12134_10_start : Option (Grid 12) := box12134_10_startRows.map Grid.ofRows
theorem box12134_10_start_eq : (some (angleStart row12134Pattern row12134Cuts (207482242207841, 207851678114774))) = box12134_10_start := by decide +kernel

def box12134_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_start.bind (run row12134Orientation.signs 13 0x321021303210213032102130a8b596b586b592b5b76565b24371))).map Grid.toRows)
def box12134_10_gram0_run0 : Option (Grid 12) := box12134_10_gram0_run0Rows.map Grid.ofRows
theorem box12134_10_gram0_run0_eq : (box12134_10_start.bind (run row12134Orientation.signs 13 0x321021303210213032102130a8b596b586b592b5b76565b24371)) = box12134_10_gram0_run0 := by decide +kernel

theorem box12134_10_gram0_run : box12134_10_start.bind (run row12134Orientation.signs 13 0x321021303210213032102130a8b596b586b592b5b76565b24371) = box12134_10_gram0_run0 :=
  box12134_10_gram0_run0_eq

def box12134_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram0_run0 0 0 3 9 (116128698489512) false).map Grid.toRows)
def box12134_10_gram0_left : Option (Grid 12) := box12134_10_gram0_leftRows.map Grid.ofRows
theorem box12134_10_gram0_left_eq : splitChild? row12134Orientation.signs box12134_10_gram0_run0 0 0 3 9 (116128698489512) false = box12134_10_gram0_left := by decide +kernel

def box12134_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram0_run0 0 0 3 9 (116128698489512) true).map Grid.toRows)
def box12134_10_gram0_right : Option (Grid 12) := box12134_10_gram0_rightRows.map Grid.ofRows
theorem box12134_10_gram0_right_eq : splitChild? row12134Orientation.signs box12134_10_gram0_run0 0 0 3 9 (116128698489512) true = box12134_10_gram0_right := by decide +kernel

theorem box12134_10_gram1_run : box12134_10_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram0_left

def box12134_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram0_left 0 0 3 10 (-116128698489512) false).map Grid.toRows)
def box12134_10_gram1_left : Option (Grid 12) := box12134_10_gram1_leftRows.map Grid.ofRows
theorem box12134_10_gram1_left_eq : splitChild? row12134Orientation.signs box12134_10_gram0_left 0 0 3 10 (-116128698489512) false = box12134_10_gram1_left := by decide +kernel

def box12134_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram0_left 0 0 3 10 (-116128698489512) true).map Grid.toRows)
def box12134_10_gram1_right : Option (Grid 12) := box12134_10_gram1_rightRows.map Grid.ofRows
theorem box12134_10_gram1_right_eq : splitChild? row12134Orientation.signs box12134_10_gram0_left 0 0 3 10 (-116128698489512) true = box12134_10_gram1_right := by decide +kernel

theorem box12134_10_gram39_run : box12134_10_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram1_right

def box12134_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram1_right 0 0 9 10 (116128698489512) false).map Grid.toRows)
def box12134_10_gram39_left : Option (Grid 12) := box12134_10_gram39_leftRows.map Grid.ofRows
theorem box12134_10_gram39_left_eq : splitChild? row12134Orientation.signs box12134_10_gram1_right 0 0 9 10 (116128698489512) false = box12134_10_gram39_left := by decide +kernel

def box12134_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram1_right 0 0 9 10 (116128698489512) true).map Grid.toRows)
def box12134_10_gram39_right : Option (Grid 12) := box12134_10_gram39_rightRows.map Grid.ofRows
theorem box12134_10_gram39_right_eq : splitChild? row12134Orientation.signs box12134_10_gram1_right 0 0 9 10 (116128698489512) true = box12134_10_gram39_right := by decide +kernel

def box12134_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram0_right.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
def box12134_10_gram116_run0 : Option (Grid 12) := box12134_10_gram116_run0Rows.map Grid.ofRows
theorem box12134_10_gram116_run0_eq : (box12134_10_gram0_right.bind (run row12134Orientation.signs 1 0x5398)) = box12134_10_gram116_run0 := by decide +kernel

theorem box12134_10_gram116_run : box12134_10_gram0_right.bind (run row12134Orientation.signs 1 0x5398) = box12134_10_gram116_run0 :=
  box12134_10_gram116_run0_eq

def box12134_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram116_run0 0 0 3 10 (-116128698489512) false).map Grid.toRows)
def box12134_10_gram116_left : Option (Grid 12) := box12134_10_gram116_leftRows.map Grid.ofRows
theorem box12134_10_gram116_left_eq : splitChild? row12134Orientation.signs box12134_10_gram116_run0 0 0 3 10 (-116128698489512) false = box12134_10_gram116_left := by decide +kernel

def box12134_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram116_run0 0 0 3 10 (-116128698489512) true).map Grid.toRows)
def box12134_10_gram116_right : Option (Grid 12) := box12134_10_gram116_rightRows.map Grid.ofRows
theorem box12134_10_gram116_right_eq : splitChild? row12134Orientation.signs box12134_10_gram116_run0 0 0 3 10 (-116128698489512) true = box12134_10_gram116_right := by decide +kernel

theorem box12134_10_gram148_run : box12134_10_gram116_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram116_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram116_right

def box12134_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram116_right 0 0 9 10 (116128698489512) false).map Grid.toRows)
def box12134_10_gram148_left : Option (Grid 12) := box12134_10_gram148_leftRows.map Grid.ofRows
theorem box12134_10_gram148_left_eq : splitChild? row12134Orientation.signs box12134_10_gram116_right 0 0 9 10 (116128698489512) false = box12134_10_gram148_left := by decide +kernel

def box12134_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram116_right 0 0 9 10 (116128698489512) true).map Grid.toRows)
def box12134_10_gram148_right : Option (Grid 12) := box12134_10_gram148_rightRows.map Grid.ofRows
theorem box12134_10_gram148_right_eq : splitChild? row12134Orientation.signs box12134_10_gram116_right 0 0 9 10 (116128698489512) true = box12134_10_gram148_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
