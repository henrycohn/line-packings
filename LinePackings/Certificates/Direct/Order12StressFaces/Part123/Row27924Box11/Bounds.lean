module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27924_11_start : Option (Grid 12) := box27924_11_startRows.map Grid.ofRows
theorem box27924_11_start_eq : (some (angleStart row27924Pattern row27924Cuts (207851678114774, 208221114021707))) = box27924_11_start := by decide +kernel

def box27924_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_start.bind (run row27924Orientation.signs 3 0x7398a184b093))).map Grid.toRows)
def box27924_11_gram0_run0 : Option (Grid 12) := box27924_11_gram0_run0Rows.map Grid.ofRows
theorem box27924_11_gram0_run0_eq : (box27924_11_start.bind (run row27924Orientation.signs 3 0x7398a184b093)) = box27924_11_gram0_run0 := by decide +kernel

theorem box27924_11_gram0_run : box27924_11_start.bind (run row27924Orientation.signs 3 0x7398a184b093) = box27924_11_gram0_run0 :=
  box27924_11_gram0_run0_eq

def box27924_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram0_run0 0 0 1 7 (-113058020434849) false).map Grid.toRows)
def box27924_11_gram0_left : Option (Grid 12) := box27924_11_gram0_leftRows.map Grid.ofRows
theorem box27924_11_gram0_left_eq : splitChild? row27924Orientation.signs box27924_11_gram0_run0 0 0 1 7 (-113058020434849) false = box27924_11_gram0_left := by decide +kernel

def box27924_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram0_run0 0 0 1 7 (-113058020434849) true).map Grid.toRows)
def box27924_11_gram0_right : Option (Grid 12) := box27924_11_gram0_rightRows.map Grid.ofRows
theorem box27924_11_gram0_right_eq : splitChild? row27924Orientation.signs box27924_11_gram0_run0 0 0 1 7 (-113058020434849) true = box27924_11_gram0_right := by decide +kernel

theorem box27924_11_gram14_run : box27924_11_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_11_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_11_gram0_right

def box27924_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram0_right 0 0 3 7 (100742302149130) false).map Grid.toRows)
def box27924_11_gram14_left : Option (Grid 12) := box27924_11_gram14_leftRows.map Grid.ofRows
theorem box27924_11_gram14_left_eq : splitChild? row27924Orientation.signs box27924_11_gram0_right 0 0 3 7 (100742302149130) false = box27924_11_gram14_left := by decide +kernel

def box27924_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram0_right 0 0 3 7 (100742302149130) true).map Grid.toRows)
def box27924_11_gram14_right : Option (Grid 12) := box27924_11_gram14_rightRows.map Grid.ofRows
theorem box27924_11_gram14_right_eq : splitChild? row27924Orientation.signs box27924_11_gram0_right 0 0 3 7 (100742302149130) true = box27924_11_gram14_right := by decide +kernel

theorem box27924_11_gram15_run : box27924_11_gram14_left.bind (run row27924Orientation.signs 0 0x0) = box27924_11_gram14_left :=
  run_from_zero row27924Orientation.signs 0 box27924_11_gram14_left

def box27924_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram14_left 0 0 1 7 (-69276995419974) false).map Grid.toRows)
def box27924_11_gram15_left : Option (Grid 12) := box27924_11_gram15_leftRows.map Grid.ofRows
theorem box27924_11_gram15_left_eq : splitChild? row27924Orientation.signs box27924_11_gram14_left 0 0 1 7 (-69276995419974) false = box27924_11_gram15_left := by decide +kernel

def box27924_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram14_left 0 0 1 7 (-69276995419974) true).map Grid.toRows)
def box27924_11_gram15_right : Option (Grid 12) := box27924_11_gram15_rightRows.map Grid.ofRows
theorem box27924_11_gram15_right_eq : splitChild? row27924Orientation.signs box27924_11_gram14_left 0 0 1 7 (-69276995419974) true = box27924_11_gram15_right := by decide +kernel

def box27924_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram15_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
def box27924_11_gram16_run0 : Option (Grid 12) := box27924_11_gram16_run0Rows.map Grid.ofRows
theorem box27924_11_gram16_run0_eq : (box27924_11_gram15_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_11_gram16_run0 := by decide +kernel

theorem box27924_11_gram16_run : box27924_11_gram15_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_11_gram16_run0 :=
  box27924_11_gram16_run0_eq

def box27924_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_run0 0 0 3 7 (63119136277114) false).map Grid.toRows)
def box27924_11_gram16_left : Option (Grid 12) := box27924_11_gram16_leftRows.map Grid.ofRows
theorem box27924_11_gram16_left_eq : splitChild? row27924Orientation.signs box27924_11_gram16_run0 0 0 3 7 (63119136277114) false = box27924_11_gram16_left := by decide +kernel

def box27924_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_run0 0 0 3 7 (63119136277114) true).map Grid.toRows)
def box27924_11_gram16_right : Option (Grid 12) := box27924_11_gram16_rightRows.map Grid.ofRows
theorem box27924_11_gram16_right_eq : splitChild? row27924Orientation.signs box27924_11_gram16_run0 0 0 3 7 (63119136277114) true = box27924_11_gram16_right := by decide +kernel

theorem box27924_11_gram17_run : box27924_11_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_11_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_11_gram16_left

def box27924_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_left 0 0 1 7 (-91167507927412) false).map Grid.toRows)
def box27924_11_gram17_left : Option (Grid 12) := box27924_11_gram17_leftRows.map Grid.ofRows
theorem box27924_11_gram17_left_eq : splitChild? row27924Orientation.signs box27924_11_gram16_left 0 0 1 7 (-91167507927412) false = box27924_11_gram17_left := by decide +kernel

def box27924_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram16_left 0 0 1 7 (-91167507927412) true).map Grid.toRows)
def box27924_11_gram17_right : Option (Grid 12) := box27924_11_gram17_rightRows.map Grid.ofRows
theorem box27924_11_gram17_right_eq : splitChild? row27924Orientation.signs box27924_11_gram16_left 0 0 1 7 (-91167507927412) true = box27924_11_gram17_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
