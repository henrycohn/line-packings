module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box13231_4_start : Option (Grid 12) := box13231_4_startRows.map Grid.ofRows
theorem box13231_4_start_eq : (some (angleStart row13231Pattern row13231Cuts (205265626766245, 205635062673177))) = box13231_4_start := by decide +kernel

def box13231_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697))).map Grid.toRows)
def box13231_4_gram0_run0 : Option (Grid 12) := box13231_4_gram0_run0Rows.map Grid.ofRows
theorem box13231_4_gram0_run0_eq : (box13231_4_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697)) = box13231_4_gram0_run0 := by decide +kernel

theorem box13231_4_gram0_run : box13231_4_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697) = box13231_4_gram0_run0 :=
  box13231_4_gram0_run0_eq

def box13231_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram0_run0 0 0 3 4 (111770001300543) false).map Grid.toRows)
def box13231_4_gram0_left : Option (Grid 12) := box13231_4_gram0_leftRows.map Grid.ofRows
theorem box13231_4_gram0_left_eq : splitChild? row13231Orientation.signs box13231_4_gram0_run0 0 0 3 4 (111770001300543) false = box13231_4_gram0_left := by decide +kernel

def box13231_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram0_run0 0 0 3 4 (111770001300543) true).map Grid.toRows)
def box13231_4_gram0_right : Option (Grid 12) := box13231_4_gram0_rightRows.map Grid.ofRows
theorem box13231_4_gram0_right_eq : splitChild? row13231Orientation.signs box13231_4_gram0_run0 0 0 3 4 (111770001300543) true = box13231_4_gram0_right := by decide +kernel

theorem box13231_4_gram1_run : box13231_4_gram0_left.bind (run row13231Orientation.signs 0 0x0) = box13231_4_gram0_left :=
  run_from_zero row13231Orientation.signs 0 box13231_4_gram0_left

def box13231_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram0_left 0 0 4 7 (-103692110081250) false).map Grid.toRows)
def box13231_4_gram1_left : Option (Grid 12) := box13231_4_gram1_leftRows.map Grid.ofRows
theorem box13231_4_gram1_left_eq : splitChild? row13231Orientation.signs box13231_4_gram0_left 0 0 4 7 (-103692110081250) false = box13231_4_gram1_left := by decide +kernel

def box13231_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram0_left 0 0 4 7 (-103692110081250) true).map Grid.toRows)
def box13231_4_gram1_right : Option (Grid 12) := box13231_4_gram1_rightRows.map Grid.ofRows
theorem box13231_4_gram1_right_eq : splitChild? row13231Orientation.signs box13231_4_gram0_left 0 0 4 7 (-103692110081250) true = box13231_4_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
