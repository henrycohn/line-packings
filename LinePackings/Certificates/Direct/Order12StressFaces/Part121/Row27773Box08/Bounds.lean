module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27773_8_start : Option (Grid 12) := box27773_8_startRows.map Grid.ofRows
theorem box27773_8_start_eq : (some (angleStart row27773Pattern row27773Cuts (206743370393976, 207112806300908))) = box27773_8_start := by decide +kernel

def box27773_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_start.bind (run row27773Orientation.signs 7 0x213032102130a6b4b7649264a781))).map Grid.toRows)
def box27773_8_gram0_run0 : Option (Grid 12) := box27773_8_gram0_run0Rows.map Grid.ofRows
theorem box27773_8_gram0_run0_eq : (box27773_8_start.bind (run row27773Orientation.signs 7 0x213032102130a6b4b7649264a781)) = box27773_8_gram0_run0 := by decide +kernel

theorem box27773_8_gram0_run : box27773_8_start.bind (run row27773Orientation.signs 7 0x213032102130a6b4b7649264a781) = box27773_8_gram0_run0 :=
  box27773_8_gram0_run0_eq

def box27773_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_run0 0 0 0 5 (116833522949415) false).map Grid.toRows)
def box27773_8_gram0_left : Option (Grid 12) := box27773_8_gram0_leftRows.map Grid.ofRows
theorem box27773_8_gram0_left_eq : splitChild? row27773Orientation.signs box27773_8_gram0_run0 0 0 0 5 (116833522949415) false = box27773_8_gram0_left := by decide +kernel

def box27773_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_run0 0 0 0 5 (116833522949415) true).map Grid.toRows)
def box27773_8_gram0_right : Option (Grid 12) := box27773_8_gram0_rightRows.map Grid.ofRows
theorem box27773_8_gram0_right_eq : splitChild? row27773Orientation.signs box27773_8_gram0_run0 0 0 0 5 (116833522949415) true = box27773_8_gram0_right := by decide +kernel

theorem box27773_8_gram1_run : box27773_8_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_8_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_8_gram0_left

def box27773_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_left 0 0 1 2 (87516924846800) false).map Grid.toRows)
def box27773_8_gram1_left : Option (Grid 12) := box27773_8_gram1_leftRows.map Grid.ofRows
theorem box27773_8_gram1_left_eq : splitChild? row27773Orientation.signs box27773_8_gram0_left 0 0 1 2 (87516924846800) false = box27773_8_gram1_left := by decide +kernel

def box27773_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_left 0 0 1 2 (87516924846800) true).map Grid.toRows)
def box27773_8_gram1_right : Option (Grid 12) := box27773_8_gram1_rightRows.map Grid.ofRows
theorem box27773_8_gram1_right_eq : splitChild? row27773Orientation.signs box27773_8_gram0_left 0 0 1 2 (87516924846800) true = box27773_8_gram1_right := by decide +kernel

def box27773_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_8_gram2_run0 : Option (Grid 12) := box27773_8_gram2_run0Rows.map Grid.ofRows
theorem box27773_8_gram2_run0_eq : (box27773_8_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_8_gram2_run0 := by decide +kernel

theorem box27773_8_gram2_run : box27773_8_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_8_gram2_run0 :=
  box27773_8_gram2_run0_eq

def box27773_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram2_run0 0 0 0 5 (71693881273668) false).map Grid.toRows)
def box27773_8_gram2_left : Option (Grid 12) := box27773_8_gram2_leftRows.map Grid.ofRows
theorem box27773_8_gram2_left_eq : splitChild? row27773Orientation.signs box27773_8_gram2_run0 0 0 0 5 (71693881273668) false = box27773_8_gram2_left := by decide +kernel

def box27773_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram2_run0 0 0 0 5 (71693881273668) true).map Grid.toRows)
def box27773_8_gram2_right : Option (Grid 12) := box27773_8_gram2_rightRows.map Grid.ofRows
theorem box27773_8_gram2_right_eq : splitChild? row27773Orientation.signs box27773_8_gram2_run0 0 0 0 5 (71693881273668) true = box27773_8_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
