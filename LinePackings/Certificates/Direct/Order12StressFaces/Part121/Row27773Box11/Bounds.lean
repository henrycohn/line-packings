module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27773_11_start : Option (Grid 12) := box27773_11_startRows.map Grid.ofRows
theorem box27773_11_start_eq : (some (angleStart row27773Pattern row27773Cuts (207851678114774, 208221114021707))) = box27773_11_start := by decide +kernel

def box27773_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764a78192402130))).map Grid.toRows)
def box27773_11_gram0_run0 : Option (Grid 12) := box27773_11_gram0_run0Rows.map Grid.ofRows
theorem box27773_11_gram0_run0_eq : (box27773_11_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764a78192402130)) = box27773_11_gram0_run0 := by decide +kernel

theorem box27773_11_gram0_run : box27773_11_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764a78192402130) = box27773_11_gram0_run0 :=
  box27773_11_gram0_run0_eq

def box27773_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_run0 0 0 0 5 (118922601472234) false).map Grid.toRows)
def box27773_11_gram0_left : Option (Grid 12) := box27773_11_gram0_leftRows.map Grid.ofRows
theorem box27773_11_gram0_left_eq : splitChild? row27773Orientation.signs box27773_11_gram0_run0 0 0 0 5 (118922601472234) false = box27773_11_gram0_left := by decide +kernel

def box27773_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_run0 0 0 0 5 (118922601472234) true).map Grid.toRows)
def box27773_11_gram0_right : Option (Grid 12) := box27773_11_gram0_rightRows.map Grid.ofRows
theorem box27773_11_gram0_right_eq : splitChild? row27773Orientation.signs box27773_11_gram0_run0 0 0 0 5 (118922601472234) true = box27773_11_gram0_right := by decide +kernel

theorem box27773_11_gram1_run : box27773_11_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram0_left

def box27773_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_left 0 0 1 2 (89969324970444) false).map Grid.toRows)
def box27773_11_gram1_left : Option (Grid 12) := box27773_11_gram1_leftRows.map Grid.ofRows
theorem box27773_11_gram1_left_eq : splitChild? row27773Orientation.signs box27773_11_gram0_left 0 0 1 2 (89969324970444) false = box27773_11_gram1_left := by decide +kernel

def box27773_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_left 0 0 1 2 (89969324970444) true).map Grid.toRows)
def box27773_11_gram1_right : Option (Grid 12) := box27773_11_gram1_rightRows.map Grid.ofRows
theorem box27773_11_gram1_right_eq : splitChild? row27773Orientation.signs box27773_11_gram0_left 0 0 1 2 (89969324970444) true = box27773_11_gram1_right := by decide +kernel

def box27773_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_11_gram2_run0 : Option (Grid 12) := box27773_11_gram2_run0Rows.map Grid.ofRows
theorem box27773_11_gram2_run0_eq : (box27773_11_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_11_gram2_run0 := by decide +kernel

theorem box27773_11_gram2_run : box27773_11_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_11_gram2_run0 :=
  box27773_11_gram2_run0_eq

def box27773_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram2_run0 0 0 0 5 (74273345197498) false).map Grid.toRows)
def box27773_11_gram2_left : Option (Grid 12) := box27773_11_gram2_leftRows.map Grid.ofRows
theorem box27773_11_gram2_left_eq : splitChild? row27773Orientation.signs box27773_11_gram2_run0 0 0 0 5 (74273345197498) false = box27773_11_gram2_left := by decide +kernel

def box27773_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram2_run0 0 0 0 5 (74273345197498) true).map Grid.toRows)
def box27773_11_gram2_right : Option (Grid 12) := box27773_11_gram2_rightRows.map Grid.ofRows
theorem box27773_11_gram2_right_eq : splitChild? row27773Orientation.signs box27773_11_gram2_run0 0 0 0 5 (74273345197498) true = box27773_11_gram2_right := by decide +kernel

theorem box27773_11_gram6_run : box27773_11_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram2_right

def box27773_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram2_right 0 0 1 2 (57732647687771) false).map Grid.toRows)
def box27773_11_gram6_left : Option (Grid 12) := box27773_11_gram6_leftRows.map Grid.ofRows
theorem box27773_11_gram6_left_eq : splitChild? row27773Orientation.signs box27773_11_gram2_right 0 0 1 2 (57732647687771) false = box27773_11_gram6_left := by decide +kernel

def box27773_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram2_right 0 0 1 2 (57732647687771) true).map Grid.toRows)
def box27773_11_gram6_right : Option (Grid 12) := box27773_11_gram6_rightRows.map Grid.ofRows
theorem box27773_11_gram6_right_eq : splitChild? row27773Orientation.signs box27773_11_gram2_right 0 0 1 2 (57732647687771) true = box27773_11_gram6_right := by decide +kernel

theorem box27773_11_gram54_run : box27773_11_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram0_right

def box27773_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_right 0 0 1 2 (89969324970444) false).map Grid.toRows)
def box27773_11_gram54_left : Option (Grid 12) := box27773_11_gram54_leftRows.map Grid.ofRows
theorem box27773_11_gram54_left_eq : splitChild? row27773Orientation.signs box27773_11_gram0_right 0 0 1 2 (89969324970444) false = box27773_11_gram54_left := by decide +kernel

def box27773_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram0_right 0 0 1 2 (89969324970444) true).map Grid.toRows)
def box27773_11_gram54_right : Option (Grid 12) := box27773_11_gram54_rightRows.map Grid.ofRows
theorem box27773_11_gram54_right_eq : splitChild? row27773Orientation.signs box27773_11_gram0_right 0 0 1 2 (89969324970444) true = box27773_11_gram54_right := by decide +kernel

def box27773_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram54_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_11_gram55_run0 : Option (Grid 12) := box27773_11_gram55_run0Rows.map Grid.ofRows
theorem box27773_11_gram55_run0_eq : (box27773_11_gram54_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_11_gram55_run0 := by decide +kernel

theorem box27773_11_gram55_run : box27773_11_gram54_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_11_gram55_run0 :=
  box27773_11_gram55_run0_eq

def box27773_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram55_run0 0 0 0 5 (163571857746970) false).map Grid.toRows)
def box27773_11_gram55_left : Option (Grid 12) := box27773_11_gram55_leftRows.map Grid.ofRows
theorem box27773_11_gram55_left_eq : splitChild? row27773Orientation.signs box27773_11_gram55_run0 0 0 0 5 (163571857746970) false = box27773_11_gram55_left := by decide +kernel

def box27773_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram55_run0 0 0 0 5 (163571857746970) true).map Grid.toRows)
def box27773_11_gram55_right : Option (Grid 12) := box27773_11_gram55_rightRows.map Grid.ofRows
theorem box27773_11_gram55_right_eq : splitChild? row27773Orientation.signs box27773_11_gram55_run0 0 0 0 5 (163571857746970) true = box27773_11_gram55_right := by decide +kernel

def box27773_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram55_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_11_gram56_run0 : Option (Grid 12) := box27773_11_gram56_run0Rows.map Grid.ofRows
theorem box27773_11_gram56_run0_eq : (box27773_11_gram55_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_11_gram56_run0 := by decide +kernel

theorem box27773_11_gram56_run : box27773_11_gram55_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_11_gram56_run0 :=
  box27773_11_gram56_run0_eq

def box27773_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram56_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
def box27773_11_gram56_left : Option (Grid 12) := box27773_11_gram56_leftRows.map Grid.ofRows
theorem box27773_11_gram56_left_eq : splitChild? row27773Orientation.signs box27773_11_gram56_run0 0 0 1 2 (57732647687771) false = box27773_11_gram56_left := by decide +kernel

def box27773_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram56_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
def box27773_11_gram56_right : Option (Grid 12) := box27773_11_gram56_rightRows.map Grid.ofRows
theorem box27773_11_gram56_right_eq : splitChild? row27773Orientation.signs box27773_11_gram56_run0 0 0 1 2 (57732647687771) true = box27773_11_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
