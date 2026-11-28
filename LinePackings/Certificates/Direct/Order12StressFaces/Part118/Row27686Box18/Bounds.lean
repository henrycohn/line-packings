module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_18_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (207112806300908, 207297524254374)))).map Grid.toRows)
def box27686_18_start : Option (Grid 12) := box27686_18_startRows.map Grid.ofRows
theorem box27686_18_start_eq : (some (angleStart row27686Pattern row27686Cuts (207112806300908, 207297524254374))) = box27686_18_start := by decide +kernel

def box27686_18_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_18_gram0_run0 : Option (Grid 12) := box27686_18_gram0_run0Rows.map Grid.ofRows
theorem box27686_18_gram0_run0_eq : (box27686_18_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_18_gram0_run0 := by decide +kernel

theorem box27686_18_gram0_run : box27686_18_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_18_gram0_run0 :=
  box27686_18_gram0_run0_eq

def box27686_18_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_run0 0 0 3 7 (16755786033501) false).map Grid.toRows)
def box27686_18_gram0_left : Option (Grid 12) := box27686_18_gram0_leftRows.map Grid.ofRows
theorem box27686_18_gram0_left_eq : splitChild? row27686Orientation.signs box27686_18_gram0_run0 0 0 3 7 (16755786033501) false = box27686_18_gram0_left := by decide +kernel

def box27686_18_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_run0 0 0 3 7 (16755786033501) true).map Grid.toRows)
def box27686_18_gram0_right : Option (Grid 12) := box27686_18_gram0_rightRows.map Grid.ofRows
theorem box27686_18_gram0_right_eq : splitChild? row27686Orientation.signs box27686_18_gram0_run0 0 0 3 7 (16755786033501) true = box27686_18_gram0_right := by decide +kernel

theorem box27686_18_gram1_run : box27686_18_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram0_left

def box27686_18_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_left 0 0 3 7 (-78515083076935) false).map Grid.toRows)
def box27686_18_gram1_left : Option (Grid 12) := box27686_18_gram1_leftRows.map Grid.ofRows
theorem box27686_18_gram1_left_eq : splitChild? row27686Orientation.signs box27686_18_gram0_left 0 0 3 7 (-78515083076935) false = box27686_18_gram1_left := by decide +kernel

def box27686_18_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_left 0 0 3 7 (-78515083076935) true).map Grid.toRows)
def box27686_18_gram1_right : Option (Grid 12) := box27686_18_gram1_rightRows.map Grid.ofRows
theorem box27686_18_gram1_right_eq : splitChild? row27686Orientation.signs box27686_18_gram0_left 0 0 3 7 (-78515083076935) true = box27686_18_gram1_right := by decide +kernel

theorem box27686_18_gram23_run : box27686_18_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1_right

def box27686_18_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1_right 0 0 1 7 (-115307465558144) false).map Grid.toRows)
def box27686_18_gram23_left : Option (Grid 12) := box27686_18_gram23_leftRows.map Grid.ofRows
theorem box27686_18_gram23_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1_right 0 0 1 7 (-115307465558144) false = box27686_18_gram23_left := by decide +kernel

def box27686_18_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1_right 0 0 1 7 (-115307465558144) true).map Grid.toRows)
def box27686_18_gram23_right : Option (Grid 12) := box27686_18_gram23_rightRows.map Grid.ofRows
theorem box27686_18_gram23_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1_right 0 0 1 7 (-115307465558144) true = box27686_18_gram23_right := by decide +kernel

def box27686_18_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram23_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_18_gram24_run0 : Option (Grid 12) := box27686_18_gram24_run0Rows.map Grid.ofRows
theorem box27686_18_gram24_run0_eq : (box27686_18_gram23_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_18_gram24_run0 := by decide +kernel

theorem box27686_18_gram24_run : box27686_18_gram23_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_18_gram24_run0 :=
  box27686_18_gram24_run0_eq

def box27686_18_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_run0 0 0 1 10 (115307465558144) false).map Grid.toRows)
def box27686_18_gram24_left : Option (Grid 12) := box27686_18_gram24_leftRows.map Grid.ofRows
theorem box27686_18_gram24_left_eq : splitChild? row27686Orientation.signs box27686_18_gram24_run0 0 0 1 10 (115307465558144) false = box27686_18_gram24_left := by decide +kernel

def box27686_18_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_run0 0 0 1 10 (115307465558144) true).map Grid.toRows)
def box27686_18_gram24_right : Option (Grid 12) := box27686_18_gram24_rightRows.map Grid.ofRows
theorem box27686_18_gram24_right_eq : splitChild? row27686Orientation.signs box27686_18_gram24_run0 0 0 1 10 (115307465558144) true = box27686_18_gram24_right := by decide +kernel

theorem box27686_18_gram102_run : box27686_18_gram24_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram24_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram24_right

def box27686_18_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_right 0 0 3 7 (-30879648521717) false).map Grid.toRows)
def box27686_18_gram102_left : Option (Grid 12) := box27686_18_gram102_leftRows.map Grid.ofRows
theorem box27686_18_gram102_left_eq : splitChild? row27686Orientation.signs box27686_18_gram24_right 0 0 3 7 (-30879648521717) false = box27686_18_gram102_left := by decide +kernel

def box27686_18_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_right 0 0 3 7 (-30879648521717) true).map Grid.toRows)
def box27686_18_gram102_right : Option (Grid 12) := box27686_18_gram102_rightRows.map Grid.ofRows
theorem box27686_18_gram102_right_eq : splitChild? row27686Orientation.signs box27686_18_gram24_right 0 0 3 7 (-30879648521717) true = box27686_18_gram102_right := by decide +kernel

theorem box27686_18_gram132_run : box27686_18_gram102_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram102_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram102_right

def box27686_18_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram102_right 0 0 1 7 (-161302494906259) false).map Grid.toRows)
def box27686_18_gram132_left : Option (Grid 12) := box27686_18_gram132_leftRows.map Grid.ofRows
theorem box27686_18_gram132_left_eq : splitChild? row27686Orientation.signs box27686_18_gram102_right 0 0 1 7 (-161302494906259) false = box27686_18_gram132_left := by decide +kernel

def box27686_18_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram102_right 0 0 1 7 (-161302494906259) true).map Grid.toRows)
def box27686_18_gram132_right : Option (Grid 12) := box27686_18_gram132_rightRows.map Grid.ofRows
theorem box27686_18_gram132_right_eq : splitChild? row27686Orientation.signs box27686_18_gram102_right 0 0 1 7 (-161302494906259) true = box27686_18_gram132_right := by decide +kernel

theorem box27686_18_gram142_run : box27686_18_gram132_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram132_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram132_right

def box27686_18_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram132_right 0 0 1 10 (161302494906259) false).map Grid.toRows)
def box27686_18_gram142_left : Option (Grid 12) := box27686_18_gram142_leftRows.map Grid.ofRows
theorem box27686_18_gram142_left_eq : splitChild? row27686Orientation.signs box27686_18_gram132_right 0 0 1 10 (161302494906259) false = box27686_18_gram142_left := by decide +kernel

def box27686_18_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram132_right 0 0 1 10 (161302494906259) true).map Grid.toRows)
def box27686_18_gram142_right : Option (Grid 12) := box27686_18_gram142_rightRows.map Grid.ofRows
theorem box27686_18_gram142_right_eq : splitChild? row27686Orientation.signs box27686_18_gram132_right 0 0 1 10 (161302494906259) true = box27686_18_gram142_right := by decide +kernel

def box27686_18_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram142_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_18_gram143_run0 : Option (Grid 12) := box27686_18_gram143_run0Rows.map Grid.ofRows
theorem box27686_18_gram143_run0_eq : (box27686_18_gram142_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_18_gram143_run0 := by decide +kernel

theorem box27686_18_gram143_run : box27686_18_gram142_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_18_gram143_run0 :=
  box27686_18_gram143_run0_eq

def box27686_18_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram143_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
def box27686_18_gram143_left : Option (Grid 12) := box27686_18_gram143_leftRows.map Grid.ofRows
theorem box27686_18_gram143_left_eq : splitChild? row27686Orientation.signs box27686_18_gram143_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram143_left := by decide +kernel

def box27686_18_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram143_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
def box27686_18_gram143_right : Option (Grid 12) := box27686_18_gram143_rightRows.map Grid.ofRows
theorem box27686_18_gram143_right_eq : splitChild? row27686Orientation.signs box27686_18_gram143_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram143_right := by decide +kernel

theorem box27686_18_gram235_run : box27686_18_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram23_right

def box27686_18_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram23_right 0 0 1 10 (115307465558144) false).map Grid.toRows)
def box27686_18_gram235_left : Option (Grid 12) := box27686_18_gram235_leftRows.map Grid.ofRows
theorem box27686_18_gram235_left_eq : splitChild? row27686Orientation.signs box27686_18_gram23_right 0 0 1 10 (115307465558144) false = box27686_18_gram235_left := by decide +kernel

def box27686_18_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram23_right 0 0 1 10 (115307465558144) true).map Grid.toRows)
def box27686_18_gram235_right : Option (Grid 12) := box27686_18_gram235_rightRows.map Grid.ofRows
theorem box27686_18_gram235_right_eq : splitChild? row27686Orientation.signs box27686_18_gram23_right 0 0 1 10 (115307465558144) true = box27686_18_gram235_right := by decide +kernel

theorem box27686_18_gram236_run : box27686_18_gram235_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram235_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram235_left

def box27686_18_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram235_left 0 0 3 7 (-30879648521717) false).map Grid.toRows)
def box27686_18_gram236_left : Option (Grid 12) := box27686_18_gram236_leftRows.map Grid.ofRows
theorem box27686_18_gram236_left_eq : splitChild? row27686Orientation.signs box27686_18_gram235_left 0 0 3 7 (-30879648521717) false = box27686_18_gram236_left := by decide +kernel

def box27686_18_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram235_left 0 0 3 7 (-30879648521717) true).map Grid.toRows)
def box27686_18_gram236_right : Option (Grid 12) := box27686_18_gram236_rightRows.map Grid.ofRows
theorem box27686_18_gram236_right_eq : splitChild? row27686Orientation.signs box27686_18_gram235_left 0 0 3 7 (-30879648521717) true = box27686_18_gram236_right := by decide +kernel

def box27686_18_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram236_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_18_gram258_run0 : Option (Grid 12) := box27686_18_gram258_run0Rows.map Grid.ofRows
theorem box27686_18_gram258_run0_eq : (box27686_18_gram236_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_18_gram258_run0 := by decide +kernel

theorem box27686_18_gram258_run : box27686_18_gram236_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_18_gram258_run0 :=
  box27686_18_gram258_run0_eq

def box27686_18_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram258_run0 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram258_left : Option (Grid 12) := box27686_18_gram258_leftRows.map Grid.ofRows
theorem box27686_18_gram258_left_eq : splitChild? row27686Orientation.signs box27686_18_gram258_run0 0 0 1 7 (-69312436210029) false = box27686_18_gram258_left := by decide +kernel

def box27686_18_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram258_run0 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram258_right : Option (Grid 12) := box27686_18_gram258_rightRows.map Grid.ofRows
theorem box27686_18_gram258_right_eq : splitChild? row27686Orientation.signs box27686_18_gram258_run0 0 0 1 7 (-69312436210029) true = box27686_18_gram258_right := by decide +kernel

theorem box27686_18_gram259_run : box27686_18_gram258_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram258_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram258_left

def box27686_18_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram258_left 0 0 1 10 (69312436210029) false).map Grid.toRows)
def box27686_18_gram259_left : Option (Grid 12) := box27686_18_gram259_leftRows.map Grid.ofRows
theorem box27686_18_gram259_left_eq : splitChild? row27686Orientation.signs box27686_18_gram258_left 0 0 1 10 (69312436210029) false = box27686_18_gram259_left := by decide +kernel

def box27686_18_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram258_left 0 0 1 10 (69312436210029) true).map Grid.toRows)
def box27686_18_gram259_right : Option (Grid 12) := box27686_18_gram259_rightRows.map Grid.ofRows
theorem box27686_18_gram259_right_eq : splitChild? row27686Orientation.signs box27686_18_gram258_left 0 0 1 10 (69312436210029) true = box27686_18_gram259_right := by decide +kernel

def box27686_18_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram258_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_18_gram306_run0 : Option (Grid 12) := box27686_18_gram306_run0Rows.map Grid.ofRows
theorem box27686_18_gram306_run0_eq : (box27686_18_gram258_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_18_gram306_run0 := by decide +kernel

theorem box27686_18_gram306_run : box27686_18_gram258_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_18_gram306_run0 :=
  box27686_18_gram306_run0_eq

def box27686_18_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram306_run0 0 0 1 10 (69312436210029) false).map Grid.toRows)
def box27686_18_gram306_left : Option (Grid 12) := box27686_18_gram306_leftRows.map Grid.ofRows
theorem box27686_18_gram306_left_eq : splitChild? row27686Orientation.signs box27686_18_gram306_run0 0 0 1 10 (69312436210029) false = box27686_18_gram306_left := by decide +kernel

def box27686_18_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram306_run0 0 0 1 10 (69312436210029) true).map Grid.toRows)
def box27686_18_gram306_right : Option (Grid 12) := box27686_18_gram306_rightRows.map Grid.ofRows
theorem box27686_18_gram306_right_eq : splitChild? row27686Orientation.signs box27686_18_gram306_run0 0 0 1 10 (69312436210029) true = box27686_18_gram306_right := by decide +kernel

def box27686_18_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram306_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173321021732130))).map Grid.toRows)
def box27686_18_gram316_run0 : Option (Grid 12) := box27686_18_gram316_run0Rows.map Grid.ofRows
theorem box27686_18_gram316_run0_eq : (box27686_18_gram306_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173321021732130)) = box27686_18_gram316_run0 := by decide +kernel

theorem box27686_18_gram316_run : box27686_18_gram306_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173321021732130) = box27686_18_gram316_run0 :=
  box27686_18_gram316_run0_eq

def box27686_18_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram316_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
def box27686_18_gram316_left : Option (Grid 12) := box27686_18_gram316_leftRows.map Grid.ofRows
theorem box27686_18_gram316_left_eq : splitChild? row27686Orientation.signs box27686_18_gram316_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram316_left := by decide +kernel

def box27686_18_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram316_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
def box27686_18_gram316_right : Option (Grid 12) := box27686_18_gram316_rightRows.map Grid.ofRows
theorem box27686_18_gram316_right_eq : splitChild? row27686Orientation.signs box27686_18_gram316_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram316_right := by decide +kernel

theorem box27686_18_gram333_run : box27686_18_gram235_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram235_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram235_right

def box27686_18_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram235_right 0 0 3 7 (-30879648521717) false).map Grid.toRows)
def box27686_18_gram333_left : Option (Grid 12) := box27686_18_gram333_leftRows.map Grid.ofRows
theorem box27686_18_gram333_left_eq : splitChild? row27686Orientation.signs box27686_18_gram235_right 0 0 3 7 (-30879648521717) false = box27686_18_gram333_left := by decide +kernel

def box27686_18_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram235_right 0 0 3 7 (-30879648521717) true).map Grid.toRows)
def box27686_18_gram333_right : Option (Grid 12) := box27686_18_gram333_rightRows.map Grid.ofRows
theorem box27686_18_gram333_right_eq : splitChild? row27686Orientation.signs box27686_18_gram235_right 0 0 3 7 (-30879648521717) true = box27686_18_gram333_right := by decide +kernel

def box27686_18_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram333_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_18_gram347_run0 : Option (Grid 12) := box27686_18_gram347_run0Rows.map Grid.ofRows
theorem box27686_18_gram347_run0_eq : (box27686_18_gram333_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_18_gram347_run0 := by decide +kernel

theorem box27686_18_gram347_run : box27686_18_gram333_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_18_gram347_run0 :=
  box27686_18_gram347_run0_eq

def box27686_18_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram347_run0 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram347_left : Option (Grid 12) := box27686_18_gram347_leftRows.map Grid.ofRows
theorem box27686_18_gram347_left_eq : splitChild? row27686Orientation.signs box27686_18_gram347_run0 0 0 1 7 (-69312436210029) false = box27686_18_gram347_left := by decide +kernel

def box27686_18_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram347_run0 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram347_right : Option (Grid 12) := box27686_18_gram347_rightRows.map Grid.ofRows
theorem box27686_18_gram347_right_eq : splitChild? row27686Orientation.signs box27686_18_gram347_run0 0 0 1 7 (-69312436210029) true = box27686_18_gram347_right := by decide +kernel

theorem box27686_18_gram348_run : box27686_18_gram347_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram347_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram347_left

def box27686_18_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram347_left 0 0 1 10 (161302494906259) false).map Grid.toRows)
def box27686_18_gram348_left : Option (Grid 12) := box27686_18_gram348_leftRows.map Grid.ofRows
theorem box27686_18_gram348_left_eq : splitChild? row27686Orientation.signs box27686_18_gram347_left 0 0 1 10 (161302494906259) false = box27686_18_gram348_left := by decide +kernel

def box27686_18_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram347_left 0 0 1 10 (161302494906259) true).map Grid.toRows)
def box27686_18_gram348_right : Option (Grid 12) := box27686_18_gram348_rightRows.map Grid.ofRows
theorem box27686_18_gram348_right_eq : splitChild? row27686Orientation.signs box27686_18_gram347_left 0 0 1 10 (161302494906259) true = box27686_18_gram348_right := by decide +kernel

def box27686_18_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram348_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_18_gram349_run0 : Option (Grid 12) := box27686_18_gram349_run0Rows.map Grid.ofRows
theorem box27686_18_gram349_run0_eq : (box27686_18_gram348_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_18_gram349_run0 := by decide +kernel

theorem box27686_18_gram349_run : box27686_18_gram348_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_18_gram349_run0 :=
  box27686_18_gram349_run0_eq

def box27686_18_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram349_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
def box27686_18_gram349_left : Option (Grid 12) := box27686_18_gram349_leftRows.map Grid.ofRows
theorem box27686_18_gram349_left_eq : splitChild? row27686Orientation.signs box27686_18_gram349_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram349_left := by decide +kernel

def box27686_18_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram349_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
def box27686_18_gram349_right : Option (Grid 12) := box27686_18_gram349_rightRows.map Grid.ofRows
theorem box27686_18_gram349_right_eq : splitChild? row27686Orientation.signs box27686_18_gram349_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram349_right := by decide +kernel

def box27686_18_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram349_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_18_gram350_run0 : Option (Grid 12) := box27686_18_gram350_run0Rows.map Grid.ofRows
theorem box27686_18_gram350_run0_eq : (box27686_18_gram349_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_18_gram350_run0 := by decide +kernel

theorem box27686_18_gram350_run : box27686_18_gram349_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_18_gram350_run0 :=
  box27686_18_gram350_run0_eq

def box27686_18_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram350_run0 0 0 1 7 (-92309950884087) false).map Grid.toRows)
def box27686_18_gram350_left : Option (Grid 12) := box27686_18_gram350_leftRows.map Grid.ofRows
theorem box27686_18_gram350_left_eq : splitChild? row27686Orientation.signs box27686_18_gram350_run0 0 0 1 7 (-92309950884087) false = box27686_18_gram350_left := by decide +kernel

def box27686_18_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram350_run0 0 0 1 7 (-92309950884087) true).map Grid.toRows)
def box27686_18_gram350_right : Option (Grid 12) := box27686_18_gram350_rightRows.map Grid.ofRows
theorem box27686_18_gram350_right_eq : splitChild? row27686Orientation.signs box27686_18_gram350_run0 0 0 1 7 (-92309950884087) true = box27686_18_gram350_right := by decide +kernel

def box27686_18_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram350_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371))).map Grid.toRows)
def box27686_18_gram351_run0 : Option (Grid 12) := box27686_18_gram351_run0Rows.map Grid.ofRows
theorem box27686_18_gram351_run0_eq : (box27686_18_gram350_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371)) = box27686_18_gram351_run0 := by decide +kernel

theorem box27686_18_gram351_run : box27686_18_gram350_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371) = box27686_18_gram351_run0 :=
  box27686_18_gram351_run0_eq

def box27686_18_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram351_left : Option (Grid 12) := box27686_18_gram351_leftRows.map Grid.ofRows
theorem box27686_18_gram351_left_eq : splitChild? row27686Orientation.signs box27686_18_gram351_run0 0 0 1 10 (138304980232201) false = box27686_18_gram351_left := by decide +kernel

def box27686_18_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram351_right : Option (Grid 12) := box27686_18_gram351_rightRows.map Grid.ofRows
theorem box27686_18_gram351_right_eq : splitChild? row27686Orientation.signs box27686_18_gram351_run0 0 0 1 10 (138304980232201) true = box27686_18_gram351_right := by decide +kernel

def box27686_18_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram350_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031))).map Grid.toRows)
def box27686_18_gram386_run0 : Option (Grid 12) := box27686_18_gram386_run0Rows.map Grid.ofRows
theorem box27686_18_gram386_run0_eq : (box27686_18_gram350_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031)) = box27686_18_gram386_run0 := by decide +kernel

theorem box27686_18_gram386_run : box27686_18_gram350_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031) = box27686_18_gram386_run0 :=
  box27686_18_gram386_run0_eq

def box27686_18_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram386_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram386_left : Option (Grid 12) := box27686_18_gram386_leftRows.map Grid.ofRows
theorem box27686_18_gram386_left_eq : splitChild? row27686Orientation.signs box27686_18_gram386_run0 0 0 1 10 (138304980232201) false = box27686_18_gram386_left := by decide +kernel

def box27686_18_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram386_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram386_right : Option (Grid 12) := box27686_18_gram386_rightRows.map Grid.ofRows
theorem box27686_18_gram386_right_eq : splitChild? row27686Orientation.signs box27686_18_gram386_run0 0 0 1 10 (138304980232201) true = box27686_18_gram386_right := by decide +kernel

theorem box27686_18_gram417_run : box27686_18_gram349_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram349_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram349_right

def box27686_18_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram349_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
def box27686_18_gram417_left : Option (Grid 12) := box27686_18_gram417_leftRows.map Grid.ofRows
theorem box27686_18_gram417_left_eq : splitChild? row27686Orientation.signs box27686_18_gram349_right 0 0 1 7 (-92309950884087) false = box27686_18_gram417_left := by decide +kernel

def box27686_18_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram349_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
def box27686_18_gram417_right : Option (Grid 12) := box27686_18_gram417_rightRows.map Grid.ofRows
theorem box27686_18_gram417_right_eq : splitChild? row27686Orientation.signs box27686_18_gram349_right 0 0 1 7 (-92309950884087) true = box27686_18_gram417_right := by decide +kernel

def box27686_18_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram417_left.bind (run row27686Orientation.signs 8 0x4031923091434371a9414375a4715471))).map Grid.toRows)
def box27686_18_gram418_run0 : Option (Grid 12) := box27686_18_gram418_run0Rows.map Grid.ofRows
theorem box27686_18_gram418_run0_eq : (box27686_18_gram417_left.bind (run row27686Orientation.signs 8 0x4031923091434371a9414375a4715471)) = box27686_18_gram418_run0 := by decide +kernel

theorem box27686_18_gram418_run : box27686_18_gram417_left.bind (run row27686Orientation.signs 8 0x4031923091434371a9414375a4715471) = box27686_18_gram418_run0 :=
  box27686_18_gram418_run0_eq

def box27686_18_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram418_left : Option (Grid 12) := box27686_18_gram418_leftRows.map Grid.ofRows
theorem box27686_18_gram418_left_eq : splitChild? row27686Orientation.signs box27686_18_gram418_run0 0 0 1 10 (138304980232201) false = box27686_18_gram418_left := by decide +kernel

def box27686_18_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram418_right : Option (Grid 12) := box27686_18_gram418_rightRows.map Grid.ofRows
theorem box27686_18_gram418_right_eq : splitChild? row27686Orientation.signs box27686_18_gram418_run0 0 0 1 10 (138304980232201) true = box27686_18_gram418_right := by decide +kernel

theorem box27686_18_gram432_run : box27686_18_gram418_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram418_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram418_right

def box27686_18_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_right 0 0 3 7 (4846927394696) false).map Grid.toRows)
def box27686_18_gram432_left : Option (Grid 12) := box27686_18_gram432_leftRows.map Grid.ofRows
theorem box27686_18_gram432_left_eq : splitChild? row27686Orientation.signs box27686_18_gram418_right 0 0 3 7 (4846927394696) false = box27686_18_gram432_left := by decide +kernel

def box27686_18_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram418_right 0 0 3 7 (4846927394696) true).map Grid.toRows)
def box27686_18_gram432_right : Option (Grid 12) := box27686_18_gram432_rightRows.map Grid.ofRows
theorem box27686_18_gram432_right_eq : splitChild? row27686Orientation.signs box27686_18_gram418_right 0 0 3 7 (4846927394696) true = box27686_18_gram432_right := by decide +kernel

def box27686_18_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram417_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371))).map Grid.toRows)
def box27686_18_gram461_run0 : Option (Grid 12) := box27686_18_gram461_run0Rows.map Grid.ofRows
theorem box27686_18_gram461_run0_eq : (box27686_18_gram417_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371)) = box27686_18_gram461_run0 := by decide +kernel

theorem box27686_18_gram461_run : box27686_18_gram417_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371) = box27686_18_gram461_run0 :=
  box27686_18_gram461_run0_eq

def box27686_18_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram461_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram461_left : Option (Grid 12) := box27686_18_gram461_leftRows.map Grid.ofRows
theorem box27686_18_gram461_left_eq : splitChild? row27686Orientation.signs box27686_18_gram461_run0 0 0 1 10 (138304980232201) false = box27686_18_gram461_left := by decide +kernel

def box27686_18_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram461_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram461_right : Option (Grid 12) := box27686_18_gram461_rightRows.map Grid.ofRows
theorem box27686_18_gram461_right_eq : splitChild? row27686Orientation.signs box27686_18_gram461_run0 0 0 1 10 (138304980232201) true = box27686_18_gram461_right := by decide +kernel

def box27686_18_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram461_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_18_gram462_run0 : Option (Grid 12) := box27686_18_gram462_run0Rows.map Grid.ofRows
theorem box27686_18_gram462_run0_eq : (box27686_18_gram461_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_18_gram462_run0 := by decide +kernel

theorem box27686_18_gram462_run : box27686_18_gram461_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_18_gram462_run0 :=
  box27686_18_gram462_run0_eq

def box27686_18_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram462_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
def box27686_18_gram462_left : Option (Grid 12) := box27686_18_gram462_leftRows.map Grid.ofRows
theorem box27686_18_gram462_left_eq : splitChild? row27686Orientation.signs box27686_18_gram462_run0 0 0 3 7 (4846927394696) false = box27686_18_gram462_left := by decide +kernel

def box27686_18_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram462_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
def box27686_18_gram462_right : Option (Grid 12) := box27686_18_gram462_rightRows.map Grid.ofRows
theorem box27686_18_gram462_right_eq : splitChild? row27686Orientation.signs box27686_18_gram462_run0 0 0 3 7 (4846927394696) true = box27686_18_gram462_right := by decide +kernel

def box27686_18_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a931))).map Grid.toRows)
def box27686_18_gram481_run0 : Option (Grid 12) := box27686_18_gram481_run0Rows.map Grid.ofRows
theorem box27686_18_gram481_run0_eq : (box27686_18_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a931)) = box27686_18_gram481_run0 := by decide +kernel

theorem box27686_18_gram481_run : box27686_18_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a931) = box27686_18_gram481_run0 :=
  box27686_18_gram481_run0_eq

def box27686_18_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram481_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
def box27686_18_gram481_left : Option (Grid 12) := box27686_18_gram481_leftRows.map Grid.ofRows
theorem box27686_18_gram481_left_eq : splitChild? row27686Orientation.signs box27686_18_gram481_run0 0 0 3 7 (4846927394696) false = box27686_18_gram481_left := by decide +kernel

def box27686_18_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram481_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
def box27686_18_gram481_right : Option (Grid 12) := box27686_18_gram481_rightRows.map Grid.ofRows
theorem box27686_18_gram481_right_eq : splitChild? row27686Orientation.signs box27686_18_gram481_run0 0 0 3 7 (4846927394696) true = box27686_18_gram481_right := by decide +kernel

def box27686_18_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram348_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_18_gram504_run0 : Option (Grid 12) := box27686_18_gram504_run0Rows.map Grid.ofRows
theorem box27686_18_gram504_run0_eq : (box27686_18_gram348_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_18_gram504_run0 := by decide +kernel

theorem box27686_18_gram504_run : box27686_18_gram348_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_18_gram504_run0 :=
  box27686_18_gram504_run0_eq

def box27686_18_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram504_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
def box27686_18_gram504_left : Option (Grid 12) := box27686_18_gram504_leftRows.map Grid.ofRows
theorem box27686_18_gram504_left_eq : splitChild? row27686Orientation.signs box27686_18_gram504_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram504_left := by decide +kernel

def box27686_18_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram504_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
def box27686_18_gram504_right : Option (Grid 12) := box27686_18_gram504_rightRows.map Grid.ofRows
theorem box27686_18_gram504_right_eq : splitChild? row27686Orientation.signs box27686_18_gram504_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram504_right := by decide +kernel

def box27686_18_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram347_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_18_gram527_run0 : Option (Grid 12) := box27686_18_gram527_run0Rows.map Grid.ofRows
theorem box27686_18_gram527_run0_eq : (box27686_18_gram347_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_18_gram527_run0 := by decide +kernel

theorem box27686_18_gram527_run : box27686_18_gram347_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_18_gram527_run0 :=
  box27686_18_gram527_run0_eq

def box27686_18_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram527_run0 0 0 1 10 (146244148549165) false).map Grid.toRows)
def box27686_18_gram527_left : Option (Grid 12) := box27686_18_gram527_leftRows.map Grid.ofRows
theorem box27686_18_gram527_left_eq : splitChild? row27686Orientation.signs box27686_18_gram527_run0 0 0 1 10 (146244148549165) false = box27686_18_gram527_left := by decide +kernel

def box27686_18_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram527_run0 0 0 1 10 (146244148549165) true).map Grid.toRows)
def box27686_18_gram527_right : Option (Grid 12) := box27686_18_gram527_rightRows.map Grid.ofRows
theorem box27686_18_gram527_right_eq : splitChild? row27686Orientation.signs box27686_18_gram527_run0 0 0 1 10 (146244148549165) true = box27686_18_gram527_right := by decide +kernel

def box27686_18_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram527_left.bind (run row27686Orientation.signs 3 0x2173a4712130))).map Grid.toRows)
def box27686_18_gram528_run0 : Option (Grid 12) := box27686_18_gram528_run0Rows.map Grid.ofRows
theorem box27686_18_gram528_run0_eq : (box27686_18_gram527_left.bind (run row27686Orientation.signs 3 0x2173a4712130)) = box27686_18_gram528_run0 := by decide +kernel

theorem box27686_18_gram528_run : box27686_18_gram527_left.bind (run row27686Orientation.signs 3 0x2173a4712130) = box27686_18_gram528_run0 :=
  box27686_18_gram528_run0_eq

def box27686_18_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram528_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
def box27686_18_gram528_left : Option (Grid 12) := box27686_18_gram528_leftRows.map Grid.ofRows
theorem box27686_18_gram528_left_eq : splitChild? row27686Orientation.signs box27686_18_gram528_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram528_left := by decide +kernel

def box27686_18_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram528_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
def box27686_18_gram528_right : Option (Grid 12) := box27686_18_gram528_rightRows.map Grid.ofRows
theorem box27686_18_gram528_right_eq : splitChild? row27686Orientation.signs box27686_18_gram528_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram528_right := by decide +kernel

theorem box27686_18_gram564_run : box27686_18_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram0_right

def box27686_18_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_right 0 0 3 7 (112026655143937) false).map Grid.toRows)
def box27686_18_gram564_left : Option (Grid 12) := box27686_18_gram564_leftRows.map Grid.ofRows
theorem box27686_18_gram564_left_eq : splitChild? row27686Orientation.signs box27686_18_gram0_right 0 0 3 7 (112026655143937) false = box27686_18_gram564_left := by decide +kernel

def box27686_18_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram0_right 0 0 3 7 (112026655143937) true).map Grid.toRows)
def box27686_18_gram564_right : Option (Grid 12) := box27686_18_gram564_rightRows.map Grid.ofRows
theorem box27686_18_gram564_right_eq : splitChild? row27686Orientation.signs box27686_18_gram0_right 0 0 3 7 (112026655143937) true = box27686_18_gram564_right := by decide +kernel

theorem box27686_18_gram565_run : box27686_18_gram564_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram564_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram564_left

def box27686_18_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram564_left 0 0 1 7 (-115307465558144) false).map Grid.toRows)
def box27686_18_gram565_left : Option (Grid 12) := box27686_18_gram565_leftRows.map Grid.ofRows
theorem box27686_18_gram565_left_eq : splitChild? row27686Orientation.signs box27686_18_gram564_left 0 0 1 7 (-115307465558144) false = box27686_18_gram565_left := by decide +kernel

def box27686_18_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram564_left 0 0 1 7 (-115307465558144) true).map Grid.toRows)
def box27686_18_gram565_right : Option (Grid 12) := box27686_18_gram565_rightRows.map Grid.ofRows
theorem box27686_18_gram565_right_eq : splitChild? row27686Orientation.signs box27686_18_gram564_left 0 0 1 7 (-115307465558144) true = box27686_18_gram565_right := by decide +kernel

def box27686_18_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram565_left.bind (run row27686Orientation.signs 5 0x32102130917432717531))).map Grid.toRows)
def box27686_18_gram566_run0 : Option (Grid 12) := box27686_18_gram566_run0Rows.map Grid.ofRows
theorem box27686_18_gram566_run0_eq : (box27686_18_gram565_left.bind (run row27686Orientation.signs 5 0x32102130917432717531)) = box27686_18_gram566_run0 := by decide +kernel

theorem box27686_18_gram566_run : box27686_18_gram565_left.bind (run row27686Orientation.signs 5 0x32102130917432717531) = box27686_18_gram566_run0 :=
  box27686_18_gram566_run0_eq

def box27686_18_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_run0 0 0 1 10 (115307465558144) false).map Grid.toRows)
def box27686_18_gram566_left : Option (Grid 12) := box27686_18_gram566_leftRows.map Grid.ofRows
theorem box27686_18_gram566_left_eq : splitChild? row27686Orientation.signs box27686_18_gram566_run0 0 0 1 10 (115307465558144) false = box27686_18_gram566_left := by decide +kernel

def box27686_18_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_run0 0 0 1 10 (115307465558144) true).map Grid.toRows)
def box27686_18_gram566_right : Option (Grid 12) := box27686_18_gram566_rightRows.map Grid.ofRows
theorem box27686_18_gram566_right_eq : splitChild? row27686Orientation.signs box27686_18_gram566_run0 0 0 1 10 (115307465558144) true = box27686_18_gram566_right := by decide +kernel

theorem box27686_18_gram635_run : box27686_18_gram565_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram565_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram565_right

def box27686_18_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram565_right 0 0 1 10 (115307465558144) false).map Grid.toRows)
def box27686_18_gram635_left : Option (Grid 12) := box27686_18_gram635_leftRows.map Grid.ofRows
theorem box27686_18_gram635_left_eq : splitChild? row27686Orientation.signs box27686_18_gram565_right 0 0 1 10 (115307465558144) false = box27686_18_gram635_left := by decide +kernel

def box27686_18_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram565_right 0 0 1 10 (115307465558144) true).map Grid.toRows)
def box27686_18_gram635_right : Option (Grid 12) := box27686_18_gram635_rightRows.map Grid.ofRows
theorem box27686_18_gram635_right_eq : splitChild? row27686Orientation.signs box27686_18_gram565_right 0 0 1 10 (115307465558144) true = box27686_18_gram635_right := by decide +kernel

theorem box27686_18_gram636_run : box27686_18_gram635_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram635_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram635_left

def box27686_18_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram635_left 0 0 3 7 (64391220588719) false).map Grid.toRows)
def box27686_18_gram636_left : Option (Grid 12) := box27686_18_gram636_leftRows.map Grid.ofRows
theorem box27686_18_gram636_left_eq : splitChild? row27686Orientation.signs box27686_18_gram635_left 0 0 3 7 (64391220588719) false = box27686_18_gram636_left := by decide +kernel

def box27686_18_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram635_left 0 0 3 7 (64391220588719) true).map Grid.toRows)
def box27686_18_gram636_right : Option (Grid 12) := box27686_18_gram636_rightRows.map Grid.ofRows
theorem box27686_18_gram636_right_eq : splitChild? row27686Orientation.signs box27686_18_gram635_left 0 0 3 7 (64391220588719) true = box27686_18_gram636_right := by decide +kernel

theorem box27686_18_gram637_run : box27686_18_gram636_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram636_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram636_left

def box27686_18_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram636_left 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram637_left : Option (Grid 12) := box27686_18_gram637_leftRows.map Grid.ofRows
theorem box27686_18_gram637_left_eq : splitChild? row27686Orientation.signs box27686_18_gram636_left 0 0 1 7 (-69312436210029) false = box27686_18_gram637_left := by decide +kernel

def box27686_18_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram636_left 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram637_right : Option (Grid 12) := box27686_18_gram637_rightRows.map Grid.ofRows
theorem box27686_18_gram637_right_eq : splitChild? row27686Orientation.signs box27686_18_gram636_left 0 0 1 7 (-69312436210029) true = box27686_18_gram637_right := by decide +kernel

theorem box27686_18_gram691_run : box27686_18_gram637_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram637_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram637_right

def box27686_18_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram637_right 0 0 1 10 (69312436210029) false).map Grid.toRows)
def box27686_18_gram691_left : Option (Grid 12) := box27686_18_gram691_leftRows.map Grid.ofRows
theorem box27686_18_gram691_left_eq : splitChild? row27686Orientation.signs box27686_18_gram637_right 0 0 1 10 (69312436210029) false = box27686_18_gram691_left := by decide +kernel

def box27686_18_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram637_right 0 0 1 10 (69312436210029) true).map Grid.toRows)
def box27686_18_gram691_right : Option (Grid 12) := box27686_18_gram691_rightRows.map Grid.ofRows
theorem box27686_18_gram691_right_eq : splitChild? row27686Orientation.signs box27686_18_gram637_right 0 0 1 10 (69312436210029) true = box27686_18_gram691_right := by decide +kernel

theorem box27686_18_gram692_run : box27686_18_gram691_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram691_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram691_left

def box27686_18_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram691_left 0 0 3 7 (40573503311110) false).map Grid.toRows)
def box27686_18_gram692_left : Option (Grid 12) := box27686_18_gram692_leftRows.map Grid.ofRows
theorem box27686_18_gram692_left_eq : splitChild? row27686Orientation.signs box27686_18_gram691_left 0 0 3 7 (40573503311110) false = box27686_18_gram692_left := by decide +kernel

def box27686_18_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram691_left 0 0 3 7 (40573503311110) true).map Grid.toRows)
def box27686_18_gram692_right : Option (Grid 12) := box27686_18_gram692_rightRows.map Grid.ofRows
theorem box27686_18_gram692_right_eq : splitChild? row27686Orientation.signs box27686_18_gram691_left 0 0 3 7 (40573503311110) true = box27686_18_gram692_right := by decide +kernel

theorem box27686_18_gram717_run : box27686_18_gram691_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram691_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram691_right

def box27686_18_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram691_right 0 0 3 7 (40573503311110) false).map Grid.toRows)
def box27686_18_gram717_left : Option (Grid 12) := box27686_18_gram717_leftRows.map Grid.ofRows
theorem box27686_18_gram717_left_eq : splitChild? row27686Orientation.signs box27686_18_gram691_right 0 0 3 7 (40573503311110) false = box27686_18_gram717_left := by decide +kernel

def box27686_18_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram691_right 0 0 3 7 (40573503311110) true).map Grid.toRows)
def box27686_18_gram717_right : Option (Grid 12) := box27686_18_gram717_rightRows.map Grid.ofRows
theorem box27686_18_gram717_right_eq : splitChild? row27686Orientation.signs box27686_18_gram691_right 0 0 3 7 (40573503311110) true = box27686_18_gram717_right := by decide +kernel

def box27686_18_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram717_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_18_gram718_run0 : Option (Grid 12) := box27686_18_gram718_run0Rows.map Grid.ofRows
theorem box27686_18_gram718_run0_eq : (box27686_18_gram717_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_18_gram718_run0 := by decide +kernel

theorem box27686_18_gram718_run : box27686_18_gram717_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_18_gram718_run0 :=
  box27686_18_gram718_run0_eq

def box27686_18_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram718_run0 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram718_left : Option (Grid 12) := box27686_18_gram718_leftRows.map Grid.ofRows
theorem box27686_18_gram718_left_eq : splitChild? row27686Orientation.signs box27686_18_gram718_run0 0 0 1 7 (-46314921535972) false = box27686_18_gram718_left := by decide +kernel

def box27686_18_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram718_run0 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram718_right : Option (Grid 12) := box27686_18_gram718_rightRows.map Grid.ofRows
theorem box27686_18_gram718_right_eq : splitChild? row27686Orientation.signs box27686_18_gram718_run0 0 0 1 7 (-46314921535972) true = box27686_18_gram718_right := by decide +kernel

theorem box27686_18_gram743_run : box27686_18_gram717_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram717_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram717_right

def box27686_18_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram717_right 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram743_left : Option (Grid 12) := box27686_18_gram743_leftRows.map Grid.ofRows
theorem box27686_18_gram743_left_eq : splitChild? row27686Orientation.signs box27686_18_gram717_right 0 0 1 7 (-46314921535972) false = box27686_18_gram743_left := by decide +kernel

def box27686_18_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram717_right 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram743_right : Option (Grid 12) := box27686_18_gram743_rightRows.map Grid.ofRows
theorem box27686_18_gram743_right_eq : splitChild? row27686Orientation.signs box27686_18_gram717_right 0 0 1 7 (-46314921535972) true = box27686_18_gram743_right := by decide +kernel

theorem box27686_18_gram778_run : box27686_18_gram636_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram636_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram636_right

def box27686_18_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram636_right 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram778_left : Option (Grid 12) := box27686_18_gram778_leftRows.map Grid.ofRows
theorem box27686_18_gram778_left_eq : splitChild? row27686Orientation.signs box27686_18_gram636_right 0 0 1 7 (-69312436210029) false = box27686_18_gram778_left := by decide +kernel

def box27686_18_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram636_right 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram778_right : Option (Grid 12) := box27686_18_gram778_rightRows.map Grid.ofRows
theorem box27686_18_gram778_right_eq : splitChild? row27686Orientation.signs box27686_18_gram636_right 0 0 1 7 (-69312436210029) true = box27686_18_gram778_right := by decide +kernel

def box27686_18_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram778_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_18_gram828_run0 : Option (Grid 12) := box27686_18_gram828_run0Rows.map Grid.ofRows
theorem box27686_18_gram828_run0_eq : (box27686_18_gram778_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_18_gram828_run0 := by decide +kernel

theorem box27686_18_gram828_run : box27686_18_gram778_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_18_gram828_run0 :=
  box27686_18_gram828_run0_eq

def box27686_18_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_run0 0 0 1 10 (69312436210029) false).map Grid.toRows)
def box27686_18_gram828_left : Option (Grid 12) := box27686_18_gram828_leftRows.map Grid.ofRows
theorem box27686_18_gram828_left_eq : splitChild? row27686Orientation.signs box27686_18_gram828_run0 0 0 1 10 (69312436210029) false = box27686_18_gram828_left := by decide +kernel

def box27686_18_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_run0 0 0 1 10 (69312436210029) true).map Grid.toRows)
def box27686_18_gram828_right : Option (Grid 12) := box27686_18_gram828_rightRows.map Grid.ofRows
theorem box27686_18_gram828_right_eq : splitChild? row27686Orientation.signs box27686_18_gram828_run0 0 0 1 10 (69312436210029) true = box27686_18_gram828_right := by decide +kernel

theorem box27686_18_gram829_run : box27686_18_gram828_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram828_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram828_left

def box27686_18_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_left 0 0 3 7 (88208937866328) false).map Grid.toRows)
def box27686_18_gram829_left : Option (Grid 12) := box27686_18_gram829_leftRows.map Grid.ofRows
theorem box27686_18_gram829_left_eq : splitChild? row27686Orientation.signs box27686_18_gram828_left 0 0 3 7 (88208937866328) false = box27686_18_gram829_left := by decide +kernel

def box27686_18_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_left 0 0 3 7 (88208937866328) true).map Grid.toRows)
def box27686_18_gram829_right : Option (Grid 12) := box27686_18_gram829_rightRows.map Grid.ofRows
theorem box27686_18_gram829_right_eq : splitChild? row27686Orientation.signs box27686_18_gram828_left 0 0 3 7 (88208937866328) true = box27686_18_gram829_right := by decide +kernel

theorem box27686_18_gram855_run : box27686_18_gram829_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram829_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram829_right

def box27686_18_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram829_right 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram855_left : Option (Grid 12) := box27686_18_gram855_leftRows.map Grid.ofRows
theorem box27686_18_gram855_left_eq : splitChild? row27686Orientation.signs box27686_18_gram829_right 0 0 1 7 (-46314921535972) false = box27686_18_gram855_left := by decide +kernel

def box27686_18_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram829_right 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram855_right : Option (Grid 12) := box27686_18_gram855_rightRows.map Grid.ofRows
theorem box27686_18_gram855_right_eq : splitChild? row27686Orientation.signs box27686_18_gram829_right 0 0 1 7 (-46314921535972) true = box27686_18_gram855_right := by decide +kernel

def box27686_18_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram855_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_18_gram857_run0 : Option (Grid 12) := box27686_18_gram857_run0Rows.map Grid.ofRows
theorem box27686_18_gram857_run0_eq : (box27686_18_gram855_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram857_run0 := by decide +kernel

theorem box27686_18_gram857_run : box27686_18_gram855_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram857_run0 :=
  box27686_18_gram857_run0_eq

def box27686_18_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram857_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
def box27686_18_gram857_left : Option (Grid 12) := box27686_18_gram857_leftRows.map Grid.ofRows
theorem box27686_18_gram857_left_eq : splitChild? row27686Orientation.signs box27686_18_gram857_run0 0 0 1 10 (46314921535971) false = box27686_18_gram857_left := by decide +kernel

def box27686_18_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram857_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
def box27686_18_gram857_right : Option (Grid 12) := box27686_18_gram857_rightRows.map Grid.ofRows
theorem box27686_18_gram857_right_eq : splitChild? row27686Orientation.signs box27686_18_gram857_run0 0 0 1 10 (46314921535971) true = box27686_18_gram857_right := by decide +kernel

def box27686_18_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram857_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
def box27686_18_gram865_run0 : Option (Grid 12) := box27686_18_gram865_run0Rows.map Grid.ofRows
theorem box27686_18_gram865_run0_eq : (box27686_18_gram857_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_18_gram865_run0 := by decide +kernel

theorem box27686_18_gram865_run : box27686_18_gram857_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_18_gram865_run0 :=
  box27686_18_gram865_run0_eq

def box27686_18_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram865_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
def box27686_18_gram865_left : Option (Grid 12) := box27686_18_gram865_leftRows.map Grid.ofRows
theorem box27686_18_gram865_left_eq : splitChild? row27686Orientation.signs box27686_18_gram865_run0 0 0 3 7 (100117796505132) false = box27686_18_gram865_left := by decide +kernel

def box27686_18_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram865_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
def box27686_18_gram865_right : Option (Grid 12) := box27686_18_gram865_rightRows.map Grid.ofRows
theorem box27686_18_gram865_right_eq : splitChild? row27686Orientation.signs box27686_18_gram865_run0 0 0 3 7 (100117796505132) true = box27686_18_gram865_right := by decide +kernel

theorem box27686_18_gram884_run : box27686_18_gram828_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram828_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram828_right

def box27686_18_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_right 0 0 3 7 (88208937866328) false).map Grid.toRows)
def box27686_18_gram884_left : Option (Grid 12) := box27686_18_gram884_leftRows.map Grid.ofRows
theorem box27686_18_gram884_left_eq : splitChild? row27686Orientation.signs box27686_18_gram828_right 0 0 3 7 (88208937866328) false = box27686_18_gram884_left := by decide +kernel

def box27686_18_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram828_right 0 0 3 7 (88208937866328) true).map Grid.toRows)
def box27686_18_gram884_right : Option (Grid 12) := box27686_18_gram884_rightRows.map Grid.ofRows
theorem box27686_18_gram884_right_eq : splitChild? row27686Orientation.signs box27686_18_gram828_right 0 0 3 7 (88208937866328) true = box27686_18_gram884_right := by decide +kernel

theorem box27686_18_gram885_run : box27686_18_gram884_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram884_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram884_left

def box27686_18_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram884_left 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram885_left : Option (Grid 12) := box27686_18_gram885_leftRows.map Grid.ofRows
theorem box27686_18_gram885_left_eq : splitChild? row27686Orientation.signs box27686_18_gram884_left 0 0 1 7 (-46314921535972) false = box27686_18_gram885_left := by decide +kernel

def box27686_18_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram884_left 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram885_right : Option (Grid 12) := box27686_18_gram885_rightRows.map Grid.ofRows
theorem box27686_18_gram885_right_eq : splitChild? row27686Orientation.signs box27686_18_gram884_left 0 0 1 7 (-46314921535972) true = box27686_18_gram885_right := by decide +kernel

theorem box27686_18_gram897_run : box27686_18_gram885_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram885_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram885_right

def box27686_18_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram885_right 0 0 1 10 (92309950884086) false).map Grid.toRows)
def box27686_18_gram897_left : Option (Grid 12) := box27686_18_gram897_leftRows.map Grid.ofRows
theorem box27686_18_gram897_left_eq : splitChild? row27686Orientation.signs box27686_18_gram885_right 0 0 1 10 (92309950884086) false = box27686_18_gram897_left := by decide +kernel

def box27686_18_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram885_right 0 0 1 10 (92309950884086) true).map Grid.toRows)
def box27686_18_gram897_right : Option (Grid 12) := box27686_18_gram897_rightRows.map Grid.ofRows
theorem box27686_18_gram897_right_eq : splitChild? row27686Orientation.signs box27686_18_gram885_right 0 0 1 10 (92309950884086) true = box27686_18_gram897_right := by decide +kernel

theorem box27686_18_gram913_run : box27686_18_gram897_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram897_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram897_right

def box27686_18_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram897_right 0 0 3 7 (76300079227523) false).map Grid.toRows)
def box27686_18_gram913_left : Option (Grid 12) := box27686_18_gram913_leftRows.map Grid.ofRows
theorem box27686_18_gram913_left_eq : splitChild? row27686Orientation.signs box27686_18_gram897_right 0 0 3 7 (76300079227523) false = box27686_18_gram913_left := by decide +kernel

def box27686_18_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram897_right 0 0 3 7 (76300079227523) true).map Grid.toRows)
def box27686_18_gram913_right : Option (Grid 12) := box27686_18_gram913_rightRows.map Grid.ofRows
theorem box27686_18_gram913_right_eq : splitChild? row27686Orientation.signs box27686_18_gram897_right 0 0 3 7 (76300079227523) true = box27686_18_gram913_right := by decide +kernel

theorem box27686_18_gram938_run : box27686_18_gram884_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram884_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram884_right

def box27686_18_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram884_right 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram938_left : Option (Grid 12) := box27686_18_gram938_leftRows.map Grid.ofRows
theorem box27686_18_gram938_left_eq : splitChild? row27686Orientation.signs box27686_18_gram884_right 0 0 1 7 (-46314921535972) false = box27686_18_gram938_left := by decide +kernel

def box27686_18_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram884_right 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram938_right : Option (Grid 12) := box27686_18_gram938_rightRows.map Grid.ofRows
theorem box27686_18_gram938_right_eq : splitChild? row27686Orientation.signs box27686_18_gram884_right 0 0 1 7 (-46314921535972) true = box27686_18_gram938_right := by decide +kernel

theorem box27686_18_gram952_run : box27686_18_gram938_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram938_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram938_right

def box27686_18_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram938_right 0 0 1 10 (92309950884086) false).map Grid.toRows)
def box27686_18_gram952_left : Option (Grid 12) := box27686_18_gram952_leftRows.map Grid.ofRows
theorem box27686_18_gram952_left_eq : splitChild? row27686Orientation.signs box27686_18_gram938_right 0 0 1 10 (92309950884086) false = box27686_18_gram952_left := by decide +kernel

def box27686_18_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram938_right 0 0 1 10 (92309950884086) true).map Grid.toRows)
def box27686_18_gram952_right : Option (Grid 12) := box27686_18_gram952_rightRows.map Grid.ofRows
theorem box27686_18_gram952_right_eq : splitChild? row27686Orientation.signs box27686_18_gram938_right 0 0 1 10 (92309950884086) true = box27686_18_gram952_right := by decide +kernel

theorem box27686_18_gram953_run : box27686_18_gram952_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram952_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram952_left

def box27686_18_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram952_left 0 0 3 7 (100117796505132) false).map Grid.toRows)
def box27686_18_gram953_left : Option (Grid 12) := box27686_18_gram953_leftRows.map Grid.ofRows
theorem box27686_18_gram953_left_eq : splitChild? row27686Orientation.signs box27686_18_gram952_left 0 0 3 7 (100117796505132) false = box27686_18_gram953_left := by decide +kernel

def box27686_18_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram952_left 0 0 3 7 (100117796505132) true).map Grid.toRows)
def box27686_18_gram953_right : Option (Grid 12) := box27686_18_gram953_rightRows.map Grid.ofRows
theorem box27686_18_gram953_right_eq : splitChild? row27686Orientation.signs box27686_18_gram952_left 0 0 3 7 (100117796505132) true = box27686_18_gram953_right := by decide +kernel

def box27686_18_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram953_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_18_gram967_run0 : Option (Grid 12) := box27686_18_gram967_run0Rows.map Grid.ofRows
theorem box27686_18_gram967_run0_eq : (box27686_18_gram953_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_18_gram967_run0 := by decide +kernel

theorem box27686_18_gram967_run : box27686_18_gram953_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_18_gram967_run0 :=
  box27686_18_gram967_run0_eq

def box27686_18_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram967_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
def box27686_18_gram967_left : Option (Grid 12) := box27686_18_gram967_leftRows.map Grid.ofRows
theorem box27686_18_gram967_left_eq : splitChild? row27686Orientation.signs box27686_18_gram967_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram967_left := by decide +kernel

def box27686_18_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram967_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
def box27686_18_gram967_right : Option (Grid 12) := box27686_18_gram967_rightRows.map Grid.ofRows
theorem box27686_18_gram967_right_eq : splitChild? row27686Orientation.signs box27686_18_gram967_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram967_right := by decide +kernel

theorem box27686_18_gram986_run : box27686_18_gram952_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram952_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram952_right

def box27686_18_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram952_right 0 0 3 7 (100117796505132) false).map Grid.toRows)
def box27686_18_gram986_left : Option (Grid 12) := box27686_18_gram986_leftRows.map Grid.ofRows
theorem box27686_18_gram986_left_eq : splitChild? row27686Orientation.signs box27686_18_gram952_right 0 0 3 7 (100117796505132) false = box27686_18_gram986_left := by decide +kernel

def box27686_18_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram952_right 0 0 3 7 (100117796505132) true).map Grid.toRows)
def box27686_18_gram986_right : Option (Grid 12) := box27686_18_gram986_rightRows.map Grid.ofRows
theorem box27686_18_gram986_right_eq : splitChild? row27686Orientation.signs box27686_18_gram952_right 0 0 3 7 (100117796505132) true = box27686_18_gram986_right := by decide +kernel

def box27686_18_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram986_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_18_gram1006_run0 : Option (Grid 12) := box27686_18_gram1006_run0Rows.map Grid.ofRows
theorem box27686_18_gram1006_run0_eq : (box27686_18_gram986_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_18_gram1006_run0 := by decide +kernel

theorem box27686_18_gram1006_run : box27686_18_gram986_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_18_gram1006_run0 :=
  box27686_18_gram1006_run0_eq

def box27686_18_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1006_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
def box27686_18_gram1006_left : Option (Grid 12) := box27686_18_gram1006_leftRows.map Grid.ofRows
theorem box27686_18_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1006_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1006_left := by decide +kernel

def box27686_18_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1006_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
def box27686_18_gram1006_right : Option (Grid 12) := box27686_18_gram1006_rightRows.map Grid.ofRows
theorem box27686_18_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1006_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1006_right := by decide +kernel

theorem box27686_18_gram1027_run : box27686_18_gram635_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram635_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram635_right

def box27686_18_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram635_right 0 0 3 7 (64391220588719) false).map Grid.toRows)
def box27686_18_gram1027_left : Option (Grid 12) := box27686_18_gram1027_leftRows.map Grid.ofRows
theorem box27686_18_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_18_gram635_right 0 0 3 7 (64391220588719) false = box27686_18_gram1027_left := by decide +kernel

def box27686_18_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram635_right 0 0 3 7 (64391220588719) true).map Grid.toRows)
def box27686_18_gram1027_right : Option (Grid 12) := box27686_18_gram1027_rightRows.map Grid.ofRows
theorem box27686_18_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_18_gram635_right 0 0 3 7 (64391220588719) true = box27686_18_gram1027_right := by decide +kernel

theorem box27686_18_gram1028_run : box27686_18_gram1027_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1027_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1027_left

def box27686_18_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1027_left 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram1028_left : Option (Grid 12) := box27686_18_gram1028_leftRows.map Grid.ofRows
theorem box27686_18_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1027_left 0 0 1 7 (-69312436210029) false = box27686_18_gram1028_left := by decide +kernel

def box27686_18_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1027_left 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram1028_right : Option (Grid 12) := box27686_18_gram1028_rightRows.map Grid.ofRows
theorem box27686_18_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1027_left 0 0 1 7 (-69312436210029) true = box27686_18_gram1028_right := by decide +kernel

theorem box27686_18_gram1029_run : box27686_18_gram1028_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1028_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1028_left

def box27686_18_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1028_left 0 0 1 10 (161302494906259) false).map Grid.toRows)
def box27686_18_gram1029_left : Option (Grid 12) := box27686_18_gram1029_leftRows.map Grid.ofRows
theorem box27686_18_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1028_left 0 0 1 10 (161302494906259) false = box27686_18_gram1029_left := by decide +kernel

def box27686_18_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1028_left 0 0 1 10 (161302494906259) true).map Grid.toRows)
def box27686_18_gram1029_right : Option (Grid 12) := box27686_18_gram1029_rightRows.map Grid.ofRows
theorem box27686_18_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1028_left 0 0 1 10 (161302494906259) true = box27686_18_gram1029_right := by decide +kernel

def box27686_18_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1029_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_18_gram1030_run0 : Option (Grid 12) := box27686_18_gram1030_run0Rows.map Grid.ofRows
theorem box27686_18_gram1030_run0_eq : (box27686_18_gram1029_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram1030_run0 := by decide +kernel

theorem box27686_18_gram1030_run : box27686_18_gram1029_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram1030_run0 :=
  box27686_18_gram1030_run0_eq

def box27686_18_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
def box27686_18_gram1030_left : Option (Grid 12) := box27686_18_gram1030_leftRows.map Grid.ofRows
theorem box27686_18_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_run0 0 0 3 7 (40573503311110) false = box27686_18_gram1030_left := by decide +kernel

def box27686_18_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
def box27686_18_gram1030_right : Option (Grid 12) := box27686_18_gram1030_rightRows.map Grid.ofRows
theorem box27686_18_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_run0 0 0 3 7 (40573503311110) true = box27686_18_gram1030_right := by decide +kernel

theorem box27686_18_gram1031_run : box27686_18_gram1030_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1030_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1030_left

def box27686_18_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
def box27686_18_gram1031_left : Option (Grid 12) := box27686_18_gram1031_leftRows.map Grid.ofRows
theorem box27686_18_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_left 0 0 1 7 (-92309950884087) false = box27686_18_gram1031_left := by decide +kernel

def box27686_18_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
def box27686_18_gram1031_right : Option (Grid 12) := box27686_18_gram1031_rightRows.map Grid.ofRows
theorem box27686_18_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_left 0 0 1 7 (-92309950884087) true = box27686_18_gram1031_right := by decide +kernel

def box27686_18_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1031_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371))).map Grid.toRows)
def box27686_18_gram1059_run0 : Option (Grid 12) := box27686_18_gram1059_run0Rows.map Grid.ofRows
theorem box27686_18_gram1059_run0_eq : (box27686_18_gram1031_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371)) = box27686_18_gram1059_run0 := by decide +kernel

theorem box27686_18_gram1059_run : box27686_18_gram1031_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371) = box27686_18_gram1059_run0 :=
  box27686_18_gram1059_run0_eq

def box27686_18_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1059_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1059_left : Option (Grid 12) := box27686_18_gram1059_leftRows.map Grid.ofRows
theorem box27686_18_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1059_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1059_left := by decide +kernel

def box27686_18_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1059_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1059_right : Option (Grid 12) := box27686_18_gram1059_rightRows.map Grid.ofRows
theorem box27686_18_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1059_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1059_right := by decide +kernel

def box27686_18_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1059_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
def box27686_18_gram1075_run0 : Option (Grid 12) := box27686_18_gram1075_run0Rows.map Grid.ofRows
theorem box27686_18_gram1075_run0_eq : (box27686_18_gram1059_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_18_gram1075_run0 := by decide +kernel

theorem box27686_18_gram1075_run : box27686_18_gram1059_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_18_gram1075_run0 :=
  box27686_18_gram1075_run0_eq

def box27686_18_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1075_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
def box27686_18_gram1075_left : Option (Grid 12) := box27686_18_gram1075_leftRows.map Grid.ofRows
theorem box27686_18_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1075_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1075_left := by decide +kernel

def box27686_18_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1075_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
def box27686_18_gram1075_right : Option (Grid 12) := box27686_18_gram1075_rightRows.map Grid.ofRows
theorem box27686_18_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1075_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1075_right := by decide +kernel

theorem box27686_18_gram1100_run : box27686_18_gram1030_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1030_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1030_right

def box27686_18_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
def box27686_18_gram1100_left : Option (Grid 12) := box27686_18_gram1100_leftRows.map Grid.ofRows
theorem box27686_18_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_right 0 0 1 7 (-92309950884087) false = box27686_18_gram1100_left := by decide +kernel

def box27686_18_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1030_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
def box27686_18_gram1100_right : Option (Grid 12) := box27686_18_gram1100_rightRows.map Grid.ofRows
theorem box27686_18_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1030_right 0 0 1 7 (-92309950884087) true = box27686_18_gram1100_right := by decide +kernel

def box27686_18_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1100_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_18_gram1118_run0 : Option (Grid 12) := box27686_18_gram1118_run0Rows.map Grid.ofRows
theorem box27686_18_gram1118_run0_eq : (box27686_18_gram1100_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_18_gram1118_run0 := by decide +kernel

theorem box27686_18_gram1118_run : box27686_18_gram1100_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_18_gram1118_run0 :=
  box27686_18_gram1118_run0_eq

def box27686_18_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1118_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1118_left : Option (Grid 12) := box27686_18_gram1118_leftRows.map Grid.ofRows
theorem box27686_18_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1118_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1118_left := by decide +kernel

def box27686_18_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1118_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1118_right : Option (Grid 12) := box27686_18_gram1118_rightRows.map Grid.ofRows
theorem box27686_18_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1118_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1118_right := by decide +kernel

def box27686_18_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1029_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_18_gram1151_run0 : Option (Grid 12) := box27686_18_gram1151_run0Rows.map Grid.ofRows
theorem box27686_18_gram1151_run0_eq : (box27686_18_gram1029_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram1151_run0 := by decide +kernel

theorem box27686_18_gram1151_run : box27686_18_gram1029_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram1151_run0 :=
  box27686_18_gram1151_run0_eq

def box27686_18_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1151_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
def box27686_18_gram1151_left : Option (Grid 12) := box27686_18_gram1151_leftRows.map Grid.ofRows
theorem box27686_18_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1151_run0 0 0 3 7 (40573503311110) false = box27686_18_gram1151_left := by decide +kernel

def box27686_18_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1151_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
def box27686_18_gram1151_right : Option (Grid 12) := box27686_18_gram1151_rightRows.map Grid.ofRows
theorem box27686_18_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1151_run0 0 0 3 7 (40573503311110) true = box27686_18_gram1151_right := by decide +kernel

theorem box27686_18_gram1190_run : box27686_18_gram1028_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1028_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1028_right

def box27686_18_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1028_right 0 0 1 10 (160791405572171) false).map Grid.toRows)
def box27686_18_gram1190_left : Option (Grid 12) := box27686_18_gram1190_leftRows.map Grid.ofRows
theorem box27686_18_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1028_right 0 0 1 10 (160791405572171) false = box27686_18_gram1190_left := by decide +kernel

def box27686_18_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1028_right 0 0 1 10 (160791405572171) true).map Grid.toRows)
def box27686_18_gram1190_right : Option (Grid 12) := box27686_18_gram1190_rightRows.map Grid.ofRows
theorem box27686_18_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1028_right 0 0 1 10 (160791405572171) true = box27686_18_gram1190_right := by decide +kernel

theorem box27686_18_gram1191_run : box27686_18_gram1190_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1190_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1190_left

def box27686_18_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1190_left 0 0 3 7 (40573503311110) false).map Grid.toRows)
def box27686_18_gram1191_left : Option (Grid 12) := box27686_18_gram1191_leftRows.map Grid.ofRows
theorem box27686_18_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1190_left 0 0 3 7 (40573503311110) false = box27686_18_gram1191_left := by decide +kernel

def box27686_18_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1190_left 0 0 3 7 (40573503311110) true).map Grid.toRows)
def box27686_18_gram1191_right : Option (Grid 12) := box27686_18_gram1191_rightRows.map Grid.ofRows
theorem box27686_18_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1190_left 0 0 3 7 (40573503311110) true = box27686_18_gram1191_right := by decide +kernel

def box27686_18_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1191_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_18_gram1192_run0 : Option (Grid 12) := box27686_18_gram1192_run0Rows.map Grid.ofRows
theorem box27686_18_gram1192_run0_eq : (box27686_18_gram1191_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_18_gram1192_run0 := by decide +kernel

theorem box27686_18_gram1192_run : box27686_18_gram1191_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_18_gram1192_run0 :=
  box27686_18_gram1192_run0_eq

def box27686_18_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1192_run0 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram1192_left : Option (Grid 12) := box27686_18_gram1192_leftRows.map Grid.ofRows
theorem box27686_18_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1192_run0 0 0 1 7 (-46314921535972) false = box27686_18_gram1192_left := by decide +kernel

def box27686_18_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1192_run0 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram1192_right : Option (Grid 12) := box27686_18_gram1192_rightRows.map Grid.ofRows
theorem box27686_18_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1192_run0 0 0 1 7 (-46314921535972) true = box27686_18_gram1192_right := by decide +kernel

def box27686_18_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1192_left.bind (run row27686Orientation.signs 13 0x9230213032102173213032102173213032102173321021732130))).map Grid.toRows)
def box27686_18_gram1193_run0 : Option (Grid 12) := box27686_18_gram1193_run0Rows.map Grid.ofRows
theorem box27686_18_gram1193_run0_eq : (box27686_18_gram1192_left.bind (run row27686Orientation.signs 13 0x9230213032102173213032102173213032102173321021732130)) = box27686_18_gram1193_run0 := by decide +kernel

theorem box27686_18_gram1193_run : box27686_18_gram1192_left.bind (run row27686Orientation.signs 13 0x9230213032102173213032102173213032102173321021732130) = box27686_18_gram1193_run0 :=
  box27686_18_gram1193_run0_eq

def box27686_18_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1193_run0 0 0 1 10 (138049435565157) false).map Grid.toRows)
def box27686_18_gram1193_left : Option (Grid 12) := box27686_18_gram1193_leftRows.map Grid.ofRows
theorem box27686_18_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1193_run0 0 0 1 10 (138049435565157) false = box27686_18_gram1193_left := by decide +kernel

def box27686_18_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1193_run0 0 0 1 10 (138049435565157) true).map Grid.toRows)
def box27686_18_gram1193_right : Option (Grid 12) := box27686_18_gram1193_rightRows.map Grid.ofRows
theorem box27686_18_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1193_run0 0 0 1 10 (138049435565157) true = box27686_18_gram1193_right := by decide +kernel

def box27686_18_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1193_right.bind (run row27686Orientation.signs 3 0x75a1a471a931))).map Grid.toRows)
def box27686_18_gram1211_run0 : Option (Grid 12) := box27686_18_gram1211_run0Rows.map Grid.ofRows
theorem box27686_18_gram1211_run0_eq : (box27686_18_gram1193_right.bind (run row27686Orientation.signs 3 0x75a1a471a931)) = box27686_18_gram1211_run0 := by decide +kernel

theorem box27686_18_gram1211_run : box27686_18_gram1193_right.bind (run row27686Orientation.signs 3 0x75a1a471a931) = box27686_18_gram1211_run0 :=
  box27686_18_gram1211_run0_eq

def box27686_18_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1211_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
def box27686_18_gram1211_left : Option (Grid 12) := box27686_18_gram1211_leftRows.map Grid.ofRows
theorem box27686_18_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1211_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1211_left := by decide +kernel

def box27686_18_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1211_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
def box27686_18_gram1211_right : Option (Grid 12) := box27686_18_gram1211_rightRows.map Grid.ofRows
theorem box27686_18_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1211_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1211_right := by decide +kernel

theorem box27686_18_gram1245_run : box27686_18_gram1191_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1191_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1191_right

def box27686_18_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1191_right 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram1245_left : Option (Grid 12) := box27686_18_gram1245_leftRows.map Grid.ofRows
theorem box27686_18_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1191_right 0 0 1 7 (-46314921535972) false = box27686_18_gram1245_left := by decide +kernel

def box27686_18_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1191_right 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram1245_right : Option (Grid 12) := box27686_18_gram1245_rightRows.map Grid.ofRows
theorem box27686_18_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1191_right 0 0 1 7 (-46314921535972) true = box27686_18_gram1245_right := by decide +kernel

def box27686_18_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1245_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_18_gram1246_run0 : Option (Grid 12) := box27686_18_gram1246_run0Rows.map Grid.ofRows
theorem box27686_18_gram1246_run0_eq : (box27686_18_gram1245_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram1246_run0 := by decide +kernel

theorem box27686_18_gram1246_run : box27686_18_gram1245_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram1246_run0 :=
  box27686_18_gram1246_run0_eq

def box27686_18_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1246_run0 0 0 1 10 (138049435565157) false).map Grid.toRows)
def box27686_18_gram1246_left : Option (Grid 12) := box27686_18_gram1246_leftRows.map Grid.ofRows
theorem box27686_18_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1246_run0 0 0 1 10 (138049435565157) false = box27686_18_gram1246_left := by decide +kernel

def box27686_18_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1246_run0 0 0 1 10 (138049435565157) true).map Grid.toRows)
def box27686_18_gram1246_right : Option (Grid 12) := box27686_18_gram1246_rightRows.map Grid.ofRows
theorem box27686_18_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1246_run0 0 0 1 10 (138049435565157) true = box27686_18_gram1246_right := by decide +kernel

def box27686_18_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1246_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_18_gram1264_run0 : Option (Grid 12) := box27686_18_gram1264_run0Rows.map Grid.ofRows
theorem box27686_18_gram1264_run0_eq : (box27686_18_gram1246_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram1264_run0 := by decide +kernel

theorem box27686_18_gram1264_run : box27686_18_gram1246_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram1264_run0 :=
  box27686_18_gram1264_run0_eq

def box27686_18_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1264_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
def box27686_18_gram1264_left : Option (Grid 12) := box27686_18_gram1264_leftRows.map Grid.ofRows
theorem box27686_18_gram1264_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1264_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1264_left := by decide +kernel

def box27686_18_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1264_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
def box27686_18_gram1264_right : Option (Grid 12) := box27686_18_gram1264_rightRows.map Grid.ofRows
theorem box27686_18_gram1264_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1264_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1264_right := by decide +kernel

def box27686_18_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1245_right.bind (run row27686Orientation.signs 9 0x217321303210217392303210217332102130))).map Grid.toRows)
def box27686_18_gram1287_run0 : Option (Grid 12) := box27686_18_gram1287_run0Rows.map Grid.ofRows
theorem box27686_18_gram1287_run0_eq : (box27686_18_gram1245_right.bind (run row27686Orientation.signs 9 0x217321303210217392303210217332102130)) = box27686_18_gram1287_run0 := by decide +kernel

theorem box27686_18_gram1287_run : box27686_18_gram1245_right.bind (run row27686Orientation.signs 9 0x217321303210217392303210217332102130) = box27686_18_gram1287_run0 :=
  box27686_18_gram1287_run0_eq

def box27686_18_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1287_run0 0 0 1 10 (138049435565157) false).map Grid.toRows)
def box27686_18_gram1287_left : Option (Grid 12) := box27686_18_gram1287_leftRows.map Grid.ofRows
theorem box27686_18_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1287_run0 0 0 1 10 (138049435565157) false = box27686_18_gram1287_left := by decide +kernel

def box27686_18_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1287_run0 0 0 1 10 (138049435565157) true).map Grid.toRows)
def box27686_18_gram1287_right : Option (Grid 12) := box27686_18_gram1287_rightRows.map Grid.ofRows
theorem box27686_18_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1287_run0 0 0 1 10 (138049435565157) true = box27686_18_gram1287_right := by decide +kernel

theorem box27686_18_gram1341_run : box27686_18_gram1027_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1027_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1027_right

def box27686_18_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1027_right 0 0 1 7 (-69312436210029) false).map Grid.toRows)
def box27686_18_gram1341_left : Option (Grid 12) := box27686_18_gram1341_leftRows.map Grid.ofRows
theorem box27686_18_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1027_right 0 0 1 7 (-69312436210029) false = box27686_18_gram1341_left := by decide +kernel

def box27686_18_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1027_right 0 0 1 7 (-69312436210029) true).map Grid.toRows)
def box27686_18_gram1341_right : Option (Grid 12) := box27686_18_gram1341_rightRows.map Grid.ofRows
theorem box27686_18_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1027_right 0 0 1 7 (-69312436210029) true = box27686_18_gram1341_right := by decide +kernel

theorem box27686_18_gram1342_run : box27686_18_gram1341_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1341_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1341_left

def box27686_18_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1341_left 0 0 1 10 (161302494906259) false).map Grid.toRows)
def box27686_18_gram1342_left : Option (Grid 12) := box27686_18_gram1342_leftRows.map Grid.ofRows
theorem box27686_18_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1341_left 0 0 1 10 (161302494906259) false = box27686_18_gram1342_left := by decide +kernel

def box27686_18_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1341_left 0 0 1 10 (161302494906259) true).map Grid.toRows)
def box27686_18_gram1342_right : Option (Grid 12) := box27686_18_gram1342_rightRows.map Grid.ofRows
theorem box27686_18_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1341_left 0 0 1 10 (161302494906259) true = box27686_18_gram1342_right := by decide +kernel

theorem box27686_18_gram1343_run : box27686_18_gram1342_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1342_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1342_left

def box27686_18_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1342_left 0 0 3 7 (88208937866328) false).map Grid.toRows)
def box27686_18_gram1343_left : Option (Grid 12) := box27686_18_gram1343_leftRows.map Grid.ofRows
theorem box27686_18_gram1343_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1342_left 0 0 3 7 (88208937866328) false = box27686_18_gram1343_left := by decide +kernel

def box27686_18_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1342_left 0 0 3 7 (88208937866328) true).map Grid.toRows)
def box27686_18_gram1343_right : Option (Grid 12) := box27686_18_gram1343_rightRows.map Grid.ofRows
theorem box27686_18_gram1343_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1342_left 0 0 3 7 (88208937866328) true = box27686_18_gram1343_right := by decide +kernel

theorem box27686_18_gram1344_run : box27686_18_gram1343_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1343_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1343_left

def box27686_18_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1343_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
def box27686_18_gram1344_left : Option (Grid 12) := box27686_18_gram1344_leftRows.map Grid.ofRows
theorem box27686_18_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1343_left 0 0 1 7 (-92309950884087) false = box27686_18_gram1344_left := by decide +kernel

def box27686_18_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1343_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
def box27686_18_gram1344_right : Option (Grid 12) := box27686_18_gram1344_rightRows.map Grid.ofRows
theorem box27686_18_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1343_left 0 0 1 7 (-92309950884087) true = box27686_18_gram1344_right := by decide +kernel

def box27686_18_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1344_right.bind (run row27686Orientation.signs 9 0x43515471a941954175a1a471547197317031))).map Grid.toRows)
def box27686_18_gram1350_run0 : Option (Grid 12) := box27686_18_gram1350_run0Rows.map Grid.ofRows
theorem box27686_18_gram1350_run0_eq : (box27686_18_gram1344_right.bind (run row27686Orientation.signs 9 0x43515471a941954175a1a471547197317031)) = box27686_18_gram1350_run0 := by decide +kernel

theorem box27686_18_gram1350_run : box27686_18_gram1344_right.bind (run row27686Orientation.signs 9 0x43515471a941954175a1a471547197317031) = box27686_18_gram1350_run0 :=
  box27686_18_gram1350_run0_eq

def box27686_18_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1350_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1350_left : Option (Grid 12) := box27686_18_gram1350_leftRows.map Grid.ofRows
theorem box27686_18_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1350_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1350_left := by decide +kernel

def box27686_18_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1350_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1350_right : Option (Grid 12) := box27686_18_gram1350_rightRows.map Grid.ofRows
theorem box27686_18_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1350_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1350_right := by decide +kernel

theorem box27686_18_gram1405_run : box27686_18_gram1341_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1341_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1341_right

def box27686_18_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1341_right 0 0 1 10 (161302494906259) false).map Grid.toRows)
def box27686_18_gram1405_left : Option (Grid 12) := box27686_18_gram1405_leftRows.map Grid.ofRows
theorem box27686_18_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1341_right 0 0 1 10 (161302494906259) false = box27686_18_gram1405_left := by decide +kernel

def box27686_18_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1341_right 0 0 1 10 (161302494906259) true).map Grid.toRows)
def box27686_18_gram1405_right : Option (Grid 12) := box27686_18_gram1405_rightRows.map Grid.ofRows
theorem box27686_18_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1341_right 0 0 1 10 (161302494906259) true = box27686_18_gram1405_right := by decide +kernel

theorem box27686_18_gram1406_run : box27686_18_gram1405_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1405_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1405_left

def box27686_18_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1405_left 0 0 3 7 (88208937866328) false).map Grid.toRows)
def box27686_18_gram1406_left : Option (Grid 12) := box27686_18_gram1406_leftRows.map Grid.ofRows
theorem box27686_18_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1405_left 0 0 3 7 (88208937866328) false = box27686_18_gram1406_left := by decide +kernel

def box27686_18_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1405_left 0 0 3 7 (88208937866328) true).map Grid.toRows)
def box27686_18_gram1406_right : Option (Grid 12) := box27686_18_gram1406_rightRows.map Grid.ofRows
theorem box27686_18_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1405_left 0 0 3 7 (88208937866328) true = box27686_18_gram1406_right := by decide +kernel

theorem box27686_18_gram1407_run : box27686_18_gram1406_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1406_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1406_left

def box27686_18_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1406_left 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram1407_left : Option (Grid 12) := box27686_18_gram1407_leftRows.map Grid.ofRows
theorem box27686_18_gram1407_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1406_left 0 0 1 7 (-46314921535972) false = box27686_18_gram1407_left := by decide +kernel

def box27686_18_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1406_left 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram1407_right : Option (Grid 12) := box27686_18_gram1407_rightRows.map Grid.ofRows
theorem box27686_18_gram1407_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1406_left 0 0 1 7 (-46314921535972) true = box27686_18_gram1407_right := by decide +kernel

def box27686_18_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1407_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_18_gram1408_run0 : Option (Grid 12) := box27686_18_gram1408_run0Rows.map Grid.ofRows
theorem box27686_18_gram1408_run0_eq : (box27686_18_gram1407_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_18_gram1408_run0 := by decide +kernel

theorem box27686_18_gram1408_run : box27686_18_gram1407_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_18_gram1408_run0 :=
  box27686_18_gram1408_run0_eq

def box27686_18_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1408_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1408_left : Option (Grid 12) := box27686_18_gram1408_leftRows.map Grid.ofRows
theorem box27686_18_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1408_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1408_left := by decide +kernel

def box27686_18_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1408_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1408_right : Option (Grid 12) := box27686_18_gram1408_rightRows.map Grid.ofRows
theorem box27686_18_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1408_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1408_right := by decide +kernel

def box27686_18_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1408_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_18_gram1409_run0 : Option (Grid 12) := box27686_18_gram1409_run0Rows.map Grid.ofRows
theorem box27686_18_gram1409_run0_eq : (box27686_18_gram1408_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_18_gram1409_run0 := by decide +kernel

theorem box27686_18_gram1409_run : box27686_18_gram1408_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_18_gram1409_run0 :=
  box27686_18_gram1409_run0_eq

def box27686_18_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1409_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
def box27686_18_gram1409_left : Option (Grid 12) := box27686_18_gram1409_leftRows.map Grid.ofRows
theorem box27686_18_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1409_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1409_left := by decide +kernel

def box27686_18_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1409_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
def box27686_18_gram1409_right : Option (Grid 12) := box27686_18_gram1409_rightRows.map Grid.ofRows
theorem box27686_18_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1409_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1409_right := by decide +kernel

def box27686_18_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1407_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
def box27686_18_gram1461_run0 : Option (Grid 12) := box27686_18_gram1461_run0Rows.map Grid.ofRows
theorem box27686_18_gram1461_run0_eq : (box27686_18_gram1407_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_18_gram1461_run0 := by decide +kernel

theorem box27686_18_gram1461_run : box27686_18_gram1407_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_18_gram1461_run0 :=
  box27686_18_gram1461_run0_eq

def box27686_18_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1461_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1461_left : Option (Grid 12) := box27686_18_gram1461_leftRows.map Grid.ofRows
theorem box27686_18_gram1461_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1461_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1461_left := by decide +kernel

def box27686_18_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1461_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1461_right : Option (Grid 12) := box27686_18_gram1461_rightRows.map Grid.ofRows
theorem box27686_18_gram1461_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1461_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1461_right := by decide +kernel

theorem box27686_18_gram1488_run : box27686_18_gram1406_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1406_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1406_right

def box27686_18_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1406_right 0 0 1 7 (-46314921535972) false).map Grid.toRows)
def box27686_18_gram1488_left : Option (Grid 12) := box27686_18_gram1488_leftRows.map Grid.ofRows
theorem box27686_18_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1406_right 0 0 1 7 (-46314921535972) false = box27686_18_gram1488_left := by decide +kernel

def box27686_18_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1406_right 0 0 1 7 (-46314921535972) true).map Grid.toRows)
def box27686_18_gram1488_right : Option (Grid 12) := box27686_18_gram1488_rightRows.map Grid.ofRows
theorem box27686_18_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1406_right 0 0 1 7 (-46314921535972) true = box27686_18_gram1488_right := by decide +kernel

def box27686_18_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1488_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_18_gram1489_run0 : Option (Grid 12) := box27686_18_gram1489_run0Rows.map Grid.ofRows
theorem box27686_18_gram1489_run0_eq : (box27686_18_gram1488_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram1489_run0 := by decide +kernel

theorem box27686_18_gram1489_run : box27686_18_gram1488_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram1489_run0 :=
  box27686_18_gram1489_run0_eq

def box27686_18_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1489_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
def box27686_18_gram1489_left : Option (Grid 12) := box27686_18_gram1489_leftRows.map Grid.ofRows
theorem box27686_18_gram1489_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1489_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1489_left := by decide +kernel

def box27686_18_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1489_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
def box27686_18_gram1489_right : Option (Grid 12) := box27686_18_gram1489_rightRows.map Grid.ofRows
theorem box27686_18_gram1489_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1489_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1489_right := by decide +kernel

theorem box27686_18_gram1552_run : box27686_18_gram564_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram564_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram564_right

def box27686_18_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram564_right 0 0 1 10 (115307465558144) false).map Grid.toRows)
def box27686_18_gram1552_left : Option (Grid 12) := box27686_18_gram1552_leftRows.map Grid.ofRows
theorem box27686_18_gram1552_left_eq : splitChild? row27686Orientation.signs box27686_18_gram564_right 0 0 1 10 (115307465558144) false = box27686_18_gram1552_left := by decide +kernel

def box27686_18_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram564_right 0 0 1 10 (115307465558144) true).map Grid.toRows)
def box27686_18_gram1552_right : Option (Grid 12) := box27686_18_gram1552_rightRows.map Grid.ofRows
theorem box27686_18_gram1552_right_eq : splitChild? row27686Orientation.signs box27686_18_gram564_right 0 0 1 10 (115307465558144) true = box27686_18_gram1552_right := by decide +kernel

theorem box27686_18_gram1553_run : box27686_18_gram1552_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1552_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1552_left

def box27686_18_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1552_left 0 0 1 7 (-84195947443695) false).map Grid.toRows)
def box27686_18_gram1553_left : Option (Grid 12) := box27686_18_gram1553_leftRows.map Grid.ofRows
theorem box27686_18_gram1553_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1552_left 0 0 1 7 (-84195947443695) false = box27686_18_gram1553_left := by decide +kernel

def box27686_18_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1552_left 0 0 1 7 (-84195947443695) true).map Grid.toRows)
def box27686_18_gram1553_right : Option (Grid 12) := box27686_18_gram1553_rightRows.map Grid.ofRows
theorem box27686_18_gram1553_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1552_left 0 0 1 7 (-84195947443695) true = box27686_18_gram1553_right := by decide +kernel

theorem box27686_18_gram1555_run : box27686_18_gram1553_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1553_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1553_right

def box27686_18_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1553_right 0 0 3 7 (159662089699155) false).map Grid.toRows)
def box27686_18_gram1555_left : Option (Grid 12) := box27686_18_gram1555_leftRows.map Grid.ofRows
theorem box27686_18_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1553_right 0 0 3 7 (159662089699155) false = box27686_18_gram1555_left := by decide +kernel

def box27686_18_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1553_right 0 0 3 7 (159662089699155) true).map Grid.toRows)
def box27686_18_gram1555_right : Option (Grid 12) := box27686_18_gram1555_rightRows.map Grid.ofRows
theorem box27686_18_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1553_right 0 0 3 7 (159662089699155) true = box27686_18_gram1555_right := by decide +kernel

theorem box27686_18_gram1556_run : box27686_18_gram1555_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1555_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1555_left

def box27686_18_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1555_left 0 0 1 10 (69312436210029) false).map Grid.toRows)
def box27686_18_gram1556_left : Option (Grid 12) := box27686_18_gram1556_leftRows.map Grid.ofRows
theorem box27686_18_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1555_left 0 0 1 10 (69312436210029) false = box27686_18_gram1556_left := by decide +kernel

def box27686_18_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1555_left 0 0 1 10 (69312436210029) true).map Grid.toRows)
def box27686_18_gram1556_right : Option (Grid 12) := box27686_18_gram1556_rightRows.map Grid.ofRows
theorem box27686_18_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1555_left 0 0 1 10 (69312436210029) true = box27686_18_gram1556_right := by decide +kernel

theorem box27686_18_gram1568_run : box27686_18_gram1556_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1556_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1556_right

def box27686_18_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1556_right 0 0 1 7 (-53756677152805) false).map Grid.toRows)
def box27686_18_gram1568_left : Option (Grid 12) := box27686_18_gram1568_leftRows.map Grid.ofRows
theorem box27686_18_gram1568_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1556_right 0 0 1 7 (-53756677152805) false = box27686_18_gram1568_left := by decide +kernel

def box27686_18_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1556_right 0 0 1 7 (-53756677152805) true).map Grid.toRows)
def box27686_18_gram1568_right : Option (Grid 12) := box27686_18_gram1568_rightRows.map Grid.ofRows
theorem box27686_18_gram1568_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1556_right 0 0 1 7 (-53756677152805) true = box27686_18_gram1568_right := by decide +kernel

theorem box27686_18_gram1576_run : box27686_18_gram1568_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1568_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1568_right

def box27686_18_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1568_right 0 0 3 7 (135844372421546) false).map Grid.toRows)
def box27686_18_gram1576_left : Option (Grid 12) := box27686_18_gram1576_leftRows.map Grid.ofRows
theorem box27686_18_gram1576_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1568_right 0 0 3 7 (135844372421546) false = box27686_18_gram1576_left := by decide +kernel

def box27686_18_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1568_right 0 0 3 7 (135844372421546) true).map Grid.toRows)
def box27686_18_gram1576_right : Option (Grid 12) := box27686_18_gram1576_rightRows.map Grid.ofRows
theorem box27686_18_gram1576_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1568_right 0 0 3 7 (135844372421546) true = box27686_18_gram1576_right := by decide +kernel

theorem box27686_18_gram1577_run : box27686_18_gram1576_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1576_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1576_left

def box27686_18_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1576_left 0 0 1 10 (92309950884086) false).map Grid.toRows)
def box27686_18_gram1577_left : Option (Grid 12) := box27686_18_gram1577_leftRows.map Grid.ofRows
theorem box27686_18_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1576_left 0 0 1 10 (92309950884086) false = box27686_18_gram1577_left := by decide +kernel

def box27686_18_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1576_left 0 0 1 10 (92309950884086) true).map Grid.toRows)
def box27686_18_gram1577_right : Option (Grid 12) := box27686_18_gram1577_rightRows.map Grid.ofRows
theorem box27686_18_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1576_left 0 0 1 10 (92309950884086) true = box27686_18_gram1577_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
