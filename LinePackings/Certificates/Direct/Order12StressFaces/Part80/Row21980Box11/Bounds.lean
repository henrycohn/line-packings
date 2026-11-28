module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21980_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21980_11_start : Option (Grid 12) := box21980_11_startRows.map Grid.ofRows
theorem box21980_11_start_eq : (some (angleStart row21980Pattern row21980Cuts (208959985835573, 209329421742506))) = box21980_11_start := by decide +kernel

def box21980_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_start.bind (run row21980Orientation.signs 2 0x61856581))).map Grid.toRows)
def box21980_11_gram0_run0 : Option (Grid 12) := box21980_11_gram0_run0Rows.map Grid.ofRows
theorem box21980_11_gram0_run0_eq : (box21980_11_start.bind (run row21980Orientation.signs 2 0x61856581)) = box21980_11_gram0_run0 := by decide +kernel

theorem box21980_11_gram0_run : box21980_11_start.bind (run row21980Orientation.signs 2 0x61856581) = box21980_11_gram0_run0 :=
  box21980_11_gram0_run0_eq

def box21980_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram0_run0 0 0 1 6 (-94770000195330) false).map Grid.toRows)
def box21980_11_gram0_left : Option (Grid 12) := box21980_11_gram0_leftRows.map Grid.ofRows
theorem box21980_11_gram0_left_eq : splitChild? row21980Orientation.signs box21980_11_gram0_run0 0 0 1 6 (-94770000195330) false = box21980_11_gram0_left := by decide +kernel

def box21980_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram0_run0 0 0 1 6 (-94770000195330) true).map Grid.toRows)
def box21980_11_gram0_right : Option (Grid 12) := box21980_11_gram0_rightRows.map Grid.ofRows
theorem box21980_11_gram0_right_eq : splitChild? row21980Orientation.signs box21980_11_gram0_run0 0 0 1 6 (-94770000195330) true = box21980_11_gram0_right := by decide +kernel

def box21980_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram0_left.bind (run row21980Orientation.signs 1 0x2130))).map Grid.toRows)
def box21980_11_gram1_run0 : Option (Grid 12) := box21980_11_gram1_run0Rows.map Grid.ofRows
theorem box21980_11_gram1_run0_eq : (box21980_11_gram0_left.bind (run row21980Orientation.signs 1 0x2130)) = box21980_11_gram1_run0 := by decide +kernel

theorem box21980_11_gram1_run : box21980_11_gram0_left.bind (run row21980Orientation.signs 1 0x2130) = box21980_11_gram1_run0 :=
  box21980_11_gram1_run0_eq

def box21980_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram1_run0 0 0 1 2 (87413832816476) false).map Grid.toRows)
def box21980_11_gram1_left : Option (Grid 12) := box21980_11_gram1_leftRows.map Grid.ofRows
theorem box21980_11_gram1_left_eq : splitChild? row21980Orientation.signs box21980_11_gram1_run0 0 0 1 2 (87413832816476) false = box21980_11_gram1_left := by decide +kernel

def box21980_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram1_run0 0 0 1 2 (87413832816476) true).map Grid.toRows)
def box21980_11_gram1_right : Option (Grid 12) := box21980_11_gram1_rightRows.map Grid.ofRows
theorem box21980_11_gram1_right_eq : splitChild? row21980Orientation.signs box21980_11_gram1_run0 0 0 1 2 (87413832816476) true = box21980_11_gram1_right := by decide +kernel

def box21980_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram1_left.bind (run row21980Orientation.signs 15 0x5021321021537032543153213210215353212153532143212153a1423251))).map Grid.toRows)
def box21980_11_gram2_run0 : Option (Grid 12) := box21980_11_gram2_run0Rows.map Grid.ofRows
theorem box21980_11_gram2_run0_eq : (box21980_11_gram1_left.bind (run row21980Orientation.signs 15 0x5021321021537032543153213210215353212153532143212153a1423251)) = box21980_11_gram2_run0 := by decide +kernel

theorem box21980_11_gram2_run : box21980_11_gram1_left.bind (run row21980Orientation.signs 15 0x5021321021537032543153213210215353212153532143212153a1423251) = box21980_11_gram2_run0 :=
  box21980_11_gram2_run0_eq

def box21980_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram2_run0 0 0 1 6 (-127765819163640) false).map Grid.toRows)
def box21980_11_gram2_left : Option (Grid 12) := box21980_11_gram2_leftRows.map Grid.ofRows
theorem box21980_11_gram2_left_eq : splitChild? row21980Orientation.signs box21980_11_gram2_run0 0 0 1 6 (-127765819163640) false = box21980_11_gram2_left := by decide +kernel

def box21980_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram2_run0 0 0 1 6 (-127765819163640) true).map Grid.toRows)
def box21980_11_gram2_right : Option (Grid 12) := box21980_11_gram2_rightRows.map Grid.ofRows
theorem box21980_11_gram2_right_eq : splitChild? row21980Orientation.signs box21980_11_gram2_run0 0 0 1 6 (-127765819163640) true = box21980_11_gram2_right := by decide +kernel

theorem box21980_11_gram6_run : box21980_11_gram2_right.bind (run row21980Orientation.signs 0 0x0) = box21980_11_gram2_right :=
  run_from_zero row21980Orientation.signs 0 box21980_11_gram2_right

def box21980_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram2_right 0 0 1 6 (-111267909679485) false).map Grid.toRows)
def box21980_11_gram6_left : Option (Grid 12) := box21980_11_gram6_leftRows.map Grid.ofRows
theorem box21980_11_gram6_left_eq : splitChild? row21980Orientation.signs box21980_11_gram2_right 0 0 1 6 (-111267909679485) false = box21980_11_gram6_left := by decide +kernel

def box21980_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram2_right 0 0 1 6 (-111267909679485) true).map Grid.toRows)
def box21980_11_gram6_right : Option (Grid 12) := box21980_11_gram6_rightRows.map Grid.ofRows
theorem box21980_11_gram6_right_eq : splitChild? row21980Orientation.signs box21980_11_gram2_right 0 0 1 6 (-111267909679485) true = box21980_11_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
