module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21980_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21980_12_start : Option (Grid 12) := box21980_12_startRows.map Grid.ofRows
theorem box21980_12_start_eq : (some (angleStart row21980Pattern row21980Cuts (209329421742506, 209698857649439))) = box21980_12_start := by decide +kernel

def box21980_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_start.bind (run row21980Orientation.signs 3 0x618521856581))).map Grid.toRows)
def box21980_12_gram0_run0 : Option (Grid 12) := box21980_12_gram0_run0Rows.map Grid.ofRows
theorem box21980_12_gram0_run0_eq : (box21980_12_start.bind (run row21980Orientation.signs 3 0x618521856581)) = box21980_12_gram0_run0 := by decide +kernel

theorem box21980_12_gram0_run : box21980_12_start.bind (run row21980Orientation.signs 3 0x618521856581) = box21980_12_gram0_run0 :=
  box21980_12_gram0_run0_eq

def box21980_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram0_run0 0 0 1 6 (-94151377261441) false).map Grid.toRows)
def box21980_12_gram0_left : Option (Grid 12) := box21980_12_gram0_leftRows.map Grid.ofRows
theorem box21980_12_gram0_left_eq : splitChild? row21980Orientation.signs box21980_12_gram0_run0 0 0 1 6 (-94151377261441) false = box21980_12_gram0_left := by decide +kernel

def box21980_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram0_run0 0 0 1 6 (-94151377261441) true).map Grid.toRows)
def box21980_12_gram0_right : Option (Grid 12) := box21980_12_gram0_rightRows.map Grid.ofRows
theorem box21980_12_gram0_right_eq : splitChild? row21980Orientation.signs box21980_12_gram0_run0 0 0 1 6 (-94151377261441) true = box21980_12_gram0_right := by decide +kernel

def box21980_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram0_left.bind (run row21980Orientation.signs 3 0x213032102130))).map Grid.toRows)
def box21980_12_gram1_run0 : Option (Grid 12) := box21980_12_gram1_run0Rows.map Grid.ofRows
theorem box21980_12_gram1_run0_eq : (box21980_12_gram0_left.bind (run row21980Orientation.signs 3 0x213032102130)) = box21980_12_gram1_run0 := by decide +kernel

theorem box21980_12_gram1_run : box21980_12_gram0_left.bind (run row21980Orientation.signs 3 0x213032102130) = box21980_12_gram1_run0 :=
  box21980_12_gram1_run0_eq

def box21980_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram1_run0 0 0 1 2 (88202709894933) false).map Grid.toRows)
def box21980_12_gram1_left : Option (Grid 12) := box21980_12_gram1_leftRows.map Grid.ofRows
theorem box21980_12_gram1_left_eq : splitChild? row21980Orientation.signs box21980_12_gram1_run0 0 0 1 2 (88202709894933) false = box21980_12_gram1_left := by decide +kernel

def box21980_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram1_run0 0 0 1 2 (88202709894933) true).map Grid.toRows)
def box21980_12_gram1_right : Option (Grid 12) := box21980_12_gram1_rightRows.map Grid.ofRows
theorem box21980_12_gram1_right_eq : splitChild? row21980Orientation.signs box21980_12_gram1_run0 0 0 1 2 (88202709894933) true = box21980_12_gram1_right := by decide +kernel

def box21980_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram1_left.bind (run row21980Orientation.signs 17 0x32102153532150213210215332102153543153212153532143212153a14232515321))).map Grid.toRows)
def box21980_12_gram2_run0 : Option (Grid 12) := box21980_12_gram2_run0Rows.map Grid.ofRows
theorem box21980_12_gram2_run0_eq : (box21980_12_gram1_left.bind (run row21980Orientation.signs 17 0x32102153532150213210215332102153543153212153532143212153a14232515321)) = box21980_12_gram2_run0 := by decide +kernel

theorem box21980_12_gram2_run : box21980_12_gram1_left.bind (run row21980Orientation.signs 17 0x32102153532150213210215332102153543153212153532143212153a14232515321) = box21980_12_gram2_run0 :=
  box21980_12_gram2_run0_eq

def box21980_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram2_run0 0 0 1 6 (-126288879915361) false).map Grid.toRows)
def box21980_12_gram2_left : Option (Grid 12) := box21980_12_gram2_leftRows.map Grid.ofRows
theorem box21980_12_gram2_left_eq : splitChild? row21980Orientation.signs box21980_12_gram2_run0 0 0 1 6 (-126288879915361) false = box21980_12_gram2_left := by decide +kernel

def box21980_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram2_run0 0 0 1 6 (-126288879915361) true).map Grid.toRows)
def box21980_12_gram2_right : Option (Grid 12) := box21980_12_gram2_rightRows.map Grid.ofRows
theorem box21980_12_gram2_right_eq : splitChild? row21980Orientation.signs box21980_12_gram2_run0 0 0 1 6 (-126288879915361) true = box21980_12_gram2_right := by decide +kernel

def box21980_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210))).map Grid.toRows)
def box21980_12_gram31_run0 : Option (Grid 12) := box21980_12_gram31_run0Rows.map Grid.ofRows
theorem box21980_12_gram31_run0_eq : (box21980_12_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210)) = box21980_12_gram31_run0 := by decide +kernel

theorem box21980_12_gram31_run : box21980_12_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210) = box21980_12_gram31_run0 :=
  box21980_12_gram31_run0_eq

def box21980_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram31_run0 0 0 1 6 (-121084049135060) false).map Grid.toRows)
def box21980_12_gram31_left : Option (Grid 12) := box21980_12_gram31_leftRows.map Grid.ofRows
theorem box21980_12_gram31_left_eq : splitChild? row21980Orientation.signs box21980_12_gram31_run0 0 0 1 6 (-121084049135060) false = box21980_12_gram31_left := by decide +kernel

def box21980_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram31_run0 0 0 1 6 (-121084049135060) true).map Grid.toRows)
def box21980_12_gram31_right : Option (Grid 12) := box21980_12_gram31_rightRows.map Grid.ofRows
theorem box21980_12_gram31_right_eq : splitChild? row21980Orientation.signs box21980_12_gram31_run0 0 0 1 6 (-121084049135060) true = box21980_12_gram31_right := by decide +kernel

theorem box21980_12_gram33_run : box21980_12_gram31_right.bind (run row21980Orientation.signs 0 0x0) = box21980_12_gram31_right :=
  run_from_zero row21980Orientation.signs 0 box21980_12_gram31_right

def box21980_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram31_right 0 0 1 6 (-107617713198251) false).map Grid.toRows)
def box21980_12_gram33_left : Option (Grid 12) := box21980_12_gram33_leftRows.map Grid.ofRows
theorem box21980_12_gram33_left_eq : splitChild? row21980Orientation.signs box21980_12_gram31_right 0 0 1 6 (-107617713198251) false = box21980_12_gram33_left := by decide +kernel

def box21980_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram31_right 0 0 1 6 (-107617713198251) true).map Grid.toRows)
def box21980_12_gram33_right : Option (Grid 12) := box21980_12_gram33_rightRows.map Grid.ofRows
theorem box21980_12_gram33_right_eq : splitChild? row21980Orientation.signs box21980_12_gram31_right 0 0 1 6 (-107617713198251) true = box21980_12_gram33_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
