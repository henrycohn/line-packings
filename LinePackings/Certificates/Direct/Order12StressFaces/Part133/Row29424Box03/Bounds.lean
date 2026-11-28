module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box29424_3_start : Option (Grid 12) := box29424_3_startRows.map Grid.ofRows
theorem box29424_3_start_eq : (some (angleStart row29424Pattern row29424Cuts (204896190859312, 205265626766245))) = box29424_3_start := by decide +kernel

def box29424_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_start.bind (run row29424Orientation.signs 3 0x427071407130))).map Grid.toRows)
def box29424_3_gram0_run0 : Option (Grid 12) := box29424_3_gram0_run0Rows.map Grid.ofRows
theorem box29424_3_gram0_run0_eq : (box29424_3_start.bind (run row29424Orientation.signs 3 0x427071407130)) = box29424_3_gram0_run0 := by decide +kernel

theorem box29424_3_gram0_run : box29424_3_start.bind (run row29424Orientation.signs 3 0x427071407130) = box29424_3_gram0_run0 :=
  box29424_3_gram0_run0_eq

def box29424_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram0_run0 0 0 0 8 (114012403771147) false).map Grid.toRows)
def box29424_3_gram0_left : Option (Grid 12) := box29424_3_gram0_leftRows.map Grid.ofRows
theorem box29424_3_gram0_left_eq : splitChild? row29424Orientation.signs box29424_3_gram0_run0 0 0 0 8 (114012403771147) false = box29424_3_gram0_left := by decide +kernel

def box29424_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram0_run0 0 0 0 8 (114012403771147) true).map Grid.toRows)
def box29424_3_gram0_right : Option (Grid 12) := box29424_3_gram0_rightRows.map Grid.ofRows
theorem box29424_3_gram0_right_eq : splitChild? row29424Orientation.signs box29424_3_gram0_run0 0 0 0 8 (114012403771147) true = box29424_3_gram0_right := by decide +kernel

theorem box29424_3_gram6_run : box29424_3_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_3_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_3_gram0_right

def box29424_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram0_right 0 0 2 4 (-101662979667132) false).map Grid.toRows)
def box29424_3_gram6_left : Option (Grid 12) := box29424_3_gram6_leftRows.map Grid.ofRows
theorem box29424_3_gram6_left_eq : splitChild? row29424Orientation.signs box29424_3_gram0_right 0 0 2 4 (-101662979667132) false = box29424_3_gram6_left := by decide +kernel

def box29424_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram0_right 0 0 2 4 (-101662979667132) true).map Grid.toRows)
def box29424_3_gram6_right : Option (Grid 12) := box29424_3_gram6_rightRows.map Grid.ofRows
theorem box29424_3_gram6_right_eq : splitChild? row29424Orientation.signs box29424_3_gram0_right 0 0 2 4 (-101662979667132) true = box29424_3_gram6_right := by decide +kernel

def box29424_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240))).map Grid.toRows)
def box29424_3_gram7_run0 : Option (Grid 12) := box29424_3_gram7_run0Rows.map Grid.ofRows
theorem box29424_3_gram7_run0_eq : (box29424_3_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240)) = box29424_3_gram7_run0 := by decide +kernel

theorem box29424_3_gram7_run : box29424_3_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240) = box29424_3_gram7_run0 :=
  box29424_3_gram7_run0_eq

def box29424_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram7_run0 0 0 0 8 (159639015268696) false).map Grid.toRows)
def box29424_3_gram7_left : Option (Grid 12) := box29424_3_gram7_leftRows.map Grid.ofRows
theorem box29424_3_gram7_left_eq : splitChild? row29424Orientation.signs box29424_3_gram7_run0 0 0 0 8 (159639015268696) false = box29424_3_gram7_left := by decide +kernel

def box29424_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram7_run0 0 0 0 8 (159639015268696) true).map Grid.toRows)
def box29424_3_gram7_right : Option (Grid 12) := box29424_3_gram7_rightRows.map Grid.ofRows
theorem box29424_3_gram7_right_eq : splitChild? row29424Orientation.signs box29424_3_gram7_run0 0 0 0 8 (159639015268696) true = box29424_3_gram7_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
