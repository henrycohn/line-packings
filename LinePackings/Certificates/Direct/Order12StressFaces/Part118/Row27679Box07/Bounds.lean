module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27679_7_start : Option (Grid 12) := box27679_7_startRows.map Grid.ofRows
theorem box27679_7_start_eq : (some (angleStart row27679Pattern row27679Cuts (206373934487043, 206743370393976))) = box27679_7_start := by decide +kernel

def box27679_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_start.bind (run row27679Orientation.signs 10 0x32102130321021303210a8b4b184756371638531))).map Grid.toRows)
def box27679_7_gram0_run0 : Option (Grid 12) := box27679_7_gram0_run0Rows.map Grid.ofRows
theorem box27679_7_gram0_run0_eq : (box27679_7_start.bind (run row27679Orientation.signs 10 0x32102130321021303210a8b4b184756371638531)) = box27679_7_gram0_run0 := by decide +kernel

theorem box27679_7_gram0_run : box27679_7_start.bind (run row27679Orientation.signs 10 0x32102130321021303210a8b4b184756371638531) = box27679_7_gram0_run0 :=
  box27679_7_gram0_run0_eq

def box27679_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram0_run0 0 0 3 4 (126379104998198) false).map Grid.toRows)
def box27679_7_gram0_left : Option (Grid 12) := box27679_7_gram0_leftRows.map Grid.ofRows
theorem box27679_7_gram0_left_eq : splitChild? row27679Orientation.signs box27679_7_gram0_run0 0 0 3 4 (126379104998198) false = box27679_7_gram0_left := by decide +kernel

def box27679_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram0_run0 0 0 3 4 (126379104998198) true).map Grid.toRows)
def box27679_7_gram0_right : Option (Grid 12) := box27679_7_gram0_rightRows.map Grid.ofRows
theorem box27679_7_gram0_right_eq : splitChild? row27679Orientation.signs box27679_7_gram0_run0 0 0 3 4 (126379104998198) true = box27679_7_gram0_right := by decide +kernel

def box27679_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_7_gram32_run0 : Option (Grid 12) := box27679_7_gram32_run0Rows.map Grid.ofRows
theorem box27679_7_gram32_run0_eq : (box27679_7_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_7_gram32_run0 := by decide +kernel

theorem box27679_7_gram32_run : box27679_7_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_7_gram32_run0 :=
  box27679_7_gram32_run0_eq

def box27679_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram32_run0 0 0 1 7 (-99952769029780) false).map Grid.toRows)
def box27679_7_gram32_left : Option (Grid 12) := box27679_7_gram32_leftRows.map Grid.ofRows
theorem box27679_7_gram32_left_eq : splitChild? row27679Orientation.signs box27679_7_gram32_run0 0 0 1 7 (-99952769029780) false = box27679_7_gram32_left := by decide +kernel

def box27679_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram32_run0 0 0 1 7 (-99952769029780) true).map Grid.toRows)
def box27679_7_gram32_right : Option (Grid 12) := box27679_7_gram32_rightRows.map Grid.ofRows
theorem box27679_7_gram32_right_eq : splitChild? row27679Orientation.signs box27679_7_gram32_run0 0 0 1 7 (-99952769029780) true = box27679_7_gram32_right := by decide +kernel

def box27679_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram32_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_7_gram33_run0 : Option (Grid 12) := box27679_7_gram33_run0Rows.map Grid.ofRows
theorem box27679_7_gram33_run0_eq : (box27679_7_gram32_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_7_gram33_run0 := by decide +kernel

theorem box27679_7_gram33_run : box27679_7_gram32_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_7_gram33_run0 :=
  box27679_7_gram33_run0_eq

def box27679_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram33_run0 0 0 3 4 (166561237696087) false).map Grid.toRows)
def box27679_7_gram33_left : Option (Grid 12) := box27679_7_gram33_leftRows.map Grid.ofRows
theorem box27679_7_gram33_left_eq : splitChild? row27679Orientation.signs box27679_7_gram33_run0 0 0 3 4 (166561237696087) false = box27679_7_gram33_left := by decide +kernel

def box27679_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram33_run0 0 0 3 4 (166561237696087) true).map Grid.toRows)
def box27679_7_gram33_right : Option (Grid 12) := box27679_7_gram33_rightRows.map Grid.ofRows
theorem box27679_7_gram33_right_eq : splitChild? row27679Orientation.signs box27679_7_gram33_run0 0 0 3 4 (166561237696087) true = box27679_7_gram33_right := by decide +kernel

def box27679_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram33_left.bind (run row27679Orientation.signs 1 0x4031))).map Grid.toRows)
def box27679_7_gram34_run0 : Option (Grid 12) := box27679_7_gram34_run0Rows.map Grid.ofRows
theorem box27679_7_gram34_run0_eq : (box27679_7_gram33_left.bind (run row27679Orientation.signs 1 0x4031)) = box27679_7_gram34_run0 := by decide +kernel

theorem box27679_7_gram34_run : box27679_7_gram33_left.bind (run row27679Orientation.signs 1 0x4031) = box27679_7_gram34_run0 :=
  box27679_7_gram34_run0_eq

def box27679_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram34_run0 0 0 1 7 (-139355852808280) false).map Grid.toRows)
def box27679_7_gram34_left : Option (Grid 12) := box27679_7_gram34_leftRows.map Grid.ofRows
theorem box27679_7_gram34_left_eq : splitChild? row27679Orientation.signs box27679_7_gram34_run0 0 0 1 7 (-139355852808280) false = box27679_7_gram34_left := by decide +kernel

def box27679_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram34_run0 0 0 1 7 (-139355852808280) true).map Grid.toRows)
def box27679_7_gram34_right : Option (Grid 12) := box27679_7_gram34_rightRows.map Grid.ofRows
theorem box27679_7_gram34_right_eq : splitChild? row27679Orientation.signs box27679_7_gram34_run0 0 0 1 7 (-139355852808280) true = box27679_7_gram34_right := by decide +kernel

theorem box27679_7_gram36_run : box27679_7_gram34_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram34_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram34_right

def box27679_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram34_right 0 0 3 4 (146470171347142) false).map Grid.toRows)
def box27679_7_gram36_left : Option (Grid 12) := box27679_7_gram36_leftRows.map Grid.ofRows
theorem box27679_7_gram36_left_eq : splitChild? row27679Orientation.signs box27679_7_gram34_right 0 0 3 4 (146470171347142) false = box27679_7_gram36_left := by decide +kernel

def box27679_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram34_right 0 0 3 4 (146470171347142) true).map Grid.toRows)
def box27679_7_gram36_right : Option (Grid 12) := box27679_7_gram36_rightRows.map Grid.ofRows
theorem box27679_7_gram36_right_eq : splitChild? row27679Orientation.signs box27679_7_gram34_right 0 0 3 4 (146470171347142) true = box27679_7_gram36_right := by decide +kernel

def box27679_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram36_right.bind (run row27679Orientation.signs 3 0xb38490434031))).map Grid.toRows)
def box27679_7_gram50_run0 : Option (Grid 12) := box27679_7_gram50_run0Rows.map Grid.ofRows
theorem box27679_7_gram50_run0_eq : (box27679_7_gram36_right.bind (run row27679Orientation.signs 3 0xb38490434031)) = box27679_7_gram50_run0 := by decide +kernel

theorem box27679_7_gram50_run : box27679_7_gram36_right.bind (run row27679Orientation.signs 3 0xb38490434031) = box27679_7_gram50_run0 :=
  box27679_7_gram50_run0_eq

def box27679_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram50_run0 0 0 1 7 (-119654310919030) false).map Grid.toRows)
def box27679_7_gram50_left : Option (Grid 12) := box27679_7_gram50_leftRows.map Grid.ofRows
theorem box27679_7_gram50_left_eq : splitChild? row27679Orientation.signs box27679_7_gram50_run0 0 0 1 7 (-119654310919030) false = box27679_7_gram50_left := by decide +kernel

def box27679_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram50_run0 0 0 1 7 (-119654310919030) true).map Grid.toRows)
def box27679_7_gram50_right : Option (Grid 12) := box27679_7_gram50_rightRows.map Grid.ofRows
theorem box27679_7_gram50_right_eq : splitChild? row27679Orientation.signs box27679_7_gram50_run0 0 0 1 7 (-119654310919030) true = box27679_7_gram50_right := by decide +kernel

theorem box27679_7_gram82_run : box27679_7_gram32_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram32_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram32_right

def box27679_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram32_right 0 0 3 4 (166561237696087) false).map Grid.toRows)
def box27679_7_gram82_left : Option (Grid 12) := box27679_7_gram82_leftRows.map Grid.ofRows
theorem box27679_7_gram82_left_eq : splitChild? row27679Orientation.signs box27679_7_gram32_right 0 0 3 4 (166561237696087) false = box27679_7_gram82_left := by decide +kernel

def box27679_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram32_right 0 0 3 4 (166561237696087) true).map Grid.toRows)
def box27679_7_gram82_right : Option (Grid 12) := box27679_7_gram82_rightRows.map Grid.ofRows
theorem box27679_7_gram82_right_eq : splitChild? row27679Orientation.signs box27679_7_gram32_right 0 0 3 4 (166561237696087) true = box27679_7_gram82_right := by decide +kernel

theorem box27679_7_gram83_run : box27679_7_gram82_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram82_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram82_left

def box27679_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram82_left 0 0 1 7 (-60549685251280) false).map Grid.toRows)
def box27679_7_gram83_left : Option (Grid 12) := box27679_7_gram83_leftRows.map Grid.ofRows
theorem box27679_7_gram83_left_eq : splitChild? row27679Orientation.signs box27679_7_gram82_left 0 0 1 7 (-60549685251280) false = box27679_7_gram83_left := by decide +kernel

def box27679_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram82_left 0 0 1 7 (-60549685251280) true).map Grid.toRows)
def box27679_7_gram83_right : Option (Grid 12) := box27679_7_gram83_rightRows.map Grid.ofRows
theorem box27679_7_gram83_right_eq : splitChild? row27679Orientation.signs box27679_7_gram82_left 0 0 1 7 (-60549685251280) true = box27679_7_gram83_right := by decide +kernel

theorem box27679_7_gram84_run : box27679_7_gram83_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram83_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram83_left

def box27679_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram83_left 0 0 3 4 (146470171347142) false).map Grid.toRows)
def box27679_7_gram84_left : Option (Grid 12) := box27679_7_gram84_leftRows.map Grid.ofRows
theorem box27679_7_gram84_left_eq : splitChild? row27679Orientation.signs box27679_7_gram83_left 0 0 3 4 (146470171347142) false = box27679_7_gram84_left := by decide +kernel

def box27679_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram83_left 0 0 3 4 (146470171347142) true).map Grid.toRows)
def box27679_7_gram84_right : Option (Grid 12) := box27679_7_gram84_rightRows.map Grid.ofRows
theorem box27679_7_gram84_right_eq : splitChild? row27679Orientation.signs box27679_7_gram83_left 0 0 3 4 (146470171347142) true = box27679_7_gram84_right := by decide +kernel

def box27679_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram84_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_7_gram85_run0 : Option (Grid 12) := box27679_7_gram85_run0Rows.map Grid.ofRows
theorem box27679_7_gram85_run0_eq : (box27679_7_gram84_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_7_gram85_run0 := by decide +kernel

theorem box27679_7_gram85_run : box27679_7_gram84_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_7_gram85_run0 :=
  box27679_7_gram85_run0_eq

def box27679_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram85_run0 0 0 1 7 (-80251227140530) false).map Grid.toRows)
def box27679_7_gram85_left : Option (Grid 12) := box27679_7_gram85_leftRows.map Grid.ofRows
theorem box27679_7_gram85_left_eq : splitChild? row27679Orientation.signs box27679_7_gram85_run0 0 0 1 7 (-80251227140530) false = box27679_7_gram85_left := by decide +kernel

def box27679_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram85_run0 0 0 1 7 (-80251227140530) true).map Grid.toRows)
def box27679_7_gram85_right : Option (Grid 12) := box27679_7_gram85_rightRows.map Grid.ofRows
theorem box27679_7_gram85_right_eq : splitChild? row27679Orientation.signs box27679_7_gram85_run0 0 0 1 7 (-80251227140530) true = box27679_7_gram85_right := by decide +kernel

theorem box27679_7_gram114_run : box27679_7_gram84_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram84_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram84_right

def box27679_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram84_right 0 0 1 7 (-80251227140530) false).map Grid.toRows)
def box27679_7_gram114_left : Option (Grid 12) := box27679_7_gram114_leftRows.map Grid.ofRows
theorem box27679_7_gram114_left_eq : splitChild? row27679Orientation.signs box27679_7_gram84_right 0 0 1 7 (-80251227140530) false = box27679_7_gram114_left := by decide +kernel

def box27679_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram84_right 0 0 1 7 (-80251227140530) true).map Grid.toRows)
def box27679_7_gram114_right : Option (Grid 12) := box27679_7_gram114_rightRows.map Grid.ofRows
theorem box27679_7_gram114_right_eq : splitChild? row27679Orientation.signs box27679_7_gram84_right 0 0 1 7 (-80251227140530) true = box27679_7_gram114_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
