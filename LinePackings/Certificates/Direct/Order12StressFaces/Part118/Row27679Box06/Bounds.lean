module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27679_6_start : Option (Grid 12) := box27679_6_startRows.map Grid.ofRows
theorem box27679_6_start_eq : (some (angleStart row27679Pattern row27679Cuts (206004498580110, 206373934487043))) = box27679_6_start := by decide +kernel

def box27679_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210))).map Grid.toRows)
def box27679_6_gram0_run0 : Option (Grid 12) := box27679_6_gram0_run0Rows.map Grid.ofRows
theorem box27679_6_gram0_run0_eq : (box27679_6_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210)) = box27679_6_gram0_run0 := by decide +kernel

theorem box27679_6_gram0_run : box27679_6_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210) = box27679_6_gram0_run0 :=
  box27679_6_gram0_run0_eq

def box27679_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram0_run0 0 0 3 4 (125815610414990) false).map Grid.toRows)
def box27679_6_gram0_left : Option (Grid 12) := box27679_6_gram0_leftRows.map Grid.ofRows
theorem box27679_6_gram0_left_eq : splitChild? row27679Orientation.signs box27679_6_gram0_run0 0 0 3 4 (125815610414990) false = box27679_6_gram0_left := by decide +kernel

def box27679_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram0_run0 0 0 3 4 (125815610414990) true).map Grid.toRows)
def box27679_6_gram0_right : Option (Grid 12) := box27679_6_gram0_rightRows.map Grid.ofRows
theorem box27679_6_gram0_right_eq : splitChild? row27679Orientation.signs box27679_6_gram0_run0 0 0 3 4 (125815610414990) true = box27679_6_gram0_right := by decide +kernel

def box27679_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_6_gram28_run0 : Option (Grid 12) := box27679_6_gram28_run0Rows.map Grid.ofRows
theorem box27679_6_gram28_run0_eq : (box27679_6_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_6_gram28_run0 := by decide +kernel

theorem box27679_6_gram28_run : box27679_6_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_6_gram28_run0 :=
  box27679_6_gram28_run0_eq

def box27679_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_run0 0 0 1 7 (-100332104379002) false).map Grid.toRows)
def box27679_6_gram28_left : Option (Grid 12) := box27679_6_gram28_leftRows.map Grid.ofRows
theorem box27679_6_gram28_left_eq : splitChild? row27679Orientation.signs box27679_6_gram28_run0 0 0 1 7 (-100332104379002) false = box27679_6_gram28_left := by decide +kernel

def box27679_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_run0 0 0 1 7 (-100332104379002) true).map Grid.toRows)
def box27679_6_gram28_right : Option (Grid 12) := box27679_6_gram28_rightRows.map Grid.ofRows
theorem box27679_6_gram28_right_eq : splitChild? row27679Orientation.signs box27679_6_gram28_run0 0 0 1 7 (-100332104379002) true = box27679_6_gram28_right := by decide +kernel

theorem box27679_6_gram29_run : box27679_6_gram28_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram28_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram28_left

def box27679_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_left 0 0 3 4 (166094772451016) false).map Grid.toRows)
def box27679_6_gram29_left : Option (Grid 12) := box27679_6_gram29_leftRows.map Grid.ofRows
theorem box27679_6_gram29_left_eq : splitChild? row27679Orientation.signs box27679_6_gram28_left 0 0 3 4 (166094772451016) false = box27679_6_gram29_left := by decide +kernel

def box27679_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_left 0 0 3 4 (166094772451016) true).map Grid.toRows)
def box27679_6_gram29_right : Option (Grid 12) := box27679_6_gram29_rightRows.map Grid.ofRows
theorem box27679_6_gram29_right_eq : splitChild? row27679Orientation.signs box27679_6_gram28_left 0 0 3 4 (166094772451016) true = box27679_6_gram29_right := by decide +kernel

def box27679_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram29_left.bind (run row27679Orientation.signs 1 0x4031))).map Grid.toRows)
def box27679_6_gram30_run0 : Option (Grid 12) := box27679_6_gram30_run0Rows.map Grid.ofRows
theorem box27679_6_gram30_run0_eq : (box27679_6_gram29_left.bind (run row27679Orientation.signs 1 0x4031)) = box27679_6_gram30_run0 := by decide +kernel

theorem box27679_6_gram30_run : box27679_6_gram29_left.bind (run row27679Orientation.signs 1 0x4031) = box27679_6_gram30_run0 :=
  box27679_6_gram30_run0_eq

def box27679_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram30_run0 0 0 1 7 (-140466102525514) false).map Grid.toRows)
def box27679_6_gram30_left : Option (Grid 12) := box27679_6_gram30_leftRows.map Grid.ofRows
theorem box27679_6_gram30_left_eq : splitChild? row27679Orientation.signs box27679_6_gram30_run0 0 0 1 7 (-140466102525514) false = box27679_6_gram30_left := by decide +kernel

def box27679_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram30_run0 0 0 1 7 (-140466102525514) true).map Grid.toRows)
def box27679_6_gram30_right : Option (Grid 12) := box27679_6_gram30_rightRows.map Grid.ofRows
theorem box27679_6_gram30_right_eq : splitChild? row27679Orientation.signs box27679_6_gram30_run0 0 0 1 7 (-140466102525514) true = box27679_6_gram30_right := by decide +kernel

theorem box27679_6_gram32_run : box27679_6_gram30_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram30_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram30_right

def box27679_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram30_right 0 0 3 4 (145955191433003) false).map Grid.toRows)
def box27679_6_gram32_left : Option (Grid 12) := box27679_6_gram32_leftRows.map Grid.ofRows
theorem box27679_6_gram32_left_eq : splitChild? row27679Orientation.signs box27679_6_gram30_right 0 0 3 4 (145955191433003) false = box27679_6_gram32_left := by decide +kernel

def box27679_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram30_right 0 0 3 4 (145955191433003) true).map Grid.toRows)
def box27679_6_gram32_right : Option (Grid 12) := box27679_6_gram32_rightRows.map Grid.ofRows
theorem box27679_6_gram32_right_eq : splitChild? row27679Orientation.signs box27679_6_gram30_right 0 0 3 4 (145955191433003) true = box27679_6_gram32_right := by decide +kernel

theorem box27679_6_gram72_run : box27679_6_gram28_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram28_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram28_right

def box27679_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_right 0 0 3 4 (166094772451016) false).map Grid.toRows)
def box27679_6_gram72_left : Option (Grid 12) := box27679_6_gram72_leftRows.map Grid.ofRows
theorem box27679_6_gram72_left_eq : splitChild? row27679Orientation.signs box27679_6_gram28_right 0 0 3 4 (166094772451016) false = box27679_6_gram72_left := by decide +kernel

def box27679_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram28_right 0 0 3 4 (166094772451016) true).map Grid.toRows)
def box27679_6_gram72_right : Option (Grid 12) := box27679_6_gram72_rightRows.map Grid.ofRows
theorem box27679_6_gram72_right_eq : splitChild? row27679Orientation.signs box27679_6_gram28_right 0 0 3 4 (166094772451016) true = box27679_6_gram72_right := by decide +kernel

def box27679_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram72_left.bind (run row27679Orientation.signs 3 0xb184b0838043))).map Grid.toRows)
def box27679_6_gram73_run0 : Option (Grid 12) := box27679_6_gram73_run0Rows.map Grid.ofRows
theorem box27679_6_gram73_run0_eq : (box27679_6_gram72_left.bind (run row27679Orientation.signs 3 0xb184b0838043)) = box27679_6_gram73_run0 := by decide +kernel

theorem box27679_6_gram73_run : box27679_6_gram72_left.bind (run row27679Orientation.signs 3 0xb184b0838043) = box27679_6_gram73_run0 :=
  box27679_6_gram73_run0_eq

def box27679_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_run0 0 0 1 7 (-60198106232490) false).map Grid.toRows)
def box27679_6_gram73_left : Option (Grid 12) := box27679_6_gram73_leftRows.map Grid.ofRows
theorem box27679_6_gram73_left_eq : splitChild? row27679Orientation.signs box27679_6_gram73_run0 0 0 1 7 (-60198106232490) false = box27679_6_gram73_left := by decide +kernel

def box27679_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_run0 0 0 1 7 (-60198106232490) true).map Grid.toRows)
def box27679_6_gram73_right : Option (Grid 12) := box27679_6_gram73_rightRows.map Grid.ofRows
theorem box27679_6_gram73_right_eq : splitChild? row27679Orientation.signs box27679_6_gram73_run0 0 0 1 7 (-60198106232490) true = box27679_6_gram73_right := by decide +kernel

theorem box27679_6_gram74_run : box27679_6_gram73_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram73_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram73_left

def box27679_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_left 0 0 3 4 (145955191433003) false).map Grid.toRows)
def box27679_6_gram74_left : Option (Grid 12) := box27679_6_gram74_leftRows.map Grid.ofRows
theorem box27679_6_gram74_left_eq : splitChild? row27679Orientation.signs box27679_6_gram73_left 0 0 3 4 (145955191433003) false = box27679_6_gram74_left := by decide +kernel

def box27679_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_left 0 0 3 4 (145955191433003) true).map Grid.toRows)
def box27679_6_gram74_right : Option (Grid 12) := box27679_6_gram74_rightRows.map Grid.ofRows
theorem box27679_6_gram74_right_eq : splitChild? row27679Orientation.signs box27679_6_gram73_left 0 0 3 4 (145955191433003) true = box27679_6_gram74_right := by decide +kernel

def box27679_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram74_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_6_gram75_run0 : Option (Grid 12) := box27679_6_gram75_run0Rows.map Grid.ofRows
theorem box27679_6_gram75_run0_eq : (box27679_6_gram74_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_6_gram75_run0 := by decide +kernel

theorem box27679_6_gram75_run : box27679_6_gram74_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_6_gram75_run0 :=
  box27679_6_gram75_run0_eq

def box27679_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram75_run0 0 0 1 7 (-80265105305746) false).map Grid.toRows)
def box27679_6_gram75_left : Option (Grid 12) := box27679_6_gram75_leftRows.map Grid.ofRows
theorem box27679_6_gram75_left_eq : splitChild? row27679Orientation.signs box27679_6_gram75_run0 0 0 1 7 (-80265105305746) false = box27679_6_gram75_left := by decide +kernel

def box27679_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram75_run0 0 0 1 7 (-80265105305746) true).map Grid.toRows)
def box27679_6_gram75_right : Option (Grid 12) := box27679_6_gram75_rightRows.map Grid.ofRows
theorem box27679_6_gram75_right_eq : splitChild? row27679Orientation.signs box27679_6_gram75_run0 0 0 1 7 (-80265105305746) true = box27679_6_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
