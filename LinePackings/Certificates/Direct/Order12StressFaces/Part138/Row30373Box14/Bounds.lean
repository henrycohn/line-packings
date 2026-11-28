module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30373_14_start : Option (Grid 12) := box30373_14_startRows.map Grid.ofRows
theorem box30373_14_start_eq : (some (angleStart row30373Pattern row30373Cuts (208959985835573, 209329421742506))) = box30373_14_start := by decide +kernel

def box30373_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_start.bind (run row30373Orientation.signs 5 0x957392736372a0726072))).map Grid.toRows)
def box30373_14_gram0_run0 : Option (Grid 12) := box30373_14_gram0_run0Rows.map Grid.ofRows
theorem box30373_14_gram0_run0_eq : (box30373_14_start.bind (run row30373Orientation.signs 5 0x957392736372a0726072)) = box30373_14_gram0_run0 := by decide +kernel

theorem box30373_14_gram0_run : box30373_14_start.bind (run row30373Orientation.signs 5 0x957392736372a0726072) = box30373_14_gram0_run0 :=
  box30373_14_gram0_run0_eq

def box30373_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram0_run0 0 0 0 9 (129468776335306) false).map Grid.toRows)
def box30373_14_gram0_left : Option (Grid 12) := box30373_14_gram0_leftRows.map Grid.ofRows
theorem box30373_14_gram0_left_eq : splitChild? row30373Orientation.signs box30373_14_gram0_run0 0 0 0 9 (129468776335306) false = box30373_14_gram0_left := by decide +kernel

def box30373_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram0_run0 0 0 0 9 (129468776335306) true).map Grid.toRows)
def box30373_14_gram0_right : Option (Grid 12) := box30373_14_gram0_rightRows.map Grid.ofRows
theorem box30373_14_gram0_right_eq : splitChild? row30373Orientation.signs box30373_14_gram0_run0 0 0 0 9 (129468776335306) true = box30373_14_gram0_right := by decide +kernel

theorem box30373_14_gram18_run : box30373_14_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram0_right

def box30373_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram0_right 0 0 0 5 (102645823534564) false).map Grid.toRows)
def box30373_14_gram18_left : Option (Grid 12) := box30373_14_gram18_leftRows.map Grid.ofRows
theorem box30373_14_gram18_left_eq : splitChild? row30373Orientation.signs box30373_14_gram0_right 0 0 0 5 (102645823534564) false = box30373_14_gram18_left := by decide +kernel

def box30373_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram0_right 0 0 0 5 (102645823534564) true).map Grid.toRows)
def box30373_14_gram18_right : Option (Grid 12) := box30373_14_gram18_rightRows.map Grid.ofRows
theorem box30373_14_gram18_right_eq : splitChild? row30373Orientation.signs box30373_14_gram0_right 0 0 0 5 (102645823534564) true = box30373_14_gram18_right := by decide +kernel

def box30373_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram18_right.bind (run row30373Orientation.signs 1 0x7053))).map Grid.toRows)
def box30373_14_gram48_run0 : Option (Grid 12) := box30373_14_gram48_run0Rows.map Grid.ofRows
theorem box30373_14_gram48_run0_eq : (box30373_14_gram18_right.bind (run row30373Orientation.signs 1 0x7053)) = box30373_14_gram48_run0 := by decide +kernel

theorem box30373_14_gram48_run : box30373_14_gram18_right.bind (run row30373Orientation.signs 1 0x7053) = box30373_14_gram48_run0 :=
  box30373_14_gram48_run0_eq

def box30373_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram48_run0 0 0 0 9 (169399099038906) false).map Grid.toRows)
def box30373_14_gram48_left : Option (Grid 12) := box30373_14_gram48_leftRows.map Grid.ofRows
theorem box30373_14_gram48_left_eq : splitChild? row30373Orientation.signs box30373_14_gram48_run0 0 0 0 9 (169399099038906) false = box30373_14_gram48_left := by decide +kernel

def box30373_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram48_run0 0 0 0 9 (169399099038906) true).map Grid.toRows)
def box30373_14_gram48_right : Option (Grid 12) := box30373_14_gram48_rightRows.map Grid.ofRows
theorem box30373_14_gram48_right_eq : splitChild? row30373Orientation.signs box30373_14_gram48_run0 0 0 0 9 (169399099038906) true = box30373_14_gram48_right := by decide +kernel

theorem box30373_14_gram62_run : box30373_14_gram48_right.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram48_right :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram48_right

def box30373_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram48_right 0 0 0 5 (133861382835939) false).map Grid.toRows)
def box30373_14_gram62_left : Option (Grid 12) := box30373_14_gram62_leftRows.map Grid.ofRows
theorem box30373_14_gram62_left_eq : splitChild? row30373Orientation.signs box30373_14_gram48_right 0 0 0 5 (133861382835939) false = box30373_14_gram62_left := by decide +kernel

def box30373_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram48_right 0 0 0 5 (133861382835939) true).map Grid.toRows)
def box30373_14_gram62_right : Option (Grid 12) := box30373_14_gram62_rightRows.map Grid.ofRows
theorem box30373_14_gram62_right_eq : splitChild? row30373Orientation.signs box30373_14_gram48_right 0 0 0 5 (133861382835939) true = box30373_14_gram62_right := by decide +kernel

def box30373_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram62_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
def box30373_14_gram63_run0 : Option (Grid 12) := box30373_14_gram63_run0Rows.map Grid.ofRows
theorem box30373_14_gram63_run0_eq : (box30373_14_gram62_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_14_gram63_run0 := by decide +kernel

theorem box30373_14_gram63_run : box30373_14_gram62_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_14_gram63_run0 :=
  box30373_14_gram63_run0_eq

def box30373_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram63_run0 0 0 0 9 (189364260390706) false).map Grid.toRows)
def box30373_14_gram63_left : Option (Grid 12) := box30373_14_gram63_leftRows.map Grid.ofRows
theorem box30373_14_gram63_left_eq : splitChild? row30373Orientation.signs box30373_14_gram63_run0 0 0 0 9 (189364260390706) false = box30373_14_gram63_left := by decide +kernel

def box30373_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram63_run0 0 0 0 9 (189364260390706) true).map Grid.toRows)
def box30373_14_gram63_right : Option (Grid 12) := box30373_14_gram63_rightRows.map Grid.ofRows
theorem box30373_14_gram63_right_eq : splitChild? row30373Orientation.signs box30373_14_gram63_run0 0 0 0 9 (189364260390706) true = box30373_14_gram63_right := by decide +kernel

def box30373_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram63_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
def box30373_14_gram77_run0 : Option (Grid 12) := box30373_14_gram77_run0Rows.map Grid.ofRows
theorem box30373_14_gram77_run0_eq : (box30373_14_gram63_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_14_gram77_run0 := by decide +kernel

theorem box30373_14_gram77_run : box30373_14_gram63_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_14_gram77_run0 :=
  box30373_14_gram77_run0_eq

def box30373_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram77_run0 0 0 0 5 (118253603185251) false).map Grid.toRows)
def box30373_14_gram77_left : Option (Grid 12) := box30373_14_gram77_leftRows.map Grid.ofRows
theorem box30373_14_gram77_left_eq : splitChild? row30373Orientation.signs box30373_14_gram77_run0 0 0 0 5 (118253603185251) false = box30373_14_gram77_left := by decide +kernel

def box30373_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram77_run0 0 0 0 5 (118253603185251) true).map Grid.toRows)
def box30373_14_gram77_right : Option (Grid 12) := box30373_14_gram77_rightRows.map Grid.ofRows
theorem box30373_14_gram77_right_eq : splitChild? row30373Orientation.signs box30373_14_gram77_run0 0 0 0 5 (118253603185251) true = box30373_14_gram77_right := by decide +kernel

def box30373_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram77_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150))).map Grid.toRows)
def box30373_14_gram85_run0 : Option (Grid 12) := box30373_14_gram85_run0Rows.map Grid.ofRows
theorem box30373_14_gram85_run0_eq : (box30373_14_gram77_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150)) = box30373_14_gram85_run0 := by decide +kernel

theorem box30373_14_gram85_run : box30373_14_gram77_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150) = box30373_14_gram85_run0 :=
  box30373_14_gram85_run0_eq

def box30373_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram85_run0 0 0 0 9 (199346841066606) false).map Grid.toRows)
def box30373_14_gram85_left : Option (Grid 12) := box30373_14_gram85_leftRows.map Grid.ofRows
theorem box30373_14_gram85_left_eq : splitChild? row30373Orientation.signs box30373_14_gram85_run0 0 0 0 9 (199346841066606) false = box30373_14_gram85_left := by decide +kernel

def box30373_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram85_run0 0 0 0 9 (199346841066606) true).map Grid.toRows)
def box30373_14_gram85_right : Option (Grid 12) := box30373_14_gram85_rightRows.map Grid.ofRows
theorem box30373_14_gram85_right_eq : splitChild? row30373Orientation.signs box30373_14_gram85_run0 0 0 0 9 (199346841066606) true = box30373_14_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
