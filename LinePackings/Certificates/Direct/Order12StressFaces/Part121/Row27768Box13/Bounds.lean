module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27768_13_start : Option (Grid 12) := box27768_13_startRows.map Grid.ofRows
theorem box27768_13_start_eq : (some (angleStart row27768Pattern row27768Cuts (208590549928640, 208959985835573))) = box27768_13_start := by decide +kernel

def box27768_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_start.bind (run row27768Orientation.signs 4 0x2130b264926475a1))).map Grid.toRows)
def box27768_13_gram0_run0 : Option (Grid 12) := box27768_13_gram0_run0Rows.map Grid.ofRows
theorem box27768_13_gram0_run0_eq : (box27768_13_start.bind (run row27768Orientation.signs 4 0x2130b264926475a1)) = box27768_13_gram0_run0 := by decide +kernel

theorem box27768_13_gram0_run : box27768_13_start.bind (run row27768Orientation.signs 4 0x2130b264926475a1) = box27768_13_gram0_run0 :=
  box27768_13_gram0_run0_eq

def box27768_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_run0 0 0 0 5 (120321873988820) false).map Grid.toRows)
def box27768_13_gram0_left : Option (Grid 12) := box27768_13_gram0_leftRows.map Grid.ofRows
theorem box27768_13_gram0_left_eq : splitChild? row27768Orientation.signs box27768_13_gram0_run0 0 0 0 5 (120321873988820) false = box27768_13_gram0_left := by decide +kernel

def box27768_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_run0 0 0 0 5 (120321873988820) true).map Grid.toRows)
def box27768_13_gram0_right : Option (Grid 12) := box27768_13_gram0_rightRows.map Grid.ofRows
theorem box27768_13_gram0_right_eq : splitChild? row27768Orientation.signs box27768_13_gram0_run0 0 0 0 5 (120321873988820) true = box27768_13_gram0_right := by decide +kernel

theorem box27768_13_gram1_run : box27768_13_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram0_left

def box27768_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_left 0 0 1 2 (91611540559708) false).map Grid.toRows)
def box27768_13_gram1_left : Option (Grid 12) := box27768_13_gram1_leftRows.map Grid.ofRows
theorem box27768_13_gram1_left_eq : splitChild? row27768Orientation.signs box27768_13_gram0_left 0 0 1 2 (91611540559708) false = box27768_13_gram1_left := by decide +kernel

def box27768_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_left 0 0 1 2 (91611540559708) true).map Grid.toRows)
def box27768_13_gram1_right : Option (Grid 12) := box27768_13_gram1_rightRows.map Grid.ofRows
theorem box27768_13_gram1_right_eq : splitChild? row27768Orientation.signs box27768_13_gram0_left 0 0 1 2 (91611540559708) true = box27768_13_gram1_right := by decide +kernel

theorem box27768_13_gram2_run : box27768_13_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram1_left

def box27768_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram1_left 0 0 0 5 (76002818065444) false).map Grid.toRows)
def box27768_13_gram2_left : Option (Grid 12) := box27768_13_gram2_leftRows.map Grid.ofRows
theorem box27768_13_gram2_left_eq : splitChild? row27768Orientation.signs box27768_13_gram1_left 0 0 0 5 (76002818065444) false = box27768_13_gram2_left := by decide +kernel

def box27768_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram1_left 0 0 0 5 (76002818065444) true).map Grid.toRows)
def box27768_13_gram2_right : Option (Grid 12) := box27768_13_gram2_rightRows.map Grid.ofRows
theorem box27768_13_gram2_right_eq : splitChild? row27768Orientation.signs box27768_13_gram1_left 0 0 0 5 (76002818065444) true = box27768_13_gram2_right := by decide +kernel

theorem box27768_13_gram10_run : box27768_13_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram2_right

def box27768_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram2_right 0 0 1 2 (59646916331018) false).map Grid.toRows)
def box27768_13_gram10_left : Option (Grid 12) := box27768_13_gram10_leftRows.map Grid.ofRows
theorem box27768_13_gram10_left_eq : splitChild? row27768Orientation.signs box27768_13_gram2_right 0 0 1 2 (59646916331018) false = box27768_13_gram10_left := by decide +kernel

def box27768_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram2_right 0 0 1 2 (59646916331018) true).map Grid.toRows)
def box27768_13_gram10_right : Option (Grid 12) := box27768_13_gram10_rightRows.map Grid.ofRows
theorem box27768_13_gram10_right_eq : splitChild? row27768Orientation.signs box27768_13_gram2_right 0 0 1 2 (59646916331018) true = box27768_13_gram10_right := by decide +kernel

def box27768_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram10_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
def box27768_13_gram22_run0 : Option (Grid 12) := box27768_13_gram22_run0Rows.map Grid.ofRows
theorem box27768_13_gram22_run0_eq : (box27768_13_gram10_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_13_gram22_run0 := by decide +kernel

theorem box27768_13_gram22_run : box27768_13_gram10_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_13_gram22_run0 :=
  box27768_13_gram22_run0_eq

def box27768_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram22_run0 0 0 0 5 (98162346027132) false).map Grid.toRows)
def box27768_13_gram22_left : Option (Grid 12) := box27768_13_gram22_leftRows.map Grid.ofRows
theorem box27768_13_gram22_left_eq : splitChild? row27768Orientation.signs box27768_13_gram22_run0 0 0 0 5 (98162346027132) false = box27768_13_gram22_left := by decide +kernel

def box27768_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram22_run0 0 0 0 5 (98162346027132) true).map Grid.toRows)
def box27768_13_gram22_right : Option (Grid 12) := box27768_13_gram22_rightRows.map Grid.ofRows
theorem box27768_13_gram22_right_eq : splitChild? row27768Orientation.signs box27768_13_gram22_run0 0 0 0 5 (98162346027132) true = box27768_13_gram22_right := by decide +kernel

theorem box27768_13_gram62_run : box27768_13_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram0_right

def box27768_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_right 0 0 1 2 (91611540559708) false).map Grid.toRows)
def box27768_13_gram62_left : Option (Grid 12) := box27768_13_gram62_leftRows.map Grid.ofRows
theorem box27768_13_gram62_left_eq : splitChild? row27768Orientation.signs box27768_13_gram0_right 0 0 1 2 (91611540559708) false = box27768_13_gram62_left := by decide +kernel

def box27768_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram0_right 0 0 1 2 (91611540559708) true).map Grid.toRows)
def box27768_13_gram62_right : Option (Grid 12) := box27768_13_gram62_rightRows.map Grid.ofRows
theorem box27768_13_gram62_right_eq : splitChild? row27768Orientation.signs box27768_13_gram0_right 0 0 1 2 (91611540559708) true = box27768_13_gram62_right := by decide +kernel

theorem box27768_13_gram63_run : box27768_13_gram62_left.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram62_left :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram62_left

def box27768_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram62_left 0 0 0 5 (164640929912196) false).map Grid.toRows)
def box27768_13_gram63_left : Option (Grid 12) := box27768_13_gram63_leftRows.map Grid.ofRows
theorem box27768_13_gram63_left_eq : splitChild? row27768Orientation.signs box27768_13_gram62_left 0 0 0 5 (164640929912196) false = box27768_13_gram63_left := by decide +kernel

def box27768_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram62_left 0 0 0 5 (164640929912196) true).map Grid.toRows)
def box27768_13_gram63_right : Option (Grid 12) := box27768_13_gram63_rightRows.map Grid.ofRows
theorem box27768_13_gram63_right_eq : splitChild? row27768Orientation.signs box27768_13_gram62_left 0 0 0 5 (164640929912196) true = box27768_13_gram63_right := by decide +kernel

def box27768_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram63_left.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
def box27768_13_gram64_run0 : Option (Grid 12) := box27768_13_gram64_run0Rows.map Grid.ofRows
theorem box27768_13_gram64_run0_eq : (box27768_13_gram63_left.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_13_gram64_run0 := by decide +kernel

theorem box27768_13_gram64_run : box27768_13_gram63_left.bind (run row27768Orientation.signs 2 0x43904051) = box27768_13_gram64_run0 :=
  box27768_13_gram64_run0_eq

def box27768_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram64_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
def box27768_13_gram64_left : Option (Grid 12) := box27768_13_gram64_leftRows.map Grid.ofRows
theorem box27768_13_gram64_left_eq : splitChild? row27768Orientation.signs box27768_13_gram64_run0 0 0 1 2 (59646916331018) false = box27768_13_gram64_left := by decide +kernel

def box27768_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram64_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
def box27768_13_gram64_right : Option (Grid 12) := box27768_13_gram64_rightRows.map Grid.ofRows
theorem box27768_13_gram64_right_eq : splitChild? row27768Orientation.signs box27768_13_gram64_run0 0 0 1 2 (59646916331018) true = box27768_13_gram64_right := by decide +kernel

def box27768_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram64_left.bind (run row27768Orientation.signs 1 0xa271))).map Grid.toRows)
def box27768_13_gram65_run0 : Option (Grid 12) := box27768_13_gram65_run0Rows.map Grid.ofRows
theorem box27768_13_gram65_run0_eq : (box27768_13_gram64_left.bind (run row27768Orientation.signs 1 0xa271)) = box27768_13_gram65_run0 := by decide +kernel

theorem box27768_13_gram65_run : box27768_13_gram64_left.bind (run row27768Orientation.signs 1 0xa271) = box27768_13_gram65_run0 :=
  box27768_13_gram65_run0_eq

def box27768_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram65_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
def box27768_13_gram65_left : Option (Grid 12) := box27768_13_gram65_leftRows.map Grid.ofRows
theorem box27768_13_gram65_left_eq : splitChild? row27768Orientation.signs box27768_13_gram65_run0 0 0 0 5 (142481401950508) false = box27768_13_gram65_left := by decide +kernel

def box27768_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram65_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
def box27768_13_gram65_right : Option (Grid 12) := box27768_13_gram65_rightRows.map Grid.ofRows
theorem box27768_13_gram65_right_eq : splitChild? row27768Orientation.signs box27768_13_gram65_run0 0 0 0 5 (142481401950508) true = box27768_13_gram65_right := by decide +kernel

def box27768_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram65_left.bind (run row27768Orientation.signs 6 0xa08373a27642a32132505210))).map Grid.toRows)
def box27768_13_gram66_run0 : Option (Grid 12) := box27768_13_gram66_run0Rows.map Grid.ofRows
theorem box27768_13_gram66_run0_eq : (box27768_13_gram65_left.bind (run row27768Orientation.signs 6 0xa08373a27642a32132505210)) = box27768_13_gram66_run0 := by decide +kernel

theorem box27768_13_gram66_run : box27768_13_gram65_left.bind (run row27768Orientation.signs 6 0xa08373a27642a32132505210) = box27768_13_gram66_run0 :=
  box27768_13_gram66_run0_eq

def box27768_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram66_run0 0 0 1 2 (43664604216673) false).map Grid.toRows)
def box27768_13_gram66_left : Option (Grid 12) := box27768_13_gram66_leftRows.map Grid.ofRows
theorem box27768_13_gram66_left_eq : splitChild? row27768Orientation.signs box27768_13_gram66_run0 0 0 1 2 (43664604216673) false = box27768_13_gram66_left := by decide +kernel

def box27768_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram66_run0 0 0 1 2 (43664604216673) true).map Grid.toRows)
def box27768_13_gram66_right : Option (Grid 12) := box27768_13_gram66_rightRows.map Grid.ofRows
theorem box27768_13_gram66_right_eq : splitChild? row27768Orientation.signs box27768_13_gram66_run0 0 0 1 2 (43664604216673) true = box27768_13_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
