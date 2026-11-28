module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27768_15_start : Option (Grid 12) := box27768_15_startRows.map Grid.ofRows
theorem box27768_15_start_eq : (some (angleStart row27768Pattern row27768Cuts (209329421742506, 209698857649439))) = box27768_15_start := by decide +kernel

def box27768_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_start.bind (run row27768Orientation.signs 7 0x21303210b26475a1924021303210))).map Grid.toRows)
def box27768_15_gram0_run0 : Option (Grid 12) := box27768_15_gram0_run0Rows.map Grid.ofRows
theorem box27768_15_gram0_run0_eq : (box27768_15_start.bind (run row27768Orientation.signs 7 0x21303210b26475a1924021303210)) = box27768_15_gram0_run0 := by decide +kernel

theorem box27768_15_gram0_run : box27768_15_start.bind (run row27768Orientation.signs 7 0x21303210b26475a1924021303210) = box27768_15_gram0_run0 :=
  box27768_15_gram0_run0_eq

def box27768_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_run0 0 0 0 5 (121726370613165) false).map Grid.toRows)
def box27768_15_gram0_left : Option (Grid 12) := box27768_15_gram0_leftRows.map Grid.ofRows
theorem box27768_15_gram0_left_eq : splitChild? row27768Orientation.signs box27768_15_gram0_run0 0 0 0 5 (121726370613165) false = box27768_15_gram0_left := by decide +kernel

def box27768_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_run0 0 0 0 5 (121726370613165) true).map Grid.toRows)
def box27768_15_gram0_right : Option (Grid 12) := box27768_15_gram0_rightRows.map Grid.ofRows
theorem box27768_15_gram0_right_eq : splitChild? row27768Orientation.signs box27768_15_gram0_run0 0 0 0 5 (121726370613165) true = box27768_15_gram0_right := by decide +kernel

theorem box27768_15_gram1_run : box27768_15_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram0_left

def box27768_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_left 0 0 1 2 (93259581437970) false).map Grid.toRows)
def box27768_15_gram1_left : Option (Grid 12) := box27768_15_gram1_leftRows.map Grid.ofRows
theorem box27768_15_gram1_left_eq : splitChild? row27768Orientation.signs box27768_15_gram0_left 0 0 1 2 (93259581437970) false = box27768_15_gram1_left := by decide +kernel

def box27768_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_left 0 0 1 2 (93259581437970) true).map Grid.toRows)
def box27768_15_gram1_right : Option (Grid 12) := box27768_15_gram1_rightRows.map Grid.ofRows
theorem box27768_15_gram1_right_eq : splitChild? row27768Orientation.signs box27768_15_gram0_left 0 0 1 2 (93259581437970) true = box27768_15_gram1_right := by decide +kernel

theorem box27768_15_gram2_run : box27768_15_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram1_left

def box27768_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram1_left 0 0 0 5 (77740127095028) false).map Grid.toRows)
def box27768_15_gram2_left : Option (Grid 12) := box27768_15_gram2_leftRows.map Grid.ofRows
theorem box27768_15_gram2_left_eq : splitChild? row27768Orientation.signs box27768_15_gram1_left 0 0 0 5 (77740127095028) false = box27768_15_gram2_left := by decide +kernel

def box27768_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram1_left 0 0 0 5 (77740127095028) true).map Grid.toRows)
def box27768_15_gram2_right : Option (Grid 12) := box27768_15_gram2_rightRows.map Grid.ofRows
theorem box27768_15_gram2_right_eq : splitChild? row27768Orientation.signs box27768_15_gram1_left 0 0 0 5 (77740127095028) true = box27768_15_gram2_right := by decide +kernel

theorem box27768_15_gram12_run : box27768_15_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram2_right

def box27768_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram2_right 0 0 1 2 (61567976695786) false).map Grid.toRows)
def box27768_15_gram12_left : Option (Grid 12) := box27768_15_gram12_leftRows.map Grid.ofRows
theorem box27768_15_gram12_left_eq : splitChild? row27768Orientation.signs box27768_15_gram2_right 0 0 1 2 (61567976695786) false = box27768_15_gram12_left := by decide +kernel

def box27768_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram2_right 0 0 1 2 (61567976695786) true).map Grid.toRows)
def box27768_15_gram12_right : Option (Grid 12) := box27768_15_gram12_rightRows.map Grid.ofRows
theorem box27768_15_gram12_right_eq : splitChild? row27768Orientation.signs box27768_15_gram2_right 0 0 1 2 (61567976695786) true = box27768_15_gram12_right := by decide +kernel

def box27768_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram12_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
def box27768_15_gram26_run0 : Option (Grid 12) := box27768_15_gram26_run0Rows.map Grid.ofRows
theorem box27768_15_gram26_run0_eq : (box27768_15_gram12_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_15_gram26_run0 := by decide +kernel

theorem box27768_15_gram26_run : box27768_15_gram12_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_15_gram26_run0 :=
  box27768_15_gram26_run0_eq

def box27768_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram26_run0 0 0 0 5 (99733248854096) false).map Grid.toRows)
def box27768_15_gram26_left : Option (Grid 12) := box27768_15_gram26_leftRows.map Grid.ofRows
theorem box27768_15_gram26_left_eq : splitChild? row27768Orientation.signs box27768_15_gram26_run0 0 0 0 5 (99733248854096) false = box27768_15_gram26_left := by decide +kernel

def box27768_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram26_run0 0 0 0 5 (99733248854096) true).map Grid.toRows)
def box27768_15_gram26_right : Option (Grid 12) := box27768_15_gram26_rightRows.map Grid.ofRows
theorem box27768_15_gram26_right_eq : splitChild? row27768Orientation.signs box27768_15_gram26_run0 0 0 0 5 (99733248854096) true = box27768_15_gram26_right := by decide +kernel

def box27768_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram1_right.bind (run row27768Orientation.signs 15 0x213032102130632032105021213032108231213032102130321021303210))).map Grid.toRows)
def box27768_15_gram55_run0 : Option (Grid 12) := box27768_15_gram55_run0Rows.map Grid.ofRows
theorem box27768_15_gram55_run0_eq : (box27768_15_gram1_right.bind (run row27768Orientation.signs 15 0x213032102130632032105021213032108231213032102130321021303210)) = box27768_15_gram55_run0 := by decide +kernel

theorem box27768_15_gram55_run : box27768_15_gram1_right.bind (run row27768Orientation.signs 15 0x213032102130632032105021213032108231213032102130321021303210) = box27768_15_gram55_run0 :=
  box27768_15_gram55_run0_eq

def box27768_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram55_run0 0 0 0 5 (79675564356622) false).map Grid.toRows)
def box27768_15_gram55_left : Option (Grid 12) := box27768_15_gram55_leftRows.map Grid.ofRows
theorem box27768_15_gram55_left_eq : splitChild? row27768Orientation.signs box27768_15_gram55_run0 0 0 0 5 (79675564356622) false = box27768_15_gram55_left := by decide +kernel

def box27768_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram55_run0 0 0 0 5 (79675564356622) true).map Grid.toRows)
def box27768_15_gram55_right : Option (Grid 12) := box27768_15_gram55_rightRows.map Grid.ofRows
theorem box27768_15_gram55_right_eq : splitChild? row27768Orientation.signs box27768_15_gram55_run0 0 0 0 5 (79675564356622) true = box27768_15_gram55_right := by decide +kernel

theorem box27768_15_gram74_run : box27768_15_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram0_right

def box27768_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_right 0 0 1 2 (93259581437970) false).map Grid.toRows)
def box27768_15_gram74_left : Option (Grid 12) := box27768_15_gram74_leftRows.map Grid.ofRows
theorem box27768_15_gram74_left_eq : splitChild? row27768Orientation.signs box27768_15_gram0_right 0 0 1 2 (93259581437970) false = box27768_15_gram74_left := by decide +kernel

def box27768_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram0_right 0 0 1 2 (93259581437970) true).map Grid.toRows)
def box27768_15_gram74_right : Option (Grid 12) := box27768_15_gram74_rightRows.map Grid.ofRows
theorem box27768_15_gram74_right_eq : splitChild? row27768Orientation.signs box27768_15_gram0_right 0 0 1 2 (93259581437970) true = box27768_15_gram74_right := by decide +kernel

theorem box27768_15_gram75_run : box27768_15_gram74_left.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram74_left :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram74_left

def box27768_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram74_left 0 0 0 5 (165712614131302) false).map Grid.toRows)
def box27768_15_gram75_left : Option (Grid 12) := box27768_15_gram75_leftRows.map Grid.ofRows
theorem box27768_15_gram75_left_eq : splitChild? row27768Orientation.signs box27768_15_gram74_left 0 0 0 5 (165712614131302) false = box27768_15_gram75_left := by decide +kernel

def box27768_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram74_left 0 0 0 5 (165712614131302) true).map Grid.toRows)
def box27768_15_gram75_right : Option (Grid 12) := box27768_15_gram75_rightRows.map Grid.ofRows
theorem box27768_15_gram75_right_eq : splitChild? row27768Orientation.signs box27768_15_gram74_left 0 0 0 5 (165712614131302) true = box27768_15_gram75_right := by decide +kernel

def box27768_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram75_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
def box27768_15_gram76_run0 : Option (Grid 12) := box27768_15_gram76_run0Rows.map Grid.ofRows
theorem box27768_15_gram76_run0_eq : (box27768_15_gram75_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_15_gram76_run0 := by decide +kernel

theorem box27768_15_gram76_run : box27768_15_gram75_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_15_gram76_run0 :=
  box27768_15_gram76_run0_eq

def box27768_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram76_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
def box27768_15_gram76_left : Option (Grid 12) := box27768_15_gram76_leftRows.map Grid.ofRows
theorem box27768_15_gram76_left_eq : splitChild? row27768Orientation.signs box27768_15_gram76_run0 0 0 1 2 (61567976695786) false = box27768_15_gram76_left := by decide +kernel

def box27768_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram76_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
def box27768_15_gram76_right : Option (Grid 12) := box27768_15_gram76_rightRows.map Grid.ofRows
theorem box27768_15_gram76_right_eq : splitChild? row27768Orientation.signs box27768_15_gram76_run0 0 0 1 2 (61567976695786) true = box27768_15_gram76_right := by decide +kernel

def box27768_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram76_left.bind (run row27768Orientation.signs 1 0xa271))).map Grid.toRows)
def box27768_15_gram77_run0 : Option (Grid 12) := box27768_15_gram77_run0Rows.map Grid.ofRows
theorem box27768_15_gram77_run0_eq : (box27768_15_gram76_left.bind (run row27768Orientation.signs 1 0xa271)) = box27768_15_gram77_run0 := by decide +kernel

theorem box27768_15_gram77_run : box27768_15_gram76_left.bind (run row27768Orientation.signs 1 0xa271) = box27768_15_gram77_run0 :=
  box27768_15_gram77_run0_eq

def box27768_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram77_run0 0 0 0 5 (143719492372233) false).map Grid.toRows)
def box27768_15_gram77_left : Option (Grid 12) := box27768_15_gram77_leftRows.map Grid.ofRows
theorem box27768_15_gram77_left_eq : splitChild? row27768Orientation.signs box27768_15_gram77_run0 0 0 0 5 (143719492372233) false = box27768_15_gram77_left := by decide +kernel

def box27768_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram77_run0 0 0 0 5 (143719492372233) true).map Grid.toRows)
def box27768_15_gram77_right : Option (Grid 12) := box27768_15_gram77_rightRows.map Grid.ofRows
theorem box27768_15_gram77_right_eq : splitChild? row27768Orientation.signs box27768_15_gram77_run0 0 0 0 5 (143719492372233) true = box27768_15_gram77_right := by decide +kernel

def box27768_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram77_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250))).map Grid.toRows)
def box27768_15_gram78_run0 : Option (Grid 12) := box27768_15_gram78_run0Rows.map Grid.ofRows
theorem box27768_15_gram78_run0_eq : (box27768_15_gram77_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250)) = box27768_15_gram78_run0 := by decide +kernel

theorem box27768_15_gram78_run : box27768_15_gram77_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250) = box27768_15_gram78_run0 :=
  box27768_15_gram78_run0_eq

def box27768_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram78_run0 0 0 1 2 (45722174324694) false).map Grid.toRows)
def box27768_15_gram78_left : Option (Grid 12) := box27768_15_gram78_leftRows.map Grid.ofRows
theorem box27768_15_gram78_left_eq : splitChild? row27768Orientation.signs box27768_15_gram78_run0 0 0 1 2 (45722174324694) false = box27768_15_gram78_left := by decide +kernel

def box27768_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram78_run0 0 0 1 2 (45722174324694) true).map Grid.toRows)
def box27768_15_gram78_right : Option (Grid 12) := box27768_15_gram78_rightRows.map Grid.ofRows
theorem box27768_15_gram78_right_eq : splitChild? row27768Orientation.signs box27768_15_gram78_run0 0 0 1 2 (45722174324694) true = box27768_15_gram78_right := by decide +kernel

def box27768_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram78_left.bind (run row27768Orientation.signs 6 0xa021a08373a2a271a3213210))).map Grid.toRows)
def box27768_15_gram79_run0 : Option (Grid 12) := box27768_15_gram79_run0Rows.map Grid.ofRows
theorem box27768_15_gram79_run0_eq : (box27768_15_gram78_left.bind (run row27768Orientation.signs 6 0xa021a08373a2a271a3213210)) = box27768_15_gram79_run0 := by decide +kernel

theorem box27768_15_gram79_run : box27768_15_gram78_left.bind (run row27768Orientation.signs 6 0xa021a08373a2a271a3213210) = box27768_15_gram79_run0 :=
  box27768_15_gram79_run0_eq

def box27768_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram79_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
def box27768_15_gram79_left : Option (Grid 12) := box27768_15_gram79_leftRows.map Grid.ofRows
theorem box27768_15_gram79_left_eq : splitChild? row27768Orientation.signs box27768_15_gram79_run0 0 0 0 5 (132722931492699) false = box27768_15_gram79_left := by decide +kernel

def box27768_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram79_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
def box27768_15_gram79_right : Option (Grid 12) := box27768_15_gram79_rightRows.map Grid.ofRows
theorem box27768_15_gram79_right_eq : splitChild? row27768Orientation.signs box27768_15_gram79_run0 0 0 0 5 (132722931492699) true = box27768_15_gram79_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
