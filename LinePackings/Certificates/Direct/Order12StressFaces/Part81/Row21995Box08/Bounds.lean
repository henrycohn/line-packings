module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box21995_8_start : Option (Grid 12) := box21995_8_startRows.map Grid.ofRows
theorem box21995_8_start_eq : (some (angleStart row21995Pattern row21995Cuts (206743370393976, 207112806300908))) = box21995_8_start := by decide +kernel

def box21995_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_start.bind (run row21995Orientation.signs 16 0x7185715221303210215321303210215380515021213032102153946021303210))).map Grid.toRows)
def box21995_8_gram0_run0 : Option (Grid 12) := box21995_8_gram0_run0Rows.map Grid.ofRows
theorem box21995_8_gram0_run0_eq : (box21995_8_start.bind (run row21995Orientation.signs 16 0x7185715221303210215321303210215380515021213032102153946021303210)) = box21995_8_gram0_run0 := by decide +kernel

theorem box21995_8_gram0_run : box21995_8_start.bind (run row21995Orientation.signs 16 0x7185715221303210215321303210215380515021213032102153946021303210) = box21995_8_gram0_run0 :=
  box21995_8_gram0_run0_eq

def box21995_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram0_run0 0 0 1 11 (114671920349500) false).map Grid.toRows)
def box21995_8_gram0_left : Option (Grid 12) := box21995_8_gram0_leftRows.map Grid.ofRows
theorem box21995_8_gram0_left_eq : splitChild? row21995Orientation.signs box21995_8_gram0_run0 0 0 1 11 (114671920349500) false = box21995_8_gram0_left := by decide +kernel

def box21995_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram0_run0 0 0 1 11 (114671920349500) true).map Grid.toRows)
def box21995_8_gram0_right : Option (Grid 12) := box21995_8_gram0_rightRows.map Grid.ofRows
theorem box21995_8_gram0_right_eq : splitChild? row21995Orientation.signs box21995_8_gram0_run0 0 0 1 11 (114671920349500) true = box21995_8_gram0_right := by decide +kernel

def box21995_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210))).map Grid.toRows)
def box21995_8_gram1_run0 : Option (Grid 12) := box21995_8_gram1_run0Rows.map Grid.ofRows
theorem box21995_8_gram1_run0_eq : (box21995_8_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210)) = box21995_8_gram1_run0 := by decide +kernel

theorem box21995_8_gram1_run : box21995_8_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210) = box21995_8_gram1_run0 :=
  box21995_8_gram1_run0_eq

def box21995_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_run0 0 0 1 11 (68451477373796) false).map Grid.toRows)
def box21995_8_gram1_left : Option (Grid 12) := box21995_8_gram1_leftRows.map Grid.ofRows
theorem box21995_8_gram1_left_eq : splitChild? row21995Orientation.signs box21995_8_gram1_run0 0 0 1 11 (68451477373796) false = box21995_8_gram1_left := by decide +kernel

def box21995_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_run0 0 0 1 11 (68451477373796) true).map Grid.toRows)
def box21995_8_gram1_right : Option (Grid 12) := box21995_8_gram1_rightRows.map Grid.ofRows
theorem box21995_8_gram1_right_eq : splitChild? row21995Orientation.signs box21995_8_gram1_run0 0 0 1 11 (68451477373796) true = box21995_8_gram1_right := by decide +kernel

theorem box21995_8_gram27_run : box21995_8_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram1_right

def box21995_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_right 0 0 0 5 (164112083742768) false).map Grid.toRows)
def box21995_8_gram27_left : Option (Grid 12) := box21995_8_gram27_leftRows.map Grid.ofRows
theorem box21995_8_gram27_left_eq : splitChild? row21995Orientation.signs box21995_8_gram1_right 0 0 0 5 (164112083742768) false = box21995_8_gram27_left := by decide +kernel

def box21995_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram1_right 0 0 0 5 (164112083742768) true).map Grid.toRows)
def box21995_8_gram27_right : Option (Grid 12) := box21995_8_gram27_rightRows.map Grid.ofRows
theorem box21995_8_gram27_right_eq : splitChild? row21995Orientation.signs box21995_8_gram1_right 0 0 0 5 (164112083742768) true = box21995_8_gram27_right := by decide +kernel

theorem box21995_8_gram29_run : box21995_8_gram27_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram27_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram27_right

def box21995_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram27_right 0 0 1 11 (91561698861648) false).map Grid.toRows)
def box21995_8_gram29_left : Option (Grid 12) := box21995_8_gram29_leftRows.map Grid.ofRows
theorem box21995_8_gram29_left_eq : splitChild? row21995Orientation.signs box21995_8_gram27_right 0 0 1 11 (91561698861648) false = box21995_8_gram29_left := by decide +kernel

def box21995_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram27_right 0 0 1 11 (91561698861648) true).map Grid.toRows)
def box21995_8_gram29_right : Option (Grid 12) := box21995_8_gram29_rightRows.map Grid.ofRows
theorem box21995_8_gram29_right_eq : splitChild? row21995Orientation.signs box21995_8_gram27_right 0 0 1 11 (91561698861648) true = box21995_8_gram29_right := by decide +kernel

theorem box21995_8_gram30_run : box21995_8_gram29_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram29_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram29_left

def box21995_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram29_left 0 0 0 5 (185612445021838) false).map Grid.toRows)
def box21995_8_gram30_left : Option (Grid 12) := box21995_8_gram30_leftRows.map Grid.ofRows
theorem box21995_8_gram30_left_eq : splitChild? row21995Orientation.signs box21995_8_gram29_left 0 0 0 5 (185612445021838) false = box21995_8_gram30_left := by decide +kernel

def box21995_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram29_left 0 0 0 5 (185612445021838) true).map Grid.toRows)
def box21995_8_gram30_right : Option (Grid 12) := box21995_8_gram30_rightRows.map Grid.ofRows
theorem box21995_8_gram30_right_eq : splitChild? row21995Orientation.signs box21995_8_gram29_left 0 0 0 5 (185612445021838) true = box21995_8_gram30_right := by decide +kernel

theorem box21995_8_gram77_run : box21995_8_gram29_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram29_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram29_right

def box21995_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram29_right 0 0 0 5 (185612445021838) false).map Grid.toRows)
def box21995_8_gram77_left : Option (Grid 12) := box21995_8_gram77_leftRows.map Grid.ofRows
theorem box21995_8_gram77_left_eq : splitChild? row21995Orientation.signs box21995_8_gram29_right 0 0 0 5 (185612445021838) false = box21995_8_gram77_left := by decide +kernel

def box21995_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram29_right 0 0 0 5 (185612445021838) true).map Grid.toRows)
def box21995_8_gram77_right : Option (Grid 12) := box21995_8_gram77_rightRows.map Grid.ofRows
theorem box21995_8_gram77_right_eq : splitChild? row21995Orientation.signs box21995_8_gram29_right 0 0 0 5 (185612445021838) true = box21995_8_gram77_right := by decide +kernel

theorem box21995_8_gram78_run : box21995_8_gram77_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram77_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram77_left

def box21995_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram77_left 0 0 1 11 (103116809605574) false).map Grid.toRows)
def box21995_8_gram78_left : Option (Grid 12) := box21995_8_gram78_leftRows.map Grid.ofRows
theorem box21995_8_gram78_left_eq : splitChild? row21995Orientation.signs box21995_8_gram77_left 0 0 1 11 (103116809605574) false = box21995_8_gram78_left := by decide +kernel

def box21995_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram77_left 0 0 1 11 (103116809605574) true).map Grid.toRows)
def box21995_8_gram78_right : Option (Grid 12) := box21995_8_gram78_rightRows.map Grid.ofRows
theorem box21995_8_gram78_right_eq : splitChild? row21995Orientation.signs box21995_8_gram77_left 0 0 1 11 (103116809605574) true = box21995_8_gram78_right := by decide +kernel

theorem box21995_8_gram101_run : box21995_8_gram77_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram77_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram77_right

def box21995_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram77_right 0 0 1 11 (103116809605574) false).map Grid.toRows)
def box21995_8_gram101_left : Option (Grid 12) := box21995_8_gram101_leftRows.map Grid.ofRows
theorem box21995_8_gram101_left_eq : splitChild? row21995Orientation.signs box21995_8_gram77_right 0 0 1 11 (103116809605574) false = box21995_8_gram101_left := by decide +kernel

def box21995_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram77_right 0 0 1 11 (103116809605574) true).map Grid.toRows)
def box21995_8_gram101_right : Option (Grid 12) := box21995_8_gram101_rightRows.map Grid.ofRows
theorem box21995_8_gram101_right_eq : splitChild? row21995Orientation.signs box21995_8_gram77_right 0 0 1 11 (103116809605574) true = box21995_8_gram101_right := by decide +kernel

def box21995_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210))).map Grid.toRows)
def box21995_8_gram136_run0 : Option (Grid 12) := box21995_8_gram136_run0Rows.map Grid.ofRows
theorem box21995_8_gram136_run0_eq : (box21995_8_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210)) = box21995_8_gram136_run0 := by decide +kernel

theorem box21995_8_gram136_run : box21995_8_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210) = box21995_8_gram136_run0 :=
  box21995_8_gram136_run0_eq

def box21995_8_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram136_run0 0 0 1 11 (160892363325204) false).map Grid.toRows)
def box21995_8_gram136_left : Option (Grid 12) := box21995_8_gram136_leftRows.map Grid.ofRows
theorem box21995_8_gram136_left_eq : splitChild? row21995Orientation.signs box21995_8_gram136_run0 0 0 1 11 (160892363325204) false = box21995_8_gram136_left := by decide +kernel

def box21995_8_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram136_run0 0 0 1 11 (160892363325204) true).map Grid.toRows)
def box21995_8_gram136_right : Option (Grid 12) := box21995_8_gram136_rightRows.map Grid.ofRows
theorem box21995_8_gram136_right_eq : splitChild? row21995Orientation.signs box21995_8_gram136_run0 0 0 1 11 (160892363325204) true = box21995_8_gram136_right := by decide +kernel

theorem box21995_8_gram137_run : box21995_8_gram136_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram136_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram136_left

def box21995_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram136_left 0 0 0 5 (164112083742768) false).map Grid.toRows)
def box21995_8_gram137_left : Option (Grid 12) := box21995_8_gram137_leftRows.map Grid.ofRows
theorem box21995_8_gram137_left_eq : splitChild? row21995Orientation.signs box21995_8_gram136_left 0 0 0 5 (164112083742768) false = box21995_8_gram137_left := by decide +kernel

def box21995_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram136_left 0 0 0 5 (164112083742768) true).map Grid.toRows)
def box21995_8_gram137_right : Option (Grid 12) := box21995_8_gram137_rightRows.map Grid.ofRows
theorem box21995_8_gram137_right_eq : splitChild? row21995Orientation.signs box21995_8_gram136_left 0 0 0 5 (164112083742768) true = box21995_8_gram137_right := by decide +kernel

theorem box21995_8_gram139_run : box21995_8_gram137_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram137_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram137_right

def box21995_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram137_right 0 0 1 11 (137782141837352) false).map Grid.toRows)
def box21995_8_gram139_left : Option (Grid 12) := box21995_8_gram139_leftRows.map Grid.ofRows
theorem box21995_8_gram139_left_eq : splitChild? row21995Orientation.signs box21995_8_gram137_right 0 0 1 11 (137782141837352) false = box21995_8_gram139_left := by decide +kernel

def box21995_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram137_right 0 0 1 11 (137782141837352) true).map Grid.toRows)
def box21995_8_gram139_right : Option (Grid 12) := box21995_8_gram139_rightRows.map Grid.ofRows
theorem box21995_8_gram139_right_eq : splitChild? row21995Orientation.signs box21995_8_gram137_right 0 0 1 11 (137782141837352) true = box21995_8_gram139_right := by decide +kernel

theorem box21995_8_gram140_run : box21995_8_gram139_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram139_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram139_left

def box21995_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram139_left 0 0 0 5 (185612445021838) false).map Grid.toRows)
def box21995_8_gram140_left : Option (Grid 12) := box21995_8_gram140_leftRows.map Grid.ofRows
theorem box21995_8_gram140_left_eq : splitChild? row21995Orientation.signs box21995_8_gram139_left 0 0 0 5 (185612445021838) false = box21995_8_gram140_left := by decide +kernel

def box21995_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram139_left 0 0 0 5 (185612445021838) true).map Grid.toRows)
def box21995_8_gram140_right : Option (Grid 12) := box21995_8_gram140_rightRows.map Grid.ofRows
theorem box21995_8_gram140_right_eq : splitChild? row21995Orientation.signs box21995_8_gram139_left 0 0 0 5 (185612445021838) true = box21995_8_gram140_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
