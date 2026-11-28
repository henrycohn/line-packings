module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (200665709920282, 201095574986278)))).map Grid.toRows)
def box36653_15_start : Option (Grid 11) := box36653_15_startRows.map Grid.ofRows
theorem box36653_15_start_eq : (some (angleStart row36653Pattern row36653Cuts (200665709920282, 201095574986278))) = box36653_15_start := by decide +kernel

def box36653_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_start.bind (run row36653Orientation.signs 4 0x326074a9603254a1))).map Grid.toRows)
def box36653_15_gram0_run0 : Option (Grid 11) := box36653_15_gram0_run0Rows.map Grid.ofRows
theorem box36653_15_gram0_run0_eq : (box36653_15_start.bind (run row36653Orientation.signs 4 0x326074a9603254a1)) = box36653_15_gram0_run0 := by decide +kernel

theorem box36653_15_gram0_run : box36653_15_start.bind (run row36653Orientation.signs 4 0x326074a9603254a1) = box36653_15_gram0_run0 :=
  box36653_15_gram0_run0_eq

def box36653_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram0_run0 0 0 0 5 (102866451440838) false).map Grid.toRows)
def box36653_15_gram0_left : Option (Grid 11) := box36653_15_gram0_leftRows.map Grid.ofRows
theorem box36653_15_gram0_left_eq : splitChild? row36653Orientation.signs box36653_15_gram0_run0 0 0 0 5 (102866451440838) false = box36653_15_gram0_left := by decide +kernel

def box36653_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram0_run0 0 0 0 5 (102866451440838) true).map Grid.toRows)
def box36653_15_gram0_right : Option (Grid 11) := box36653_15_gram0_rightRows.map Grid.ofRows
theorem box36653_15_gram0_right_eq : splitChild? row36653Orientation.signs box36653_15_gram0_run0 0 0 0 5 (102866451440838) true = box36653_15_gram0_right := by decide +kernel

def box36653_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram0_left.bind (run row36653Orientation.signs 2 0x40515320))).map Grid.toRows)
def box36653_15_gram1_run0 : Option (Grid 11) := box36653_15_gram1_run0Rows.map Grid.ofRows
theorem box36653_15_gram1_run0_eq : (box36653_15_gram0_left.bind (run row36653Orientation.signs 2 0x40515320)) = box36653_15_gram1_run0 := by decide +kernel

theorem box36653_15_gram1_run : box36653_15_gram0_left.bind (run row36653Orientation.signs 2 0x40515320) = box36653_15_gram1_run0 :=
  box36653_15_gram1_run0_eq

def box36653_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_run0 0 0 0 8 (102866451440838) false).map Grid.toRows)
def box36653_15_gram1_left : Option (Grid 11) := box36653_15_gram1_leftRows.map Grid.ofRows
theorem box36653_15_gram1_left_eq : splitChild? row36653Orientation.signs box36653_15_gram1_run0 0 0 0 8 (102866451440838) false = box36653_15_gram1_left := by decide +kernel

def box36653_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_run0 0 0 0 8 (102866451440838) true).map Grid.toRows)
def box36653_15_gram1_right : Option (Grid 11) := box36653_15_gram1_rightRows.map Grid.ofRows
theorem box36653_15_gram1_right_eq : splitChild? row36653Orientation.signs box36653_15_gram1_run0 0 0 0 8 (102866451440838) true = box36653_15_gram1_right := by decide +kernel

theorem box36653_15_gram79_run : box36653_15_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram1_right

def box36653_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_right 0 0 5 8 (-102866451440838) false).map Grid.toRows)
def box36653_15_gram79_left : Option (Grid 11) := box36653_15_gram79_leftRows.map Grid.ofRows
theorem box36653_15_gram79_left_eq : splitChild? row36653Orientation.signs box36653_15_gram1_right 0 0 5 8 (-102866451440838) false = box36653_15_gram79_left := by decide +kernel

def box36653_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_right 0 0 5 8 (-102866451440838) true).map Grid.toRows)
def box36653_15_gram79_right : Option (Grid 11) := box36653_15_gram79_rightRows.map Grid.ofRows
theorem box36653_15_gram79_right_eq : splitChild? row36653Orientation.signs box36653_15_gram1_right 0 0 5 8 (-102866451440838) true = box36653_15_gram79_right := by decide +kernel

def box36653_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_15_gram194_run0 : Option (Grid 11) := box36653_15_gram194_run0Rows.map Grid.ofRows
theorem box36653_15_gram194_run0_eq : (box36653_15_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_15_gram194_run0 := by decide +kernel

theorem box36653_15_gram194_run : box36653_15_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_15_gram194_run0 :=
  box36653_15_gram194_run0_eq

def box36653_15_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_run0 0 0 0 8 (102866451440838) false).map Grid.toRows)
def box36653_15_gram194_left : Option (Grid 11) := box36653_15_gram194_leftRows.map Grid.ofRows
theorem box36653_15_gram194_left_eq : splitChild? row36653Orientation.signs box36653_15_gram194_run0 0 0 0 8 (102866451440838) false = box36653_15_gram194_left := by decide +kernel

def box36653_15_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_run0 0 0 0 8 (102866451440838) true).map Grid.toRows)
def box36653_15_gram194_right : Option (Grid 11) := box36653_15_gram194_rightRows.map Grid.ofRows
theorem box36653_15_gram194_right_eq : splitChild? row36653Orientation.signs box36653_15_gram194_run0 0 0 0 8 (102866451440838) true = box36653_15_gram194_right := by decide +kernel

theorem box36653_15_gram195_run : box36653_15_gram194_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram194_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram194_left

def box36653_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_left 0 0 5 8 (-102866451440838) false).map Grid.toRows)
def box36653_15_gram195_left : Option (Grid 11) := box36653_15_gram195_leftRows.map Grid.ofRows
theorem box36653_15_gram195_left_eq : splitChild? row36653Orientation.signs box36653_15_gram194_left 0 0 5 8 (-102866451440838) false = box36653_15_gram195_left := by decide +kernel

def box36653_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_left 0 0 5 8 (-102866451440838) true).map Grid.toRows)
def box36653_15_gram195_right : Option (Grid 11) := box36653_15_gram195_rightRows.map Grid.ofRows
theorem box36653_15_gram195_right_eq : splitChild? row36653Orientation.signs box36653_15_gram194_left 0 0 5 8 (-102866451440838) true = box36653_15_gram195_right := by decide +kernel

theorem box36653_15_gram196_run : box36653_15_gram195_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram195_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram195_left

def box36653_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram195_left 0 0 0 5 (151981013213558) false).map Grid.toRows)
def box36653_15_gram196_left : Option (Grid 11) := box36653_15_gram196_leftRows.map Grid.ofRows
theorem box36653_15_gram196_left_eq : splitChild? row36653Orientation.signs box36653_15_gram195_left 0 0 0 5 (151981013213558) false = box36653_15_gram196_left := by decide +kernel

def box36653_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram195_left 0 0 0 5 (151981013213558) true).map Grid.toRows)
def box36653_15_gram196_right : Option (Grid 11) := box36653_15_gram196_rightRows.map Grid.ofRows
theorem box36653_15_gram196_right_eq : splitChild? row36653Orientation.signs box36653_15_gram195_left 0 0 0 5 (151981013213558) true = box36653_15_gram196_right := by decide +kernel

theorem box36653_15_gram258_run : box36653_15_gram196_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram196_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram196_right

def box36653_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram196_right 0 0 0 8 (53751889668118) false).map Grid.toRows)
def box36653_15_gram258_left : Option (Grid 11) := box36653_15_gram258_leftRows.map Grid.ofRows
theorem box36653_15_gram258_left_eq : splitChild? row36653Orientation.signs box36653_15_gram196_right 0 0 0 8 (53751889668118) false = box36653_15_gram258_left := by decide +kernel

def box36653_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram196_right 0 0 0 8 (53751889668118) true).map Grid.toRows)
def box36653_15_gram258_right : Option (Grid 11) := box36653_15_gram258_rightRows.map Grid.ofRows
theorem box36653_15_gram258_right_eq : splitChild? row36653Orientation.signs box36653_15_gram196_right 0 0 0 8 (53751889668118) true = box36653_15_gram258_right := by decide +kernel

theorem box36653_15_gram306_run : box36653_15_gram258_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram258_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram258_right

def box36653_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram258_right 0 0 5 8 (-151981013213558) false).map Grid.toRows)
def box36653_15_gram306_left : Option (Grid 11) := box36653_15_gram306_leftRows.map Grid.ofRows
theorem box36653_15_gram306_left_eq : splitChild? row36653Orientation.signs box36653_15_gram258_right 0 0 5 8 (-151981013213558) false = box36653_15_gram306_left := by decide +kernel

def box36653_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram258_right 0 0 5 8 (-151981013213558) true).map Grid.toRows)
def box36653_15_gram306_right : Option (Grid 11) := box36653_15_gram306_rightRows.map Grid.ofRows
theorem box36653_15_gram306_right_eq : splitChild? row36653Orientation.signs box36653_15_gram258_right 0 0 5 8 (-151981013213558) true = box36653_15_gram306_right := by decide +kernel

theorem box36653_15_gram312_run : box36653_15_gram306_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram306_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram306_right

def box36653_15_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram306_right 0 0 0 5 (176538294099918) false).map Grid.toRows)
def box36653_15_gram312_left : Option (Grid 11) := box36653_15_gram312_leftRows.map Grid.ofRows
theorem box36653_15_gram312_left_eq : splitChild? row36653Orientation.signs box36653_15_gram306_right 0 0 0 5 (176538294099918) false = box36653_15_gram312_left := by decide +kernel

def box36653_15_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram306_right 0 0 0 5 (176538294099918) true).map Grid.toRows)
def box36653_15_gram312_right : Option (Grid 11) := box36653_15_gram312_rightRows.map Grid.ofRows
theorem box36653_15_gram312_right_eq : splitChild? row36653Orientation.signs box36653_15_gram306_right 0 0 0 5 (176538294099918) true = box36653_15_gram312_right := by decide +kernel

theorem box36653_15_gram369_run : box36653_15_gram195_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram195_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram195_right

def box36653_15_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram195_right 0 0 0 5 (151981013213558) false).map Grid.toRows)
def box36653_15_gram369_left : Option (Grid 11) := box36653_15_gram369_leftRows.map Grid.ofRows
theorem box36653_15_gram369_left_eq : splitChild? row36653Orientation.signs box36653_15_gram195_right 0 0 0 5 (151981013213558) false = box36653_15_gram369_left := by decide +kernel

def box36653_15_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram195_right 0 0 0 5 (151981013213558) true).map Grid.toRows)
def box36653_15_gram369_right : Option (Grid 11) := box36653_15_gram369_rightRows.map Grid.ofRows
theorem box36653_15_gram369_right_eq : splitChild? row36653Orientation.signs box36653_15_gram195_right 0 0 0 5 (151981013213558) true = box36653_15_gram369_right := by decide +kernel

theorem box36653_15_gram413_run : box36653_15_gram369_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram369_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram369_right

def box36653_15_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram369_right 0 0 0 8 (53751889668118) false).map Grid.toRows)
def box36653_15_gram413_left : Option (Grid 11) := box36653_15_gram413_leftRows.map Grid.ofRows
theorem box36653_15_gram413_left_eq : splitChild? row36653Orientation.signs box36653_15_gram369_right 0 0 0 8 (53751889668118) false = box36653_15_gram413_left := by decide +kernel

def box36653_15_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram369_right 0 0 0 8 (53751889668118) true).map Grid.toRows)
def box36653_15_gram413_right : Option (Grid 11) := box36653_15_gram413_rightRows.map Grid.ofRows
theorem box36653_15_gram413_right_eq : splitChild? row36653Orientation.signs box36653_15_gram369_right 0 0 0 8 (53751889668118) true = box36653_15_gram413_right := by decide +kernel

theorem box36653_15_gram443_run : box36653_15_gram413_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram413_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram413_right

def box36653_15_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram413_right 0 0 5 8 (-53751889668118) false).map Grid.toRows)
def box36653_15_gram443_left : Option (Grid 11) := box36653_15_gram443_leftRows.map Grid.ofRows
theorem box36653_15_gram443_left_eq : splitChild? row36653Orientation.signs box36653_15_gram413_right 0 0 5 8 (-53751889668118) false = box36653_15_gram443_left := by decide +kernel

def box36653_15_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram413_right 0 0 5 8 (-53751889668118) true).map Grid.toRows)
def box36653_15_gram443_right : Option (Grid 11) := box36653_15_gram443_rightRows.map Grid.ofRows
theorem box36653_15_gram443_right_eq : splitChild? row36653Orientation.signs box36653_15_gram413_right 0 0 5 8 (-53751889668118) true = box36653_15_gram443_right := by decide +kernel

theorem box36653_15_gram444_run : box36653_15_gram443_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram443_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram443_left

def box36653_15_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram443_left 0 0 0 5 (176538294099918) false).map Grid.toRows)
def box36653_15_gram444_left : Option (Grid 11) := box36653_15_gram444_leftRows.map Grid.ofRows
theorem box36653_15_gram444_left_eq : splitChild? row36653Orientation.signs box36653_15_gram443_left 0 0 0 5 (176538294099918) false = box36653_15_gram444_left := by decide +kernel

def box36653_15_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram443_left 0 0 0 5 (176538294099918) true).map Grid.toRows)
def box36653_15_gram444_right : Option (Grid 11) := box36653_15_gram444_rightRows.map Grid.ofRows
theorem box36653_15_gram444_right_eq : splitChild? row36653Orientation.signs box36653_15_gram443_left 0 0 0 5 (176538294099918) true = box36653_15_gram444_right := by decide +kernel

theorem box36653_15_gram466_run : box36653_15_gram444_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram444_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram444_right

def box36653_15_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram444_right 0 0 0 8 (78309170554478) false).map Grid.toRows)
def box36653_15_gram466_left : Option (Grid 11) := box36653_15_gram466_leftRows.map Grid.ofRows
theorem box36653_15_gram466_left_eq : splitChild? row36653Orientation.signs box36653_15_gram444_right 0 0 0 8 (78309170554478) false = box36653_15_gram466_left := by decide +kernel

def box36653_15_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram444_right 0 0 0 8 (78309170554478) true).map Grid.toRows)
def box36653_15_gram466_right : Option (Grid 11) := box36653_15_gram466_rightRows.map Grid.ofRows
theorem box36653_15_gram466_right_eq : splitChild? row36653Orientation.signs box36653_15_gram444_right 0 0 0 8 (78309170554478) true = box36653_15_gram466_right := by decide +kernel

theorem box36653_15_gram534_run : box36653_15_gram194_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram194_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram194_right

def box36653_15_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_right 0 0 5 8 (-102866451440838) false).map Grid.toRows)
def box36653_15_gram534_left : Option (Grid 11) := box36653_15_gram534_leftRows.map Grid.ofRows
theorem box36653_15_gram534_left_eq : splitChild? row36653Orientation.signs box36653_15_gram194_right 0 0 5 8 (-102866451440838) false = box36653_15_gram534_left := by decide +kernel

def box36653_15_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram194_right 0 0 5 8 (-102866451440838) true).map Grid.toRows)
def box36653_15_gram534_right : Option (Grid 11) := box36653_15_gram534_rightRows.map Grid.ofRows
theorem box36653_15_gram534_right_eq : splitChild? row36653Orientation.signs box36653_15_gram194_right 0 0 5 8 (-102866451440838) true = box36653_15_gram534_right := by decide +kernel

theorem box36653_15_gram535_run : box36653_15_gram534_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram534_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram534_left

def box36653_15_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram534_left 0 0 0 5 (151981013213558) false).map Grid.toRows)
def box36653_15_gram535_left : Option (Grid 11) := box36653_15_gram535_leftRows.map Grid.ofRows
theorem box36653_15_gram535_left_eq : splitChild? row36653Orientation.signs box36653_15_gram534_left 0 0 0 5 (151981013213558) false = box36653_15_gram535_left := by decide +kernel

def box36653_15_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram534_left 0 0 0 5 (151981013213558) true).map Grid.toRows)
def box36653_15_gram535_right : Option (Grid 11) := box36653_15_gram535_rightRows.map Grid.ofRows
theorem box36653_15_gram535_right_eq : splitChild? row36653Orientation.signs box36653_15_gram534_left 0 0 0 5 (151981013213558) true = box36653_15_gram535_right := by decide +kernel

theorem box36653_15_gram596_run : box36653_15_gram534_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram534_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram534_right

def box36653_15_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram534_right 0 0 0 5 (151981013213558) false).map Grid.toRows)
def box36653_15_gram596_left : Option (Grid 11) := box36653_15_gram596_leftRows.map Grid.ofRows
theorem box36653_15_gram596_left_eq : splitChild? row36653Orientation.signs box36653_15_gram534_right 0 0 0 5 (151981013213558) false = box36653_15_gram596_left := by decide +kernel

def box36653_15_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram534_right 0 0 0 5 (151981013213558) true).map Grid.toRows)
def box36653_15_gram596_right : Option (Grid 11) := box36653_15_gram596_rightRows.map Grid.ofRows
theorem box36653_15_gram596_right_eq : splitChild? row36653Orientation.signs box36653_15_gram534_right 0 0 0 5 (151981013213558) true = box36653_15_gram596_right := by decide +kernel

def box36653_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram596_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
def box36653_15_gram597_run0 : Option (Grid 11) := box36653_15_gram597_run0Rows.map Grid.ofRows
theorem box36653_15_gram597_run0_eq : (box36653_15_gram596_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_15_gram597_run0 := by decide +kernel

theorem box36653_15_gram597_run : box36653_15_gram596_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_15_gram597_run0 :=
  box36653_15_gram597_run0_eq

def box36653_15_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram597_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
def box36653_15_gram597_left : Option (Grid 11) := box36653_15_gram597_leftRows.map Grid.ofRows
theorem box36653_15_gram597_left_eq : splitChild? row36653Orientation.signs box36653_15_gram597_run0 0 0 0 8 (151981013213558) false = box36653_15_gram597_left := by decide +kernel

def box36653_15_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram597_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
def box36653_15_gram597_right : Option (Grid 11) := box36653_15_gram597_rightRows.map Grid.ofRows
theorem box36653_15_gram597_right_eq : splitChild? row36653Orientation.signs box36653_15_gram597_run0 0 0 0 8 (151981013213558) true = box36653_15_gram597_right := by decide +kernel

def box36653_15_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram596_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_15_gram672_run0 : Option (Grid 11) := box36653_15_gram672_run0Rows.map Grid.ofRows
theorem box36653_15_gram672_run0_eq : (box36653_15_gram596_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_15_gram672_run0 := by decide +kernel

theorem box36653_15_gram672_run : box36653_15_gram596_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_15_gram672_run0 :=
  box36653_15_gram672_run0_eq

def box36653_15_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram672_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
def box36653_15_gram672_left : Option (Grid 11) := box36653_15_gram672_leftRows.map Grid.ofRows
theorem box36653_15_gram672_left_eq : splitChild? row36653Orientation.signs box36653_15_gram672_run0 0 0 0 8 (151981013213558) false = box36653_15_gram672_left := by decide +kernel

def box36653_15_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram672_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
def box36653_15_gram672_right : Option (Grid 11) := box36653_15_gram672_rightRows.map Grid.ofRows
theorem box36653_15_gram672_right_eq : splitChild? row36653Orientation.signs box36653_15_gram672_run0 0 0 0 8 (151981013213558) true = box36653_15_gram672_right := by decide +kernel

theorem box36653_15_gram673_run : box36653_15_gram672_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram672_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram672_left

def box36653_15_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram672_left 0 0 5 8 (-53751889668118) false).map Grid.toRows)
def box36653_15_gram673_left : Option (Grid 11) := box36653_15_gram673_leftRows.map Grid.ofRows
theorem box36653_15_gram673_left_eq : splitChild? row36653Orientation.signs box36653_15_gram672_left 0 0 5 8 (-53751889668118) false = box36653_15_gram673_left := by decide +kernel

def box36653_15_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram672_left 0 0 5 8 (-53751889668118) true).map Grid.toRows)
def box36653_15_gram673_right : Option (Grid 11) := box36653_15_gram673_rightRows.map Grid.ofRows
theorem box36653_15_gram673_right_eq : splitChild? row36653Orientation.signs box36653_15_gram672_left 0 0 5 8 (-53751889668118) true = box36653_15_gram673_right := by decide +kernel

theorem box36653_15_gram674_run : box36653_15_gram673_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram673_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram673_left

def box36653_15_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram673_left 0 0 0 5 (176538294099918) false).map Grid.toRows)
def box36653_15_gram674_left : Option (Grid 11) := box36653_15_gram674_leftRows.map Grid.ofRows
theorem box36653_15_gram674_left_eq : splitChild? row36653Orientation.signs box36653_15_gram673_left 0 0 0 5 (176538294099918) false = box36653_15_gram674_left := by decide +kernel

def box36653_15_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram673_left 0 0 0 5 (176538294099918) true).map Grid.toRows)
def box36653_15_gram674_right : Option (Grid 11) := box36653_15_gram674_rightRows.map Grid.ofRows
theorem box36653_15_gram674_right_eq : splitChild? row36653Orientation.signs box36653_15_gram673_left 0 0 0 5 (176538294099918) true = box36653_15_gram674_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
