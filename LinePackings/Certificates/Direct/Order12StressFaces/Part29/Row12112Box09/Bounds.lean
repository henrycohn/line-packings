module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (205450344719711, 205635062673177)))).map Grid.toRows)
def box12112_9_start : Option (Grid 12) := box12112_9_startRows.map Grid.ofRows
theorem box12112_9_start_eq : (some (angleStart row12112Pattern row12112Cuts (205450344719711, 205635062673177))) = box12112_9_start := by decide +kernel

def box12112_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_9_gram0_run0 : Option (Grid 12) := box12112_9_gram0_run0Rows.map Grid.ofRows
theorem box12112_9_gram0_run0_eq : (box12112_9_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_9_gram0_run0 := by decide +kernel

theorem box12112_9_gram0_run : box12112_9_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_9_gram0_run0 :=
  box12112_9_gram0_run0_eq

def box12112_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_run0 0 0 3 6 (13067384456243) false).map Grid.toRows)
def box12112_9_gram0_left : Option (Grid 12) := box12112_9_gram0_leftRows.map Grid.ofRows
theorem box12112_9_gram0_left_eq : splitChild? row12112Orientation.signs box12112_9_gram0_run0 0 0 3 6 (13067384456243) false = box12112_9_gram0_left := by decide +kernel

def box12112_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_run0 0 0 3 6 (13067384456243) true).map Grid.toRows)
def box12112_9_gram0_right : Option (Grid 12) := box12112_9_gram0_rightRows.map Grid.ofRows
theorem box12112_9_gram0_right_eq : splitChild? row12112Orientation.signs box12112_9_gram0_run0 0 0 3 6 (13067384456243) true = box12112_9_gram0_right := by decide +kernel

theorem box12112_9_gram1_run : box12112_9_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram0_left

def box12112_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_left 0 0 3 6 (-83216454652224) false).map Grid.toRows)
def box12112_9_gram1_left : Option (Grid 12) := box12112_9_gram1_leftRows.map Grid.ofRows
theorem box12112_9_gram1_left_eq : splitChild? row12112Orientation.signs box12112_9_gram0_left 0 0 3 6 (-83216454652224) false = box12112_9_gram1_left := by decide +kernel

def box12112_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_left 0 0 3 6 (-83216454652224) true).map Grid.toRows)
def box12112_9_gram1_right : Option (Grid 12) := box12112_9_gram1_rightRows.map Grid.ofRows
theorem box12112_9_gram1_right_eq : splitChild? row12112Orientation.signs box12112_9_gram0_left 0 0 3 6 (-83216454652224) true = box12112_9_gram1_right := by decide +kernel

theorem box12112_9_gram57_run : box12112_9_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram1_right

def box12112_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram1_right 0 0 2 8 (-112039533656831) false).map Grid.toRows)
def box12112_9_gram57_left : Option (Grid 12) := box12112_9_gram57_leftRows.map Grid.ofRows
theorem box12112_9_gram57_left_eq : splitChild? row12112Orientation.signs box12112_9_gram1_right 0 0 2 8 (-112039533656831) false = box12112_9_gram57_left := by decide +kernel

def box12112_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram1_right 0 0 2 8 (-112039533656831) true).map Grid.toRows)
def box12112_9_gram57_right : Option (Grid 12) := box12112_9_gram57_rightRows.map Grid.ofRows
theorem box12112_9_gram57_right_eq : splitChild? row12112Orientation.signs box12112_9_gram1_right 0 0 2 8 (-112039533656831) true = box12112_9_gram57_right := by decide +kernel

def box12112_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram57_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_9_gram58_run0 : Option (Grid 12) := box12112_9_gram58_run0Rows.map Grid.ofRows
theorem box12112_9_gram58_run0_eq : (box12112_9_gram57_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_9_gram58_run0 := by decide +kernel

theorem box12112_9_gram58_run : box12112_9_gram57_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_9_gram58_run0 :=
  box12112_9_gram58_run0_eq

def box12112_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram58_run0 0 0 2 3 (77584860830264) false).map Grid.toRows)
def box12112_9_gram58_left : Option (Grid 12) := box12112_9_gram58_leftRows.map Grid.ofRows
theorem box12112_9_gram58_left_eq : splitChild? row12112Orientation.signs box12112_9_gram58_run0 0 0 2 3 (77584860830264) false = box12112_9_gram58_left := by decide +kernel

def box12112_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram58_run0 0 0 2 3 (77584860830264) true).map Grid.toRows)
def box12112_9_gram58_right : Option (Grid 12) := box12112_9_gram58_rightRows.map Grid.ofRows
theorem box12112_9_gram58_right_eq : splitChild? row12112Orientation.signs box12112_9_gram58_run0 0 0 2 3 (77584860830264) true = box12112_9_gram58_right := by decide +kernel

def box12112_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram58_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_9_gram59_run0 : Option (Grid 12) := box12112_9_gram59_run0Rows.map Grid.ofRows
theorem box12112_9_gram59_run0_eq : (box12112_9_gram58_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_9_gram59_run0 := by decide +kernel

theorem box12112_9_gram59_run : box12112_9_gram58_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_9_gram59_run0 :=
  box12112_9_gram59_run0_eq

def box12112_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram59_run0 0 0 3 6 (-35074535097991) false).map Grid.toRows)
def box12112_9_gram59_left : Option (Grid 12) := box12112_9_gram59_leftRows.map Grid.ofRows
theorem box12112_9_gram59_left_eq : splitChild? row12112Orientation.signs box12112_9_gram59_run0 0 0 3 6 (-35074535097991) false = box12112_9_gram59_left := by decide +kernel

def box12112_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram59_run0 0 0 3 6 (-35074535097991) true).map Grid.toRows)
def box12112_9_gram59_right : Option (Grid 12) := box12112_9_gram59_rightRows.map Grid.ofRows
theorem box12112_9_gram59_right_eq : splitChild? row12112Orientation.signs box12112_9_gram59_run0 0 0 3 6 (-35074535097991) true = box12112_9_gram59_right := by decide +kernel

def box12112_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram59_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_9_gram117_run0 : Option (Grid 12) := box12112_9_gram117_run0Rows.map Grid.ofRows
theorem box12112_9_gram117_run0_eq : (box12112_9_gram59_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_9_gram117_run0 := by decide +kernel

theorem box12112_9_gram117_run : box12112_9_gram59_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_9_gram117_run0 :=
  box12112_9_gram117_run0_eq

def box12112_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_run0 0 0 2 8 (-158837298165004) false).map Grid.toRows)
def box12112_9_gram117_left : Option (Grid 12) := box12112_9_gram117_leftRows.map Grid.ofRows
theorem box12112_9_gram117_left_eq : splitChild? row12112Orientation.signs box12112_9_gram117_run0 0 0 2 8 (-158837298165004) false = box12112_9_gram117_left := by decide +kernel

def box12112_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_run0 0 0 2 8 (-158837298165004) true).map Grid.toRows)
def box12112_9_gram117_right : Option (Grid 12) := box12112_9_gram117_rightRows.map Grid.ofRows
theorem box12112_9_gram117_right_eq : splitChild? row12112Orientation.signs box12112_9_gram117_run0 0 0 2 8 (-158837298165004) true = box12112_9_gram117_right := by decide +kernel

theorem box12112_9_gram151_run : box12112_9_gram117_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram117_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram117_right

def box12112_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_right 0 0 2 3 (48014432735374) false).map Grid.toRows)
def box12112_9_gram151_left : Option (Grid 12) := box12112_9_gram151_leftRows.map Grid.ofRows
theorem box12112_9_gram151_left_eq : splitChild? row12112Orientation.signs box12112_9_gram117_right 0 0 2 3 (48014432735374) false = box12112_9_gram151_left := by decide +kernel

def box12112_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_right 0 0 2 3 (48014432735374) true).map Grid.toRows)
def box12112_9_gram151_right : Option (Grid 12) := box12112_9_gram151_rightRows.map Grid.ofRows
theorem box12112_9_gram151_right_eq : splitChild? row12112Orientation.signs box12112_9_gram117_right 0 0 2 3 (48014432735374) true = box12112_9_gram151_right := by decide +kernel

theorem box12112_9_gram217_run : box12112_9_gram57_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram57_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram57_right

def box12112_9_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram57_right 0 0 2 3 (84269126462533) false).map Grid.toRows)
def box12112_9_gram217_left : Option (Grid 12) := box12112_9_gram217_leftRows.map Grid.ofRows
theorem box12112_9_gram217_left_eq : splitChild? row12112Orientation.signs box12112_9_gram57_right 0 0 2 3 (84269126462533) false = box12112_9_gram217_left := by decide +kernel

def box12112_9_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram57_right 0 0 2 3 (84269126462533) true).map Grid.toRows)
def box12112_9_gram217_right : Option (Grid 12) := box12112_9_gram217_rightRows.map Grid.ofRows
theorem box12112_9_gram217_right_eq : splitChild? row12112Orientation.signs box12112_9_gram57_right 0 0 2 3 (84269126462533) true = box12112_9_gram217_right := by decide +kernel

def box12112_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram217_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_9_gram218_run0 : Option (Grid 12) := box12112_9_gram218_run0Rows.map Grid.ofRows
theorem box12112_9_gram218_run0_eq : (box12112_9_gram217_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_9_gram218_run0 := by decide +kernel

theorem box12112_9_gram218_run : box12112_9_gram217_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_9_gram218_run0 :=
  box12112_9_gram218_run0_eq

def box12112_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram218_run0 0 0 3 6 (-35074535097991) false).map Grid.toRows)
def box12112_9_gram218_left : Option (Grid 12) := box12112_9_gram218_leftRows.map Grid.ofRows
theorem box12112_9_gram218_left_eq : splitChild? row12112Orientation.signs box12112_9_gram218_run0 0 0 3 6 (-35074535097991) false = box12112_9_gram218_left := by decide +kernel

def box12112_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram218_run0 0 0 3 6 (-35074535097991) true).map Grid.toRows)
def box12112_9_gram218_right : Option (Grid 12) := box12112_9_gram218_rightRows.map Grid.ofRows
theorem box12112_9_gram218_right_eq : splitChild? row12112Orientation.signs box12112_9_gram218_run0 0 0 3 6 (-35074535097991) true = box12112_9_gram218_right := by decide +kernel

theorem box12112_9_gram334_run : box12112_9_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram0_right

def box12112_9_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_right 0 0 3 6 (109351223564710) false).map Grid.toRows)
def box12112_9_gram334_left : Option (Grid 12) := box12112_9_gram334_leftRows.map Grid.ofRows
theorem box12112_9_gram334_left_eq : splitChild? row12112Orientation.signs box12112_9_gram0_right 0 0 3 6 (109351223564710) false = box12112_9_gram334_left := by decide +kernel

def box12112_9_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram0_right 0 0 3 6 (109351223564710) true).map Grid.toRows)
def box12112_9_gram334_right : Option (Grid 12) := box12112_9_gram334_rightRows.map Grid.ofRows
theorem box12112_9_gram334_right_eq : splitChild? row12112Orientation.signs box12112_9_gram0_right 0 0 3 6 (109351223564710) true = box12112_9_gram334_right := by decide +kernel

theorem box12112_9_gram335_run : box12112_9_gram334_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram334_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram334_left

def box12112_9_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram334_left 0 0 2 8 (-112039533656831) false).map Grid.toRows)
def box12112_9_gram335_left : Option (Grid 12) := box12112_9_gram335_leftRows.map Grid.ofRows
theorem box12112_9_gram335_left_eq : splitChild? row12112Orientation.signs box12112_9_gram334_left 0 0 2 8 (-112039533656831) false = box12112_9_gram335_left := by decide +kernel

def box12112_9_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram334_left 0 0 2 8 (-112039533656831) true).map Grid.toRows)
def box12112_9_gram335_right : Option (Grid 12) := box12112_9_gram335_rightRows.map Grid.ofRows
theorem box12112_9_gram335_right_eq : splitChild? row12112Orientation.signs box12112_9_gram334_left 0 0 2 8 (-112039533656831) true = box12112_9_gram335_right := by decide +kernel

def box12112_9_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram335_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_9_gram336_run0 : Option (Grid 12) := box12112_9_gram336_run0Rows.map Grid.ofRows
theorem box12112_9_gram336_run0_eq : (box12112_9_gram335_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_9_gram336_run0 := by decide +kernel

theorem box12112_9_gram336_run : box12112_9_gram335_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_9_gram336_run0 :=
  box12112_9_gram336_run0_eq

def box12112_9_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram336_run0 0 0 2 3 (77584860830264) false).map Grid.toRows)
def box12112_9_gram336_left : Option (Grid 12) := box12112_9_gram336_leftRows.map Grid.ofRows
theorem box12112_9_gram336_left_eq : splitChild? row12112Orientation.signs box12112_9_gram336_run0 0 0 2 3 (77584860830264) false = box12112_9_gram336_left := by decide +kernel

def box12112_9_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram336_run0 0 0 2 3 (77584860830264) true).map Grid.toRows)
def box12112_9_gram336_right : Option (Grid 12) := box12112_9_gram336_rightRows.map Grid.ofRows
theorem box12112_9_gram336_right_eq : splitChild? row12112Orientation.signs box12112_9_gram336_run0 0 0 2 3 (77584860830264) true = box12112_9_gram336_right := by decide +kernel

theorem box12112_9_gram337_run : box12112_9_gram336_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram336_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram336_left

def box12112_9_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram336_left 0 0 3 6 (61209304010476) false).map Grid.toRows)
def box12112_9_gram337_left : Option (Grid 12) := box12112_9_gram337_leftRows.map Grid.ofRows
theorem box12112_9_gram337_left_eq : splitChild? row12112Orientation.signs box12112_9_gram336_left 0 0 3 6 (61209304010476) false = box12112_9_gram337_left := by decide +kernel

def box12112_9_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram336_left 0 0 3 6 (61209304010476) true).map Grid.toRows)
def box12112_9_gram337_right : Option (Grid 12) := box12112_9_gram337_rightRows.map Grid.ofRows
theorem box12112_9_gram337_right_eq : splitChild? row12112Orientation.signs box12112_9_gram336_left 0 0 3 6 (61209304010476) true = box12112_9_gram337_right := by decide +kernel

def box12112_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram337_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_9_gram338_run0 : Option (Grid 12) := box12112_9_gram338_run0Rows.map Grid.ofRows
theorem box12112_9_gram338_run0_eq : (box12112_9_gram337_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_9_gram338_run0 := by decide +kernel

theorem box12112_9_gram338_run : box12112_9_gram337_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_9_gram338_run0 :=
  box12112_9_gram338_run0_eq

def box12112_9_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram338_run0 0 0 2 8 (-158837298165004) false).map Grid.toRows)
def box12112_9_gram338_left : Option (Grid 12) := box12112_9_gram338_leftRows.map Grid.ofRows
theorem box12112_9_gram338_left_eq : splitChild? row12112Orientation.signs box12112_9_gram338_run0 0 0 2 8 (-158837298165004) false = box12112_9_gram338_left := by decide +kernel

def box12112_9_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram338_run0 0 0 2 8 (-158837298165004) true).map Grid.toRows)
def box12112_9_gram338_right : Option (Grid 12) := box12112_9_gram338_rightRows.map Grid.ofRows
theorem box12112_9_gram338_right_eq : splitChild? row12112Orientation.signs box12112_9_gram338_run0 0 0 2 8 (-158837298165004) true = box12112_9_gram338_right := by decide +kernel

theorem box12112_9_gram362_run : box12112_9_gram338_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram338_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram338_right

def box12112_9_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram338_right 0 0 2 3 (48014432735374) false).map Grid.toRows)
def box12112_9_gram362_left : Option (Grid 12) := box12112_9_gram362_leftRows.map Grid.ofRows
theorem box12112_9_gram362_left_eq : splitChild? row12112Orientation.signs box12112_9_gram338_right 0 0 2 3 (48014432735374) false = box12112_9_gram362_left := by decide +kernel

def box12112_9_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram338_right 0 0 2 3 (48014432735374) true).map Grid.toRows)
def box12112_9_gram362_right : Option (Grid 12) := box12112_9_gram362_rightRows.map Grid.ofRows
theorem box12112_9_gram362_right_eq : splitChild? row12112Orientation.signs box12112_9_gram338_right 0 0 2 3 (48014432735374) true = box12112_9_gram362_right := by decide +kernel

theorem box12112_9_gram471_run : box12112_9_gram335_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram335_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram335_right

def box12112_9_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram335_right 0 0 2 3 (84436012466180) false).map Grid.toRows)
def box12112_9_gram471_left : Option (Grid 12) := box12112_9_gram471_leftRows.map Grid.ofRows
theorem box12112_9_gram471_left_eq : splitChild? row12112Orientation.signs box12112_9_gram335_right 0 0 2 3 (84436012466180) false = box12112_9_gram471_left := by decide +kernel

def box12112_9_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram335_right 0 0 2 3 (84436012466180) true).map Grid.toRows)
def box12112_9_gram471_right : Option (Grid 12) := box12112_9_gram471_rightRows.map Grid.ofRows
theorem box12112_9_gram471_right_eq : splitChild? row12112Orientation.signs box12112_9_gram335_right 0 0 2 3 (84436012466180) true = box12112_9_gram471_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
