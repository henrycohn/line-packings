module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (205635062673177, 205819780626643)))).map Grid.toRows)
def box12112_10_start : Option (Grid 12) := box12112_10_startRows.map Grid.ofRows
theorem box12112_10_start_eq : (some (angleStart row12112Pattern row12112Cuts (205635062673177, 205819780626643))) = box12112_10_start := by decide +kernel

def box12112_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_start.bind (run row12112Orientation.signs 2 0xb3874031))).map Grid.toRows)
def box12112_10_gram0_run0 : Option (Grid 12) := box12112_10_gram0_run0Rows.map Grid.ofRows
theorem box12112_10_gram0_run0_eq : (box12112_10_start.bind (run row12112Orientation.signs 2 0xb3874031)) = box12112_10_gram0_run0 := by decide +kernel

theorem box12112_10_gram0_run : box12112_10_start.bind (run row12112Orientation.signs 2 0xb3874031) = box12112_10_gram0_run0 :=
  box12112_10_gram0_run0_eq

def box12112_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_run0 0 0 3 6 (13472949736186) false).map Grid.toRows)
def box12112_10_gram0_left : Option (Grid 12) := box12112_10_gram0_leftRows.map Grid.ofRows
theorem box12112_10_gram0_left_eq : splitChild? row12112Orientation.signs box12112_10_gram0_run0 0 0 3 6 (13472949736186) false = box12112_10_gram0_left := by decide +kernel

def box12112_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_run0 0 0 3 6 (13472949736186) true).map Grid.toRows)
def box12112_10_gram0_right : Option (Grid 12) := box12112_10_gram0_rightRows.map Grid.ofRows
theorem box12112_10_gram0_right_eq : splitChild? row12112Orientation.signs box12112_10_gram0_run0 0 0 3 6 (13472949736186) true = box12112_10_gram0_right := by decide +kernel

theorem box12112_10_gram1_run : box12112_10_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram0_left

def box12112_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_left 0 0 3 6 (-82700465709042) false).map Grid.toRows)
def box12112_10_gram1_left : Option (Grid 12) := box12112_10_gram1_leftRows.map Grid.ofRows
theorem box12112_10_gram1_left_eq : splitChild? row12112Orientation.signs box12112_10_gram0_left 0 0 3 6 (-82700465709042) false = box12112_10_gram1_left := by decide +kernel

def box12112_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_left 0 0 3 6 (-82700465709042) true).map Grid.toRows)
def box12112_10_gram1_right : Option (Grid 12) := box12112_10_gram1_rightRows.map Grid.ofRows
theorem box12112_10_gram1_right_eq : splitChild? row12112Orientation.signs box12112_10_gram0_left 0 0 3 6 (-82700465709042) true = box12112_10_gram1_right := by decide +kernel

theorem box12112_10_gram59_run : box12112_10_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram1_right

def box12112_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram1_right 0 0 2 8 (-112401667432165) false).map Grid.toRows)
def box12112_10_gram59_left : Option (Grid 12) := box12112_10_gram59_leftRows.map Grid.ofRows
theorem box12112_10_gram59_left_eq : splitChild? row12112Orientation.signs box12112_10_gram1_right 0 0 2 8 (-112401667432165) false = box12112_10_gram59_left := by decide +kernel

def box12112_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram1_right 0 0 2 8 (-112401667432165) true).map Grid.toRows)
def box12112_10_gram59_right : Option (Grid 12) := box12112_10_gram59_rightRows.map Grid.ofRows
theorem box12112_10_gram59_right_eq : splitChild? row12112Orientation.signs box12112_10_gram1_right 0 0 2 8 (-112401667432165) true = box12112_10_gram59_right := by decide +kernel

def box12112_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram59_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_10_gram60_run0 : Option (Grid 12) := box12112_10_gram60_run0Rows.map Grid.ofRows
theorem box12112_10_gram60_run0_eq : (box12112_10_gram59_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_10_gram60_run0 := by decide +kernel

theorem box12112_10_gram60_run : box12112_10_gram59_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_10_gram60_run0 :=
  box12112_10_gram60_run0_eq

def box12112_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram60_run0 0 0 2 3 (77613539801861) false).map Grid.toRows)
def box12112_10_gram60_left : Option (Grid 12) := box12112_10_gram60_leftRows.map Grid.ofRows
theorem box12112_10_gram60_left_eq : splitChild? row12112Orientation.signs box12112_10_gram60_run0 0 0 2 3 (77613539801861) false = box12112_10_gram60_left := by decide +kernel

def box12112_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram60_run0 0 0 2 3 (77613539801861) true).map Grid.toRows)
def box12112_10_gram60_right : Option (Grid 12) := box12112_10_gram60_rightRows.map Grid.ofRows
theorem box12112_10_gram60_right_eq : splitChild? row12112Orientation.signs box12112_10_gram60_run0 0 0 2 3 (77613539801861) true = box12112_10_gram60_right := by decide +kernel

def box12112_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram60_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_10_gram61_run0 : Option (Grid 12) := box12112_10_gram61_run0Rows.map Grid.ofRows
theorem box12112_10_gram61_run0_eq : (box12112_10_gram60_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_10_gram61_run0 := by decide +kernel

theorem box12112_10_gram61_run : box12112_10_gram60_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_10_gram61_run0 :=
  box12112_10_gram61_run0_eq

def box12112_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram61_run0 0 0 3 6 (-34613757986428) false).map Grid.toRows)
def box12112_10_gram61_left : Option (Grid 12) := box12112_10_gram61_leftRows.map Grid.ofRows
theorem box12112_10_gram61_left_eq : splitChild? row12112Orientation.signs box12112_10_gram61_run0 0 0 3 6 (-34613757986428) false = box12112_10_gram61_left := by decide +kernel

def box12112_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram61_run0 0 0 3 6 (-34613757986428) true).map Grid.toRows)
def box12112_10_gram61_right : Option (Grid 12) := box12112_10_gram61_rightRows.map Grid.ofRows
theorem box12112_10_gram61_right_eq : splitChild? row12112Orientation.signs box12112_10_gram61_run0 0 0 3 6 (-34613757986428) true = box12112_10_gram61_right := by decide +kernel

def box12112_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram61_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_10_gram123_run0 : Option (Grid 12) := box12112_10_gram123_run0Rows.map Grid.ofRows
theorem box12112_10_gram123_run0_eq : (box12112_10_gram61_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_10_gram123_run0 := by decide +kernel

theorem box12112_10_gram123_run : box12112_10_gram61_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_10_gram123_run0 :=
  box12112_10_gram123_run0_eq

def box12112_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_run0 0 0 2 8 (-159110724029404) false).map Grid.toRows)
def box12112_10_gram123_left : Option (Grid 12) := box12112_10_gram123_leftRows.map Grid.ofRows
theorem box12112_10_gram123_left_eq : splitChild? row12112Orientation.signs box12112_10_gram123_run0 0 0 2 8 (-159110724029404) false = box12112_10_gram123_left := by decide +kernel

def box12112_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_run0 0 0 2 8 (-159110724029404) true).map Grid.toRows)
def box12112_10_gram123_right : Option (Grid 12) := box12112_10_gram123_rightRows.map Grid.ofRows
theorem box12112_10_gram123_right_eq : splitChild? row12112Orientation.signs box12112_10_gram123_run0 0 0 2 8 (-159110724029404) true = box12112_10_gram123_right := by decide +kernel

theorem box12112_10_gram155_run : box12112_10_gram123_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram123_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram123_right

def box12112_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_right 0 0 2 3 (48298547019773) false).map Grid.toRows)
def box12112_10_gram155_left : Option (Grid 12) := box12112_10_gram155_leftRows.map Grid.ofRows
theorem box12112_10_gram155_left_eq : splitChild? row12112Orientation.signs box12112_10_gram123_right 0 0 2 3 (48298547019773) false = box12112_10_gram155_left := by decide +kernel

def box12112_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_right 0 0 2 3 (48298547019773) true).map Grid.toRows)
def box12112_10_gram155_right : Option (Grid 12) := box12112_10_gram155_rightRows.map Grid.ofRows
theorem box12112_10_gram155_right_eq : splitChild? row12112Orientation.signs box12112_10_gram123_right 0 0 2 3 (48298547019773) true = box12112_10_gram155_right := by decide +kernel

theorem box12112_10_gram223_run : box12112_10_gram59_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram59_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram59_right

def box12112_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram59_right 0 0 2 3 (84673849137638) false).map Grid.toRows)
def box12112_10_gram223_left : Option (Grid 12) := box12112_10_gram223_leftRows.map Grid.ofRows
theorem box12112_10_gram223_left_eq : splitChild? row12112Orientation.signs box12112_10_gram59_right 0 0 2 3 (84673849137638) false = box12112_10_gram223_left := by decide +kernel

def box12112_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram59_right 0 0 2 3 (84673849137638) true).map Grid.toRows)
def box12112_10_gram223_right : Option (Grid 12) := box12112_10_gram223_rightRows.map Grid.ofRows
theorem box12112_10_gram223_right_eq : splitChild? row12112Orientation.signs box12112_10_gram59_right 0 0 2 3 (84673849137638) true = box12112_10_gram223_right := by decide +kernel

def box12112_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram223_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_10_gram224_run0 : Option (Grid 12) := box12112_10_gram224_run0Rows.map Grid.ofRows
theorem box12112_10_gram224_run0_eq : (box12112_10_gram223_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_10_gram224_run0 := by decide +kernel

theorem box12112_10_gram224_run : box12112_10_gram223_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_10_gram224_run0 :=
  box12112_10_gram224_run0_eq

def box12112_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram224_run0 0 0 3 6 (-34613757986428) false).map Grid.toRows)
def box12112_10_gram224_left : Option (Grid 12) := box12112_10_gram224_leftRows.map Grid.ofRows
theorem box12112_10_gram224_left_eq : splitChild? row12112Orientation.signs box12112_10_gram224_run0 0 0 3 6 (-34613757986428) false = box12112_10_gram224_left := by decide +kernel

def box12112_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram224_run0 0 0 3 6 (-34613757986428) true).map Grid.toRows)
def box12112_10_gram224_right : Option (Grid 12) := box12112_10_gram224_rightRows.map Grid.ofRows
theorem box12112_10_gram224_right_eq : splitChild? row12112Orientation.signs box12112_10_gram224_run0 0 0 3 6 (-34613757986428) true = box12112_10_gram224_right := by decide +kernel

theorem box12112_10_gram346_run : box12112_10_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram0_right

def box12112_10_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_right 0 0 3 6 (109646365181414) false).map Grid.toRows)
def box12112_10_gram346_left : Option (Grid 12) := box12112_10_gram346_leftRows.map Grid.ofRows
theorem box12112_10_gram346_left_eq : splitChild? row12112Orientation.signs box12112_10_gram0_right 0 0 3 6 (109646365181414) false = box12112_10_gram346_left := by decide +kernel

def box12112_10_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram0_right 0 0 3 6 (109646365181414) true).map Grid.toRows)
def box12112_10_gram346_right : Option (Grid 12) := box12112_10_gram346_rightRows.map Grid.ofRows
theorem box12112_10_gram346_right_eq : splitChild? row12112Orientation.signs box12112_10_gram0_right 0 0 3 6 (109646365181414) true = box12112_10_gram346_right := by decide +kernel

theorem box12112_10_gram347_run : box12112_10_gram346_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram346_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram346_left

def box12112_10_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram346_left 0 0 2 8 (-112401667432165) false).map Grid.toRows)
def box12112_10_gram347_left : Option (Grid 12) := box12112_10_gram347_leftRows.map Grid.ofRows
theorem box12112_10_gram347_left_eq : splitChild? row12112Orientation.signs box12112_10_gram346_left 0 0 2 8 (-112401667432165) false = box12112_10_gram347_left := by decide +kernel

def box12112_10_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram346_left 0 0 2 8 (-112401667432165) true).map Grid.toRows)
def box12112_10_gram347_right : Option (Grid 12) := box12112_10_gram347_rightRows.map Grid.ofRows
theorem box12112_10_gram347_right_eq : splitChild? row12112Orientation.signs box12112_10_gram346_left 0 0 2 8 (-112401667432165) true = box12112_10_gram347_right := by decide +kernel

def box12112_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram347_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_10_gram348_run0 : Option (Grid 12) := box12112_10_gram348_run0Rows.map Grid.ofRows
theorem box12112_10_gram348_run0_eq : (box12112_10_gram347_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_10_gram348_run0 := by decide +kernel

theorem box12112_10_gram348_run : box12112_10_gram347_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_10_gram348_run0 :=
  box12112_10_gram348_run0_eq

def box12112_10_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram348_run0 0 0 2 3 (77613539801861) false).map Grid.toRows)
def box12112_10_gram348_left : Option (Grid 12) := box12112_10_gram348_leftRows.map Grid.ofRows
theorem box12112_10_gram348_left_eq : splitChild? row12112Orientation.signs box12112_10_gram348_run0 0 0 2 3 (77613539801861) false = box12112_10_gram348_left := by decide +kernel

def box12112_10_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram348_run0 0 0 2 3 (77613539801861) true).map Grid.toRows)
def box12112_10_gram348_right : Option (Grid 12) := box12112_10_gram348_rightRows.map Grid.ofRows
theorem box12112_10_gram348_right_eq : splitChild? row12112Orientation.signs box12112_10_gram348_run0 0 0 2 3 (77613539801861) true = box12112_10_gram348_right := by decide +kernel

theorem box12112_10_gram349_run : box12112_10_gram348_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram348_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram348_left

def box12112_10_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram348_left 0 0 3 6 (61559657458800) false).map Grid.toRows)
def box12112_10_gram349_left : Option (Grid 12) := box12112_10_gram349_leftRows.map Grid.ofRows
theorem box12112_10_gram349_left_eq : splitChild? row12112Orientation.signs box12112_10_gram348_left 0 0 3 6 (61559657458800) false = box12112_10_gram349_left := by decide +kernel

def box12112_10_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram348_left 0 0 3 6 (61559657458800) true).map Grid.toRows)
def box12112_10_gram349_right : Option (Grid 12) := box12112_10_gram349_rightRows.map Grid.ofRows
theorem box12112_10_gram349_right_eq : splitChild? row12112Orientation.signs box12112_10_gram348_left 0 0 3 6 (61559657458800) true = box12112_10_gram349_right := by decide +kernel

def box12112_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram349_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_10_gram350_run0 : Option (Grid 12) := box12112_10_gram350_run0Rows.map Grid.ofRows
theorem box12112_10_gram350_run0_eq : (box12112_10_gram349_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_10_gram350_run0 := by decide +kernel

theorem box12112_10_gram350_run : box12112_10_gram349_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_10_gram350_run0 :=
  box12112_10_gram350_run0_eq

def box12112_10_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram350_run0 0 0 2 8 (-159110724029404) false).map Grid.toRows)
def box12112_10_gram350_left : Option (Grid 12) := box12112_10_gram350_leftRows.map Grid.ofRows
theorem box12112_10_gram350_left_eq : splitChild? row12112Orientation.signs box12112_10_gram350_run0 0 0 2 8 (-159110724029404) false = box12112_10_gram350_left := by decide +kernel

def box12112_10_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram350_run0 0 0 2 8 (-159110724029404) true).map Grid.toRows)
def box12112_10_gram350_right : Option (Grid 12) := box12112_10_gram350_rightRows.map Grid.ofRows
theorem box12112_10_gram350_right_eq : splitChild? row12112Orientation.signs box12112_10_gram350_run0 0 0 2 8 (-159110724029404) true = box12112_10_gram350_right := by decide +kernel

theorem box12112_10_gram374_run : box12112_10_gram350_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram350_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram350_right

def box12112_10_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram350_right 0 0 2 3 (48298547019773) false).map Grid.toRows)
def box12112_10_gram374_left : Option (Grid 12) := box12112_10_gram374_leftRows.map Grid.ofRows
theorem box12112_10_gram374_left_eq : splitChild? row12112Orientation.signs box12112_10_gram350_right 0 0 2 3 (48298547019773) false = box12112_10_gram374_left := by decide +kernel

def box12112_10_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram350_right 0 0 2 3 (48298547019773) true).map Grid.toRows)
def box12112_10_gram374_right : Option (Grid 12) := box12112_10_gram374_rightRows.map Grid.ofRows
theorem box12112_10_gram374_right_eq : splitChild? row12112Orientation.signs box12112_10_gram350_right 0 0 2 3 (48298547019773) true = box12112_10_gram374_right := by decide +kernel

theorem box12112_10_gram489_run : box12112_10_gram347_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram347_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram347_right

def box12112_10_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram347_right 0 0 2 3 (84840976912342) false).map Grid.toRows)
def box12112_10_gram489_left : Option (Grid 12) := box12112_10_gram489_leftRows.map Grid.ofRows
theorem box12112_10_gram489_left_eq : splitChild? row12112Orientation.signs box12112_10_gram347_right 0 0 2 3 (84840976912342) false = box12112_10_gram489_left := by decide +kernel

def box12112_10_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram347_right 0 0 2 3 (84840976912342) true).map Grid.toRows)
def box12112_10_gram489_right : Option (Grid 12) := box12112_10_gram489_rightRows.map Grid.ofRows
theorem box12112_10_gram489_right_eq : splitChild? row12112Orientation.signs box12112_10_gram347_right 0 0 2 3 (84840976912342) true = box12112_10_gram489_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
