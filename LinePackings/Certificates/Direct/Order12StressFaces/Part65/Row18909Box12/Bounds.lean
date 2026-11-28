module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box18909_12_start : Option (Grid 12) := box18909_12_startRows.map Grid.ofRows
theorem box18909_12_start_eq : (some (angleStart row18909Pattern row18909Cuts (208221114021707, 208590549928640))) = box18909_12_start := by decide +kernel

def box18909_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_start.bind (run row18909Orientation.signs 24 0x21532130321021532130321021532130321021532130321021532130321021532130321021539571a471438021303210))).map Grid.toRows)
def box18909_12_gram0_run0 : Option (Grid 12) := box18909_12_gram0_run0Rows.map Grid.ofRows
theorem box18909_12_gram0_run0_eq : (box18909_12_start.bind (run row18909Orientation.signs 24 0x21532130321021532130321021532130321021532130321021532130321021532130321021539571a471438021303210)) = box18909_12_gram0_run0 := by decide +kernel

theorem box18909_12_gram0_run : box18909_12_start.bind (run row18909Orientation.signs 24 0x21532130321021532130321021532130321021532130321021532130321021532130321021539571a471438021303210) = box18909_12_gram0_run0 :=
  box18909_12_gram0_run0_eq

def box18909_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram0_run0 0 0 5 9 (68255061601863) false).map Grid.toRows)
def box18909_12_gram0_left : Option (Grid 12) := box18909_12_gram0_leftRows.map Grid.ofRows
theorem box18909_12_gram0_left_eq : splitChild? row18909Orientation.signs box18909_12_gram0_run0 0 0 5 9 (68255061601863) false = box18909_12_gram0_left := by decide +kernel

def box18909_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram0_run0 0 0 5 9 (68255061601863) true).map Grid.toRows)
def box18909_12_gram0_right : Option (Grid 12) := box18909_12_gram0_rightRows.map Grid.ofRows
theorem box18909_12_gram0_right_eq : splitChild? row18909Orientation.signs box18909_12_gram0_run0 0 0 5 9 (68255061601863) true = box18909_12_gram0_right := by decide +kernel

def box18909_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230))).map Grid.toRows)
def box18909_12_gram1_run0 : Option (Grid 12) := box18909_12_gram1_run0Rows.map Grid.ofRows
theorem box18909_12_gram1_run0_eq : (box18909_12_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230)) = box18909_12_gram1_run0 := by decide +kernel

theorem box18909_12_gram1_run : box18909_12_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230) = box18909_12_gram1_run0 :=
  box18909_12_gram1_run0_eq

def box18909_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram1_run0 0 0 3 9 (-101443819468446) false).map Grid.toRows)
def box18909_12_gram1_left : Option (Grid 12) := box18909_12_gram1_leftRows.map Grid.ofRows
theorem box18909_12_gram1_left_eq : splitChild? row18909Orientation.signs box18909_12_gram1_run0 0 0 3 9 (-101443819468446) false = box18909_12_gram1_left := by decide +kernel

def box18909_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram1_run0 0 0 3 9 (-101443819468446) true).map Grid.toRows)
def box18909_12_gram1_right : Option (Grid 12) := box18909_12_gram1_rightRows.map Grid.ofRows
theorem box18909_12_gram1_right_eq : splitChild? row18909Orientation.signs box18909_12_gram1_run0 0 0 3 9 (-101443819468446) true = box18909_12_gram1_right := by decide +kernel

theorem box18909_12_gram23_run : box18909_12_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram1_right

def box18909_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram1_right 0 0 5 9 (-1165444926183) false).map Grid.toRows)
def box18909_12_gram23_left : Option (Grid 12) := box18909_12_gram23_leftRows.map Grid.ofRows
theorem box18909_12_gram23_left_eq : splitChild? row18909Orientation.signs box18909_12_gram1_right 0 0 5 9 (-1165444926183) false = box18909_12_gram23_left := by decide +kernel

def box18909_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram1_right 0 0 5 9 (-1165444926183) true).map Grid.toRows)
def box18909_12_gram23_right : Option (Grid 12) := box18909_12_gram23_rightRows.map Grid.ofRows
theorem box18909_12_gram23_right_eq : splitChild? row18909Orientation.signs box18909_12_gram1_right 0 0 5 9 (-1165444926183) true = box18909_12_gram23_right := by decide +kernel

theorem box18909_12_gram47_run : box18909_12_gram23_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram23_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram23_right

def box18909_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram23_right 0 0 1 9 (85071635195879) false).map Grid.toRows)
def box18909_12_gram47_left : Option (Grid 12) := box18909_12_gram47_leftRows.map Grid.ofRows
theorem box18909_12_gram47_left_eq : splitChild? row18909Orientation.signs box18909_12_gram23_right 0 0 1 9 (85071635195879) false = box18909_12_gram47_left := by decide +kernel

def box18909_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram23_right 0 0 1 9 (85071635195879) true).map Grid.toRows)
def box18909_12_gram47_right : Option (Grid 12) := box18909_12_gram47_rightRows.map Grid.ofRows
theorem box18909_12_gram47_right_eq : splitChild? row18909Orientation.signs box18909_12_gram23_right 0 0 1 9 (85071635195879) true = box18909_12_gram47_right := by decide +kernel

theorem box18909_12_gram48_run : box18909_12_gram47_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram47_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram47_left

def box18909_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram47_left 0 0 3 9 (-64015990476452) false).map Grid.toRows)
def box18909_12_gram48_left : Option (Grid 12) := box18909_12_gram48_leftRows.map Grid.ofRows
theorem box18909_12_gram48_left_eq : splitChild? row18909Orientation.signs box18909_12_gram47_left 0 0 3 9 (-64015990476452) false = box18909_12_gram48_left := by decide +kernel

def box18909_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram47_left 0 0 3 9 (-64015990476452) true).map Grid.toRows)
def box18909_12_gram48_right : Option (Grid 12) := box18909_12_gram48_rightRows.map Grid.ofRows
theorem box18909_12_gram48_right_eq : splitChild? row18909Orientation.signs box18909_12_gram47_left 0 0 3 9 (-64015990476452) true = box18909_12_gram48_right := by decide +kernel

def box18909_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram48_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_12_gram49_run0 : Option (Grid 12) := box18909_12_gram49_run0Rows.map Grid.ofRows
theorem box18909_12_gram49_run0_eq : (box18909_12_gram48_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_12_gram49_run0 := by decide +kernel

theorem box18909_12_gram49_run : box18909_12_gram48_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_12_gram49_run0 :=
  box18909_12_gram49_run0_eq

def box18909_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_run0 0 0 5 9 (33544808337840) false).map Grid.toRows)
def box18909_12_gram49_left : Option (Grid 12) := box18909_12_gram49_leftRows.map Grid.ofRows
theorem box18909_12_gram49_left_eq : splitChild? row18909Orientation.signs box18909_12_gram49_run0 0 0 5 9 (33544808337840) false = box18909_12_gram49_left := by decide +kernel

def box18909_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_run0 0 0 5 9 (33544808337840) true).map Grid.toRows)
def box18909_12_gram49_right : Option (Grid 12) := box18909_12_gram49_rightRows.map Grid.ofRows
theorem box18909_12_gram49_right_eq : splitChild? row18909Orientation.signs box18909_12_gram49_run0 0 0 5 9 (33544808337840) true = box18909_12_gram49_right := by decide +kernel

theorem box18909_12_gram92_run : box18909_12_gram48_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram48_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram48_right

def box18909_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram48_right 0 0 5 9 (33544808337840) false).map Grid.toRows)
def box18909_12_gram92_left : Option (Grid 12) := box18909_12_gram92_leftRows.map Grid.ofRows
theorem box18909_12_gram92_left_eq : splitChild? row18909Orientation.signs box18909_12_gram48_right 0 0 5 9 (33544808337840) false = box18909_12_gram92_left := by decide +kernel

def box18909_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram48_right 0 0 5 9 (33544808337840) true).map Grid.toRows)
def box18909_12_gram92_right : Option (Grid 12) := box18909_12_gram92_rightRows.map Grid.ofRows
theorem box18909_12_gram92_right_eq : splitChild? row18909Orientation.signs box18909_12_gram48_right 0 0 5 9 (33544808337840) true = box18909_12_gram92_right := by decide +kernel

def box18909_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram0_right.bind (run row18909Orientation.signs 20 0x42103210215360525021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_12_gram150_run0 : Option (Grid 12) := box18909_12_gram150_run0Rows.map Grid.ofRows
theorem box18909_12_gram150_run0_eq : (box18909_12_gram0_right.bind (run row18909Orientation.signs 20 0x42103210215360525021823021303210215321303210215321303210215321303210215321303210)) = box18909_12_gram150_run0 := by decide +kernel

theorem box18909_12_gram150_run : box18909_12_gram0_right.bind (run row18909Orientation.signs 20 0x42103210215360525021823021303210215321303210215321303210215321303210215321303210) = box18909_12_gram150_run0 :=
  box18909_12_gram150_run0_eq

def box18909_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram150_run0 0 0 3 9 (-117589355706549) false).map Grid.toRows)
def box18909_12_gram150_left : Option (Grid 12) := box18909_12_gram150_leftRows.map Grid.ofRows
theorem box18909_12_gram150_left_eq : splitChild? row18909Orientation.signs box18909_12_gram150_run0 0 0 3 9 (-117589355706549) false = box18909_12_gram150_left := by decide +kernel

def box18909_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram150_run0 0 0 3 9 (-117589355706549) true).map Grid.toRows)
def box18909_12_gram150_right : Option (Grid 12) := box18909_12_gram150_rightRows.map Grid.ofRows
theorem box18909_12_gram150_right_eq : splitChild? row18909Orientation.signs box18909_12_gram150_run0 0 0 3 9 (-117589355706549) true = box18909_12_gram150_right := by decide +kernel

theorem box18909_12_gram180_run : box18909_12_gram150_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram150_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram150_right

def box18909_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram150_right 0 0 5 9 (132262424195319) false).map Grid.toRows)
def box18909_12_gram180_left : Option (Grid 12) := box18909_12_gram180_leftRows.map Grid.ofRows
theorem box18909_12_gram180_left_eq : splitChild? row18909Orientation.signs box18909_12_gram150_right 0 0 5 9 (132262424195319) false = box18909_12_gram180_left := by decide +kernel

def box18909_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram150_right 0 0 5 9 (132262424195319) true).map Grid.toRows)
def box18909_12_gram180_right : Option (Grid 12) := box18909_12_gram180_rightRows.map Grid.ofRows
theorem box18909_12_gram180_right_eq : splitChild? row18909Orientation.signs box18909_12_gram150_right 0 0 5 9 (132262424195319) true = box18909_12_gram180_right := by decide +kernel

theorem box18909_12_gram181_run : box18909_12_gram180_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram180_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram180_left

def box18909_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram180_left 0 0 1 9 (85071635195879) false).map Grid.toRows)
def box18909_12_gram181_left : Option (Grid 12) := box18909_12_gram181_leftRows.map Grid.ofRows
theorem box18909_12_gram181_left_eq : splitChild? row18909Orientation.signs box18909_12_gram180_left 0 0 1 9 (85071635195879) false = box18909_12_gram181_left := by decide +kernel

def box18909_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram180_left 0 0 1 9 (85071635195879) true).map Grid.toRows)
def box18909_12_gram181_right : Option (Grid 12) := box18909_12_gram181_rightRows.map Grid.ofRows
theorem box18909_12_gram181_right_eq : splitChild? row18909Orientation.signs box18909_12_gram180_left 0 0 1 9 (85071635195879) true = box18909_12_gram181_right := by decide +kernel

theorem box18909_12_gram182_run : box18909_12_gram181_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram181_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram181_left

def box18909_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram181_left 0 0 3 9 (-72088758595504) false).map Grid.toRows)
def box18909_12_gram182_left : Option (Grid 12) := box18909_12_gram182_leftRows.map Grid.ofRows
theorem box18909_12_gram182_left_eq : splitChild? row18909Orientation.signs box18909_12_gram181_left 0 0 3 9 (-72088758595504) false = box18909_12_gram182_left := by decide +kernel

def box18909_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram181_left 0 0 3 9 (-72088758595504) true).map Grid.toRows)
def box18909_12_gram182_right : Option (Grid 12) := box18909_12_gram182_rightRows.map Grid.ofRows
theorem box18909_12_gram182_right_eq : splitChild? row18909Orientation.signs box18909_12_gram181_left 0 0 3 9 (-72088758595504) true = box18909_12_gram182_right := by decide +kernel

theorem box18909_12_gram183_run : box18909_12_gram182_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram182_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram182_left

def box18909_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram182_left 0 0 5 9 (100258742898591) false).map Grid.toRows)
def box18909_12_gram183_left : Option (Grid 12) := box18909_12_gram183_leftRows.map Grid.ofRows
theorem box18909_12_gram183_left_eq : splitChild? row18909Orientation.signs box18909_12_gram182_left 0 0 5 9 (100258742898591) false = box18909_12_gram183_left := by decide +kernel

def box18909_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram182_left 0 0 5 9 (100258742898591) true).map Grid.toRows)
def box18909_12_gram183_right : Option (Grid 12) := box18909_12_gram183_rightRows.map Grid.ofRows
theorem box18909_12_gram183_right_eq : splitChild? row18909Orientation.signs box18909_12_gram182_left 0 0 5 9 (100258742898591) true = box18909_12_gram183_right := by decide +kernel

def box18909_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram181_right.bind (run row18909Orientation.signs 4 0x917474919174a971))).map Grid.toRows)
def box18909_12_gram247_run0 : Option (Grid 12) := box18909_12_gram247_run0Rows.map Grid.ofRows
theorem box18909_12_gram247_run0_eq : (box18909_12_gram181_right.bind (run row18909Orientation.signs 4 0x917474919174a971)) = box18909_12_gram247_run0 := by decide +kernel

theorem box18909_12_gram247_run : box18909_12_gram181_right.bind (run row18909Orientation.signs 4 0x917474919174a971) = box18909_12_gram247_run0 :=
  box18909_12_gram247_run0_eq

def box18909_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
def box18909_12_gram247_left : Option (Grid 12) := box18909_12_gram247_leftRows.map Grid.ofRows
theorem box18909_12_gram247_left_eq : splitChild? row18909Orientation.signs box18909_12_gram247_run0 0 0 3 9 (-72088758595504) false = box18909_12_gram247_left := by decide +kernel

def box18909_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
def box18909_12_gram247_right : Option (Grid 12) := box18909_12_gram247_rightRows.map Grid.ofRows
theorem box18909_12_gram247_right_eq : splitChild? row18909Orientation.signs box18909_12_gram247_run0 0 0 3 9 (-72088758595504) true = box18909_12_gram247_right := by decide +kernel

theorem box18909_12_gram267_run : box18909_12_gram247_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram247_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram247_right

def box18909_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_right 0 0 5 9 (100258742898591) false).map Grid.toRows)
def box18909_12_gram267_left : Option (Grid 12) := box18909_12_gram267_leftRows.map Grid.ofRows
theorem box18909_12_gram267_left_eq : splitChild? row18909Orientation.signs box18909_12_gram247_right 0 0 5 9 (100258742898591) false = box18909_12_gram267_left := by decide +kernel

def box18909_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram247_right 0 0 5 9 (100258742898591) true).map Grid.toRows)
def box18909_12_gram267_right : Option (Grid 12) := box18909_12_gram267_rightRows.map Grid.ofRows
theorem box18909_12_gram267_right_eq : splitChild? row18909Orientation.signs box18909_12_gram247_right 0 0 5 9 (100258742898591) true = box18909_12_gram267_right := by decide +kernel

theorem box18909_12_gram285_run : box18909_12_gram267_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram267_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram267_right

def box18909_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram267_right 0 0 1 9 (111603389561265) false).map Grid.toRows)
def box18909_12_gram285_left : Option (Grid 12) := box18909_12_gram285_leftRows.map Grid.ofRows
theorem box18909_12_gram285_left_eq : splitChild? row18909Orientation.signs box18909_12_gram267_right 0 0 1 9 (111603389561265) false = box18909_12_gram285_left := by decide +kernel

def box18909_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram267_right 0 0 1 9 (111603389561265) true).map Grid.toRows)
def box18909_12_gram285_right : Option (Grid 12) := box18909_12_gram285_rightRows.map Grid.ofRows
theorem box18909_12_gram285_right_eq : splitChild? row18909Orientation.signs box18909_12_gram267_right 0 0 1 9 (111603389561265) true = box18909_12_gram285_right := by decide +kernel

theorem box18909_12_gram308_run : box18909_12_gram180_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram180_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram180_right

def box18909_12_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram180_right 0 0 1 9 (85071635195879) false).map Grid.toRows)
def box18909_12_gram308_left : Option (Grid 12) := box18909_12_gram308_leftRows.map Grid.ofRows
theorem box18909_12_gram308_left_eq : splitChild? row18909Orientation.signs box18909_12_gram180_right 0 0 1 9 (85071635195879) false = box18909_12_gram308_left := by decide +kernel

def box18909_12_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram180_right 0 0 1 9 (85071635195879) true).map Grid.toRows)
def box18909_12_gram308_right : Option (Grid 12) := box18909_12_gram308_rightRows.map Grid.ofRows
theorem box18909_12_gram308_right_eq : splitChild? row18909Orientation.signs box18909_12_gram180_right 0 0 1 9 (85071635195879) true = box18909_12_gram308_right := by decide +kernel

def box18909_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram308_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971))).map Grid.toRows)
def box18909_12_gram320_run0 : Option (Grid 12) := box18909_12_gram320_run0Rows.map Grid.ofRows
theorem box18909_12_gram320_run0_eq : (box18909_12_gram308_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971)) = box18909_12_gram320_run0 := by decide +kernel

theorem box18909_12_gram320_run : box18909_12_gram308_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971) = box18909_12_gram320_run0 :=
  box18909_12_gram320_run0_eq

def box18909_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram320_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
def box18909_12_gram320_left : Option (Grid 12) := box18909_12_gram320_leftRows.map Grid.ofRows
theorem box18909_12_gram320_left_eq : splitChild? row18909Orientation.signs box18909_12_gram320_run0 0 0 3 9 (-72088758595504) false = box18909_12_gram320_left := by decide +kernel

def box18909_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram320_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
def box18909_12_gram320_right : Option (Grid 12) := box18909_12_gram320_rightRows.map Grid.ofRows
theorem box18909_12_gram320_right_eq : splitChild? row18909Orientation.signs box18909_12_gram320_run0 0 0 3 9 (-72088758595504) true = box18909_12_gram320_right := by decide +kernel

def box18909_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram320_right.bind (run row18909Orientation.signs 3 0x659292539532))).map Grid.toRows)
def box18909_12_gram334_run0 : Option (Grid 12) := box18909_12_gram334_run0Rows.map Grid.ofRows
theorem box18909_12_gram334_run0_eq : (box18909_12_gram320_right.bind (run row18909Orientation.signs 3 0x659292539532)) = box18909_12_gram334_run0 := by decide +kernel

theorem box18909_12_gram334_run : box18909_12_gram320_right.bind (run row18909Orientation.signs 3 0x659292539532) = box18909_12_gram334_run0 :=
  box18909_12_gram334_run0_eq

def box18909_12_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram334_run0 0 0 5 9 (161530842616594) false).map Grid.toRows)
def box18909_12_gram334_left : Option (Grid 12) := box18909_12_gram334_leftRows.map Grid.ofRows
theorem box18909_12_gram334_left_eq : splitChild? row18909Orientation.signs box18909_12_gram334_run0 0 0 5 9 (161530842616594) false = box18909_12_gram334_left := by decide +kernel

def box18909_12_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram334_run0 0 0 5 9 (161530842616594) true).map Grid.toRows)
def box18909_12_gram334_right : Option (Grid 12) := box18909_12_gram334_rightRows.map Grid.ofRows
theorem box18909_12_gram334_right_eq : splitChild? row18909Orientation.signs box18909_12_gram334_run0 0 0 5 9 (161530842616594) true = box18909_12_gram334_right := by decide +kernel

def box18909_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram334_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
def box18909_12_gram335_run0 : Option (Grid 12) := box18909_12_gram335_run0Rows.map Grid.ofRows
theorem box18909_12_gram335_run0_eq : (box18909_12_gram334_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_12_gram335_run0 := by decide +kernel

theorem box18909_12_gram335_run : box18909_12_gram334_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_12_gram335_run0 :=
  box18909_12_gram335_run0_eq

def box18909_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram335_run0 0 0 1 9 (111603389561265) false).map Grid.toRows)
def box18909_12_gram335_left : Option (Grid 12) := box18909_12_gram335_leftRows.map Grid.ofRows
theorem box18909_12_gram335_left_eq : splitChild? row18909Orientation.signs box18909_12_gram335_run0 0 0 1 9 (111603389561265) false = box18909_12_gram335_left := by decide +kernel

def box18909_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram335_run0 0 0 1 9 (111603389561265) true).map Grid.toRows)
def box18909_12_gram335_right : Option (Grid 12) := box18909_12_gram335_rightRows.map Grid.ofRows
theorem box18909_12_gram335_right_eq : splitChild? row18909Orientation.signs box18909_12_gram335_run0 0 0 1 9 (111603389561265) true = box18909_12_gram335_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
