module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12133_15_start : Option (Grid 12) := box12133_15_startRows.map Grid.ofRows
theorem box12133_15_start_eq : (some (angleStart row12133Pattern row12133Cuts (209329421742506, 209698857649439))) = box12133_15_start := by decide +kernel

def box12133_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_start.bind (run row12133Orientation.signs 16 0x6120213032102130321021303210213032102130321084b9a89587b3b083b173))).map Grid.toRows)
def box12133_15_gram0_run0 : Option (Grid 12) := box12133_15_gram0_run0Rows.map Grid.ofRows
theorem box12133_15_gram0_run0_eq : (box12133_15_start.bind (run row12133Orientation.signs 16 0x6120213032102130321021303210213032102130321084b9a89587b3b083b173)) = box12133_15_gram0_run0 := by decide +kernel

theorem box12133_15_gram0_run : box12133_15_start.bind (run row12133Orientation.signs 16 0x6120213032102130321021303210213032102130321084b9a89587b3b083b173) = box12133_15_gram0_run0 :=
  box12133_15_gram0_run0_eq

def box12133_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram0_run0 0 0 1 10 (119787614801520) false).map Grid.toRows)
def box12133_15_gram0_left : Option (Grid 12) := box12133_15_gram0_leftRows.map Grid.ofRows
theorem box12133_15_gram0_left_eq : splitChild? row12133Orientation.signs box12133_15_gram0_run0 0 0 1 10 (119787614801520) false = box12133_15_gram0_left := by decide +kernel

def box12133_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram0_run0 0 0 1 10 (119787614801520) true).map Grid.toRows)
def box12133_15_gram0_right : Option (Grid 12) := box12133_15_gram0_rightRows.map Grid.ofRows
theorem box12133_15_gram0_right_eq : splitChild? row12133Orientation.signs box12133_15_gram0_run0 0 0 1 10 (119787614801520) true = box12133_15_gram0_right := by decide +kernel

theorem box12133_15_gram1_run : box12133_15_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram0_left

def box12133_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram0_left 0 0 1 8 (121726370613165) false).map Grid.toRows)
def box12133_15_gram1_left : Option (Grid 12) := box12133_15_gram1_leftRows.map Grid.ofRows
theorem box12133_15_gram1_left_eq : splitChild? row12133Orientation.signs box12133_15_gram0_left 0 0 1 8 (121726370613165) false = box12133_15_gram1_left := by decide +kernel

def box12133_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram0_left 0 0 1 8 (121726370613165) true).map Grid.toRows)
def box12133_15_gram1_right : Option (Grid 12) := box12133_15_gram1_rightRows.map Grid.ofRows
theorem box12133_15_gram1_right_eq : splitChild? row12133Orientation.signs box12133_15_gram0_left 0 0 1 8 (121726370613165) true = box12133_15_gram1_right := by decide +kernel

theorem box12133_15_gram2_run : box12133_15_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram1_left

def box12133_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram1_left 0 0 4 8 (104701788894059) false).map Grid.toRows)
def box12133_15_gram2_left : Option (Grid 12) := box12133_15_gram2_leftRows.map Grid.ofRows
theorem box12133_15_gram2_left_eq : splitChild? row12133Orientation.signs box12133_15_gram1_left 0 0 4 8 (104701788894059) false = box12133_15_gram2_left := by decide +kernel

def box12133_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram1_left 0 0 4 8 (104701788894059) true).map Grid.toRows)
def box12133_15_gram2_right : Option (Grid 12) := box12133_15_gram2_rightRows.map Grid.ofRows
theorem box12133_15_gram2_right_eq : splitChild? row12133Orientation.signs box12133_15_gram1_left 0 0 4 8 (104701788894059) true = box12133_15_gram2_right := by decide +kernel

def box12133_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_15_gram3_run0 : Option (Grid 12) := box12133_15_gram3_run0Rows.map Grid.ofRows
theorem box12133_15_gram3_run0_eq : (box12133_15_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_15_gram3_run0 := by decide +kernel

theorem box12133_15_gram3_run : box12133_15_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_15_gram3_run0 :=
  box12133_15_gram3_run0_eq

def box12133_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram3_run0 0 0 1 10 (74831993377561) false).map Grid.toRows)
def box12133_15_gram3_left : Option (Grid 12) := box12133_15_gram3_leftRows.map Grid.ofRows
theorem box12133_15_gram3_left_eq : splitChild? row12133Orientation.signs box12133_15_gram3_run0 0 0 1 10 (74831993377561) false = box12133_15_gram3_left := by decide +kernel

def box12133_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram3_run0 0 0 1 10 (74831993377561) true).map Grid.toRows)
def box12133_15_gram3_right : Option (Grid 12) := box12133_15_gram3_rightRows.map Grid.ofRows
theorem box12133_15_gram3_right_eq : splitChild? row12133Orientation.signs box12133_15_gram3_run0 0 0 1 10 (74831993377561) true = box12133_15_gram3_right := by decide +kernel

theorem box12133_15_gram31_run : box12133_15_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram3_right

def box12133_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram3_right 0 0 1 8 (77740127095028) false).map Grid.toRows)
def box12133_15_gram31_left : Option (Grid 12) := box12133_15_gram31_leftRows.map Grid.ofRows
theorem box12133_15_gram31_left_eq : splitChild? row12133Orientation.signs box12133_15_gram3_right 0 0 1 8 (77740127095028) false = box12133_15_gram31_left := by decide +kernel

def box12133_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram3_right 0 0 1 8 (77740127095028) true).map Grid.toRows)
def box12133_15_gram31_right : Option (Grid 12) := box12133_15_gram31_rightRows.map Grid.ofRows
theorem box12133_15_gram31_right_eq : splitChild? row12133Orientation.signs box12133_15_gram3_right 0 0 1 8 (77740127095028) true = box12133_15_gram31_right := by decide +kernel

theorem box12133_15_gram43_run : box12133_15_gram31_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram31_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram31_right

def box12133_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram31_right 0 0 4 8 (67289080423830) false).map Grid.toRows)
def box12133_15_gram43_left : Option (Grid 12) := box12133_15_gram43_leftRows.map Grid.ofRows
theorem box12133_15_gram43_left_eq : splitChild? row12133Orientation.signs box12133_15_gram31_right 0 0 4 8 (67289080423830) false = box12133_15_gram43_left := by decide +kernel

def box12133_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram31_right 0 0 4 8 (67289080423830) true).map Grid.toRows)
def box12133_15_gram43_right : Option (Grid 12) := box12133_15_gram43_rightRows.map Grid.ofRows
theorem box12133_15_gram43_right_eq : splitChild? row12133Orientation.signs box12133_15_gram31_right 0 0 4 8 (67289080423830) true = box12133_15_gram43_right := by decide +kernel

theorem box12133_15_gram89_run : box12133_15_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram1_right

def box12133_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram1_right 0 0 4 8 (104701788894059) false).map Grid.toRows)
def box12133_15_gram89_left : Option (Grid 12) := box12133_15_gram89_leftRows.map Grid.ofRows
theorem box12133_15_gram89_left_eq : splitChild? row12133Orientation.signs box12133_15_gram1_right 0 0 4 8 (104701788894059) false = box12133_15_gram89_left := by decide +kernel

def box12133_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram1_right 0 0 4 8 (104701788894059) true).map Grid.toRows)
def box12133_15_gram89_right : Option (Grid 12) := box12133_15_gram89_rightRows.map Grid.ofRows
theorem box12133_15_gram89_right_eq : splitChild? row12133Orientation.signs box12133_15_gram1_right 0 0 4 8 (104701788894059) true = box12133_15_gram89_right := by decide +kernel

theorem box12133_15_gram90_run : box12133_15_gram89_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram89_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram89_left

def box12133_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram89_left 0 0 1 10 (74831993377561) false).map Grid.toRows)
def box12133_15_gram90_left : Option (Grid 12) := box12133_15_gram90_leftRows.map Grid.ofRows
theorem box12133_15_gram90_left_eq : splitChild? row12133Orientation.signs box12133_15_gram89_left 0 0 1 10 (74831993377561) false = box12133_15_gram90_left := by decide +kernel

def box12133_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram89_left 0 0 1 10 (74831993377561) true).map Grid.toRows)
def box12133_15_gram90_right : Option (Grid 12) := box12133_15_gram90_rightRows.map Grid.ofRows
theorem box12133_15_gram90_right_eq : splitChild? row12133Orientation.signs box12133_15_gram89_left 0 0 1 10 (74831993377561) true = box12133_15_gram90_right := by decide +kernel

theorem box12133_15_gram91_run : box12133_15_gram90_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram90_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram90_left

def box12133_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram90_left 0 0 1 8 (165712614131302) false).map Grid.toRows)
def box12133_15_gram91_left : Option (Grid 12) := box12133_15_gram91_leftRows.map Grid.ofRows
theorem box12133_15_gram91_left_eq : splitChild? row12133Orientation.signs box12133_15_gram90_left 0 0 1 8 (165712614131302) false = box12133_15_gram91_left := by decide +kernel

def box12133_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram90_left 0 0 1 8 (165712614131302) true).map Grid.toRows)
def box12133_15_gram91_right : Option (Grid 12) := box12133_15_gram91_rightRows.map Grid.ofRows
theorem box12133_15_gram91_right_eq : splitChild? row12133Orientation.signs box12133_15_gram90_left 0 0 1 8 (165712614131302) true = box12133_15_gram91_right := by decide +kernel

theorem box12133_15_gram92_run : box12133_15_gram91_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram91_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram91_left

def box12133_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram91_left 0 0 4 8 (67289080423830) false).map Grid.toRows)
def box12133_15_gram92_left : Option (Grid 12) := box12133_15_gram92_leftRows.map Grid.ofRows
theorem box12133_15_gram92_left_eq : splitChild? row12133Orientation.signs box12133_15_gram91_left 0 0 4 8 (67289080423830) false = box12133_15_gram92_left := by decide +kernel

def box12133_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram91_left 0 0 4 8 (67289080423830) true).map Grid.toRows)
def box12133_15_gram92_right : Option (Grid 12) := box12133_15_gram92_rightRows.map Grid.ofRows
theorem box12133_15_gram92_right_eq : splitChild? row12133Orientation.signs box12133_15_gram91_left 0 0 4 8 (67289080423830) true = box12133_15_gram92_right := by decide +kernel

def box12133_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram92_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
def box12133_15_gram93_run0 : Option (Grid 12) := box12133_15_gram93_run0Rows.map Grid.ofRows
theorem box12133_15_gram93_run0_eq : (box12133_15_gram92_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_15_gram93_run0 := by decide +kernel

theorem box12133_15_gram93_run : box12133_15_gram92_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_15_gram93_run0 :=
  box12133_15_gram93_run0_eq

def box12133_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram93_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
def box12133_15_gram93_left : Option (Grid 12) := box12133_15_gram93_leftRows.map Grid.ofRows
theorem box12133_15_gram93_left_eq : splitChild? row12133Orientation.signs box12133_15_gram93_run0 0 0 1 10 (52354182665581) false = box12133_15_gram93_left := by decide +kernel

def box12133_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram93_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
def box12133_15_gram93_right : Option (Grid 12) := box12133_15_gram93_rightRows.map Grid.ofRows
theorem box12133_15_gram93_right_eq : splitChild? row12133Orientation.signs box12133_15_gram93_run0 0 0 1 10 (52354182665581) true = box12133_15_gram93_right := by decide +kernel

def box12133_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram91_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_15_gram165_run0 : Option (Grid 12) := box12133_15_gram165_run0Rows.map Grid.ofRows
theorem box12133_15_gram165_run0_eq : (box12133_15_gram91_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_15_gram165_run0 := by decide +kernel

theorem box12133_15_gram165_run : box12133_15_gram91_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_15_gram165_run0 :=
  box12133_15_gram165_run0_eq

def box12133_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram165_run0 0 0 4 8 (70360214147076) false).map Grid.toRows)
def box12133_15_gram165_left : Option (Grid 12) := box12133_15_gram165_leftRows.map Grid.ofRows
theorem box12133_15_gram165_left_eq : splitChild? row12133Orientation.signs box12133_15_gram165_run0 0 0 4 8 (70360214147076) false = box12133_15_gram165_left := by decide +kernel

def box12133_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram165_run0 0 0 4 8 (70360214147076) true).map Grid.toRows)
def box12133_15_gram165_right : Option (Grid 12) := box12133_15_gram165_rightRows.map Grid.ofRows
theorem box12133_15_gram165_right_eq : splitChild? row12133Orientation.signs box12133_15_gram165_run0 0 0 4 8 (70360214147076) true = box12133_15_gram165_right := by decide +kernel

def box12133_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram165_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
def box12133_15_gram179_run0 : Option (Grid 12) := box12133_15_gram179_run0Rows.map Grid.ofRows
theorem box12133_15_gram179_run0_eq : (box12133_15_gram165_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_15_gram179_run0 := by decide +kernel

theorem box12133_15_gram179_run : box12133_15_gram165_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_15_gram179_run0 :=
  box12133_15_gram179_run0_eq

def box12133_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram179_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
def box12133_15_gram179_left : Option (Grid 12) := box12133_15_gram179_leftRows.map Grid.ofRows
theorem box12133_15_gram179_left_eq : splitChild? row12133Orientation.signs box12133_15_gram179_run0 0 0 1 10 (52354182665581) false = box12133_15_gram179_left := by decide +kernel

def box12133_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram179_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
def box12133_15_gram179_right : Option (Grid 12) := box12133_15_gram179_rightRows.map Grid.ofRows
theorem box12133_15_gram179_right_eq : splitChild? row12133Orientation.signs box12133_15_gram179_run0 0 0 1 10 (52354182665581) true = box12133_15_gram179_right := by decide +kernel

def box12133_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram179_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
def box12133_15_gram180_run0 : Option (Grid 12) := box12133_15_gram180_run0Rows.map Grid.ofRows
theorem box12133_15_gram180_run0_eq : (box12133_15_gram179_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram180_run0 := by decide +kernel

theorem box12133_15_gram180_run : box12133_15_gram179_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram180_run0 :=
  box12133_15_gram180_run0_eq

def box12133_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram180_run0 0 0 1 8 (187705735890370) false).map Grid.toRows)
def box12133_15_gram180_left : Option (Grid 12) := box12133_15_gram180_leftRows.map Grid.ofRows
theorem box12133_15_gram180_left_eq : splitChild? row12133Orientation.signs box12133_15_gram180_run0 0 0 1 8 (187705735890370) false = box12133_15_gram180_left := by decide +kernel

def box12133_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram180_run0 0 0 1 8 (187705735890370) true).map Grid.toRows)
def box12133_15_gram180_right : Option (Grid 12) := box12133_15_gram180_rightRows.map Grid.ofRows
theorem box12133_15_gram180_right_eq : splitChild? row12133Orientation.signs box12133_15_gram180_run0 0 0 1 8 (187705735890370) true = box12133_15_gram180_right := by decide +kernel

theorem box12133_15_gram218_run : box12133_15_gram90_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram90_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram90_right

def box12133_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram90_right 0 0 1 8 (165712614131302) false).map Grid.toRows)
def box12133_15_gram218_left : Option (Grid 12) := box12133_15_gram218_leftRows.map Grid.ofRows
theorem box12133_15_gram218_left_eq : splitChild? row12133Orientation.signs box12133_15_gram90_right 0 0 1 8 (165712614131302) false = box12133_15_gram218_left := by decide +kernel

def box12133_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram90_right 0 0 1 8 (165712614131302) true).map Grid.toRows)
def box12133_15_gram218_right : Option (Grid 12) := box12133_15_gram218_rightRows.map Grid.ofRows
theorem box12133_15_gram218_right_eq : splitChild? row12133Orientation.signs box12133_15_gram90_right 0 0 1 8 (165712614131302) true = box12133_15_gram218_right := by decide +kernel

def box12133_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_15_gram286_run0 : Option (Grid 12) := box12133_15_gram286_run0Rows.map Grid.ofRows
theorem box12133_15_gram286_run0_eq : (box12133_15_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_15_gram286_run0 := by decide +kernel

theorem box12133_15_gram286_run : box12133_15_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_15_gram286_run0 :=
  box12133_15_gram286_run0_eq

def box12133_15_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_run0 0 0 1 8 (121726370613165) false).map Grid.toRows)
def box12133_15_gram286_left : Option (Grid 12) := box12133_15_gram286_leftRows.map Grid.ofRows
theorem box12133_15_gram286_left_eq : splitChild? row12133Orientation.signs box12133_15_gram286_run0 0 0 1 8 (121726370613165) false = box12133_15_gram286_left := by decide +kernel

def box12133_15_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_run0 0 0 1 8 (121726370613165) true).map Grid.toRows)
def box12133_15_gram286_right : Option (Grid 12) := box12133_15_gram286_rightRows.map Grid.ofRows
theorem box12133_15_gram286_right_eq : splitChild? row12133Orientation.signs box12133_15_gram286_run0 0 0 1 8 (121726370613165) true = box12133_15_gram286_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
