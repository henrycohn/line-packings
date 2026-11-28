module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box5674_12_start : Option (Grid 12) := box5674_12_startRows.map Grid.ofRows
theorem box5674_12_start_eq : (some (angleStart row5674Pattern row5674Cuts (208221114021707, 208590549928640))) = box5674_12_start := by decide +kernel

def box5674_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_start.bind (run row5674Orientation.signs 5 0xa295b163659232612130))).map Grid.toRows)
def box5674_12_gram0_run0 : Option (Grid 12) := box5674_12_gram0_run0Rows.map Grid.ofRows
theorem box5674_12_gram0_run0_eq : (box5674_12_start.bind (run row5674Orientation.signs 5 0xa295b163659232612130)) = box5674_12_gram0_run0 := by decide +kernel

theorem box5674_12_gram0_run : box5674_12_start.bind (run row5674Orientation.signs 5 0xa295b163659232612130) = box5674_12_gram0_run0 :=
  box5674_12_gram0_run0_eq

def box5674_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram0_run0 0 0 7 9 (-117589355706549) false).map Grid.toRows)
def box5674_12_gram0_left : Option (Grid 12) := box5674_12_gram0_leftRows.map Grid.ofRows
theorem box5674_12_gram0_left_eq : splitChild? row5674Orientation.signs box5674_12_gram0_run0 0 0 7 9 (-117589355706549) false = box5674_12_gram0_left := by decide +kernel

def box5674_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram0_run0 0 0 7 9 (-117589355706549) true).map Grid.toRows)
def box5674_12_gram0_right : Option (Grid 12) := box5674_12_gram0_rightRows.map Grid.ofRows
theorem box5674_12_gram0_right_eq : splitChild? row5674Orientation.signs box5674_12_gram0_run0 0 0 7 9 (-117589355706549) true = box5674_12_gram0_right := by decide +kernel

def box5674_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram0_left.bind (run row5674Orientation.signs 8 0x32109162213032106032326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_12_gram1_run0 : Option (Grid 12) := box5674_12_gram1_run0Rows.map Grid.ofRows
theorem box5674_12_gram1_run0_eq : (box5674_12_gram0_left.bind (run row5674Orientation.signs 8 0x32109162213032106032326121303210326121303210326121303210326121303210326121303210)) = box5674_12_gram1_run0 := by decide +kernel

def box5674_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram1_run0.bind (run row5674Orientation.signs 8 0x321091622130321060323261213032103261213032103261))).map Grid.toRows)
def box5674_12_gram1_run8 : Option (Grid 12) := box5674_12_gram1_run8Rows.map Grid.ofRows
theorem box5674_12_gram1_run8_eq : (box5674_12_gram1_run0.bind (run row5674Orientation.signs 8 0x321091622130321060323261213032103261213032103261)) = box5674_12_gram1_run8 := by decide +kernel

def box5674_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram1_run8.bind (run row5674Orientation.signs 4 0x3210916221303210))).map Grid.toRows)
def box5674_12_gram1_run16 : Option (Grid 12) := box5674_12_gram1_run16Rows.map Grid.ofRows
theorem box5674_12_gram1_run16_eq : (box5674_12_gram1_run8.bind (run row5674Orientation.signs 4 0x3210916221303210)) = box5674_12_gram1_run16 := by decide +kernel

theorem box5674_12_gram1_run : box5674_12_gram0_left.bind (run row5674Orientation.signs 20 0x32109162213032106032326121303210326121303210326121303210326121303210326121303210) = box5674_12_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x32109162213032106032326121303210326121303210326121303210326121303210326121303210 box5674_12_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x321091622130321060323261213032103261213032103261 box5674_12_gram1_run8_eq (box5674_12_gram1_run16_eq))

def box5674_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram1_run16 0 0 1 9 (108546625882130) false).map Grid.toRows)
def box5674_12_gram1_left : Option (Grid 12) := box5674_12_gram1_leftRows.map Grid.ofRows
theorem box5674_12_gram1_left_eq : splitChild? row5674Orientation.signs box5674_12_gram1_run16 0 0 1 9 (108546625882130) false = box5674_12_gram1_left := by decide +kernel

def box5674_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram1_run16 0 0 1 9 (108546625882130) true).map Grid.toRows)
def box5674_12_gram1_right : Option (Grid 12) := box5674_12_gram1_rightRows.map Grid.ofRows
theorem box5674_12_gram1_right_eq : splitChild? row5674Orientation.signs box5674_12_gram1_run16 0 0 1 9 (108546625882130) true = box5674_12_gram1_right := by decide +kernel

theorem box5674_12_gram2_run : box5674_12_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram1_left

def box5674_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram1_left 0 0 3 9 (-129540102370058) false).map Grid.toRows)
def box5674_12_gram2_left : Option (Grid 12) := box5674_12_gram2_leftRows.map Grid.ofRows
theorem box5674_12_gram2_left_eq : splitChild? row5674Orientation.signs box5674_12_gram1_left 0 0 3 9 (-129540102370058) false = box5674_12_gram2_left := by decide +kernel

def box5674_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram1_left 0 0 3 9 (-129540102370058) true).map Grid.toRows)
def box5674_12_gram2_right : Option (Grid 12) := box5674_12_gram2_rightRows.map Grid.ofRows
theorem box5674_12_gram2_right_eq : splitChild? row5674Orientation.signs box5674_12_gram1_left 0 0 3 9 (-129540102370058) true = box5674_12_gram2_right := by decide +kernel

theorem box5674_12_gram3_run : box5674_12_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram2_left

def box5674_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram2_left 0 0 7 9 (-163089952817595) false).map Grid.toRows)
def box5674_12_gram3_left : Option (Grid 12) := box5674_12_gram3_leftRows.map Grid.ofRows
theorem box5674_12_gram3_left_eq : splitChild? row5674Orientation.signs box5674_12_gram2_left 0 0 7 9 (-163089952817595) false = box5674_12_gram3_left := by decide +kernel

def box5674_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram2_left 0 0 7 9 (-163089952817595) true).map Grid.toRows)
def box5674_12_gram3_right : Option (Grid 12) := box5674_12_gram3_rightRows.map Grid.ofRows
theorem box5674_12_gram3_right_eq : splitChild? row5674Orientation.signs box5674_12_gram2_left 0 0 7 9 (-163089952817595) true = box5674_12_gram3_right := by decide +kernel

def box5674_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram3_right.bind (run row5674Orientation.signs 2 0x72637693))).map Grid.toRows)
def box5674_12_gram13_run0 : Option (Grid 12) := box5674_12_gram13_run0Rows.map Grid.ofRows
theorem box5674_12_gram13_run0_eq : (box5674_12_gram3_right.bind (run row5674Orientation.signs 2 0x72637693)) = box5674_12_gram13_run0 := by decide +kernel

theorem box5674_12_gram13_run : box5674_12_gram3_right.bind (run row5674Orientation.signs 2 0x72637693) = box5674_12_gram13_run0 :=
  box5674_12_gram13_run0_eq

def box5674_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_run0 0 0 1 9 (67567393683294) false).map Grid.toRows)
def box5674_12_gram13_left : Option (Grid 12) := box5674_12_gram13_leftRows.map Grid.ofRows
theorem box5674_12_gram13_left_eq : splitChild? row5674Orientation.signs box5674_12_gram13_run0 0 0 1 9 (67567393683294) false = box5674_12_gram13_left := by decide +kernel

def box5674_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_run0 0 0 1 9 (67567393683294) true).map Grid.toRows)
def box5674_12_gram13_right : Option (Grid 12) := box5674_12_gram13_rightRows.map Grid.ofRows
theorem box5674_12_gram13_right_eq : splitChild? row5674Orientation.signs box5674_12_gram13_run0 0 0 1 9 (67567393683294) true = box5674_12_gram13_right := by decide +kernel

def box5674_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram0_right.bind (run row5674Orientation.signs 8 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_12_gram58_run0 : Option (Grid 12) := box5674_12_gram58_run0Rows.map Grid.ofRows
theorem box5674_12_gram58_run0_eq : (box5674_12_gram0_right.bind (run row5674Orientation.signs 8 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210)) = box5674_12_gram58_run0 := by decide +kernel

def box5674_12_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram58_run0.bind (run row5674Orientation.signs 8 0x6032723032109162213032103261213032103261213032103261))).map Grid.toRows)
def box5674_12_gram58_run8 : Option (Grid 12) := box5674_12_gram58_run8Rows.map Grid.ofRows
theorem box5674_12_gram58_run8_eq : (box5674_12_gram58_run0.bind (run row5674Orientation.signs 8 0x6032723032109162213032103261213032103261213032103261)) = box5674_12_gram58_run8 := by decide +kernel

def box5674_12_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram58_run8.bind (run row5674Orientation.signs 5 0x60327230321091622130))).map Grid.toRows)
def box5674_12_gram58_run16 : Option (Grid 12) := box5674_12_gram58_run16Rows.map Grid.ofRows
theorem box5674_12_gram58_run16_eq : (box5674_12_gram58_run8.bind (run row5674Orientation.signs 5 0x60327230321091622130)) = box5674_12_gram58_run16 := by decide +kernel

theorem box5674_12_gram58_run : box5674_12_gram0_right.bind (run row5674Orientation.signs 21 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210) = box5674_12_gram58_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210 box5674_12_gram58_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x6032723032109162213032103261213032103261213032103261 box5674_12_gram58_run8_eq (box5674_12_gram58_run16_eq))

def box5674_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram58_run16 0 0 1 9 (108546625882130) false).map Grid.toRows)
def box5674_12_gram58_left : Option (Grid 12) := box5674_12_gram58_leftRows.map Grid.ofRows
theorem box5674_12_gram58_left_eq : splitChild? row5674Orientation.signs box5674_12_gram58_run16 0 0 1 9 (108546625882130) false = box5674_12_gram58_left := by decide +kernel

def box5674_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram58_run16 0 0 1 9 (108546625882130) true).map Grid.toRows)
def box5674_12_gram58_right : Option (Grid 12) := box5674_12_gram58_rightRows.map Grid.ofRows
theorem box5674_12_gram58_right_eq : splitChild? row5674Orientation.signs box5674_12_gram58_run16 0 0 1 9 (108546625882130) true = box5674_12_gram58_right := by decide +kernel

theorem box5674_12_gram59_run : box5674_12_gram58_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram58_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram58_left

def box5674_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram58_left 0 0 3 9 (-129540102370058) false).map Grid.toRows)
def box5674_12_gram59_left : Option (Grid 12) := box5674_12_gram59_leftRows.map Grid.ofRows
theorem box5674_12_gram59_left_eq : splitChild? row5674Orientation.signs box5674_12_gram58_left 0 0 3 9 (-129540102370058) false = box5674_12_gram59_left := by decide +kernel

def box5674_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram58_left 0 0 3 9 (-129540102370058) true).map Grid.toRows)
def box5674_12_gram59_right : Option (Grid 12) := box5674_12_gram59_rightRows.map Grid.ofRows
theorem box5674_12_gram59_right_eq : splitChild? row5674Orientation.signs box5674_12_gram58_left 0 0 3 9 (-129540102370058) true = box5674_12_gram59_right := by decide +kernel

theorem box5674_12_gram60_run : box5674_12_gram59_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram59_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram59_left

def box5674_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram59_left 0 0 7 9 (-72088758595504) false).map Grid.toRows)
def box5674_12_gram60_left : Option (Grid 12) := box5674_12_gram60_leftRows.map Grid.ofRows
theorem box5674_12_gram60_left_eq : splitChild? row5674Orientation.signs box5674_12_gram59_left 0 0 7 9 (-72088758595504) false = box5674_12_gram60_left := by decide +kernel

def box5674_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram59_left 0 0 7 9 (-72088758595504) true).map Grid.toRows)
def box5674_12_gram60_right : Option (Grid 12) := box5674_12_gram60_rightRows.map Grid.ofRows
theorem box5674_12_gram60_right_eq : splitChild? row5674Orientation.signs box5674_12_gram59_left 0 0 7 9 (-72088758595504) true = box5674_12_gram60_right := by decide +kernel

theorem box5674_12_gram61_run : box5674_12_gram60_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram60_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram60_left

def box5674_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram60_left 0 0 1 9 (67551030045803) false).map Grid.toRows)
def box5674_12_gram61_left : Option (Grid 12) := box5674_12_gram61_leftRows.map Grid.ofRows
theorem box5674_12_gram61_left_eq : splitChild? row5674Orientation.signs box5674_12_gram60_left 0 0 1 9 (67551030045803) false = box5674_12_gram61_left := by decide +kernel

def box5674_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram60_left 0 0 1 9 (67551030045803) true).map Grid.toRows)
def box5674_12_gram61_right : Option (Grid 12) := box5674_12_gram61_rightRows.map Grid.ofRows
theorem box5674_12_gram61_right_eq : splitChild? row5674Orientation.signs box5674_12_gram60_left 0 0 1 9 (67551030045803) true = box5674_12_gram61_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
