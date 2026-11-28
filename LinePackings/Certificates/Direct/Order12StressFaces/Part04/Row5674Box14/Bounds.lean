module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box5674_14_start : Option (Grid 12) := box5674_14_startRows.map Grid.ofRows
theorem box5674_14_start_eq : (some (angleStart row5674Pattern row5674Cuts (208959985835573, 209329421742506))) = box5674_14_start := by decide +kernel

def box5674_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_start.bind (run row5674Orientation.signs 8 0x2130326121303210326121303210b163659232612130))).map Grid.toRows)
def box5674_14_gram0_run0 : Option (Grid 12) := box5674_14_gram0_run0Rows.map Grid.ofRows
theorem box5674_14_gram0_run0_eq : (box5674_14_start.bind (run row5674Orientation.signs 8 0x2130326121303210326121303210b163659232612130)) = box5674_14_gram0_run0 := by decide +kernel

def box5674_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram0_run0.bind (run row5674Orientation.signs 3 0x213032612130))).map Grid.toRows)
def box5674_14_gram0_run8 : Option (Grid 12) := box5674_14_gram0_run8Rows.map Grid.ofRows
theorem box5674_14_gram0_run8_eq : (box5674_14_gram0_run0.bind (run row5674Orientation.signs 3 0x213032612130)) = box5674_14_gram0_run8 := by decide +kernel

theorem box5674_14_gram0_run : box5674_14_start.bind (run row5674Orientation.signs 11 0x2130326121303210326121303210b163659232612130) = box5674_14_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x2130326121303210326121303210b163659232612130 box5674_14_gram0_run0_eq (box5674_14_gram0_run8_eq)

def box5674_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram0_run8 0 0 7 9 (-119053892000608) false).map Grid.toRows)
def box5674_14_gram0_left : Option (Grid 12) := box5674_14_gram0_leftRows.map Grid.ofRows
theorem box5674_14_gram0_left_eq : splitChild? row5674Orientation.signs box5674_14_gram0_run8 0 0 7 9 (-119053892000608) false = box5674_14_gram0_left := by decide +kernel

def box5674_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram0_run8 0 0 7 9 (-119053892000608) true).map Grid.toRows)
def box5674_14_gram0_right : Option (Grid 12) := box5674_14_gram0_rightRows.map Grid.ofRows
theorem box5674_14_gram0_right_eq : splitChild? row5674Orientation.signs box5674_14_gram0_run8 0 0 7 9 (-119053892000608) true = box5674_14_gram0_right := by decide +kernel

def box5674_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram0_left.bind (run row5674Orientation.signs 8 0xb26332109162213032106032326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_14_gram1_run0 : Option (Grid 12) := box5674_14_gram1_run0Rows.map Grid.ofRows
theorem box5674_14_gram1_run0_eq : (box5674_14_gram0_left.bind (run row5674Orientation.signs 8 0xb26332109162213032106032326121303210326121303210326121303210326121303210326121303210)) = box5674_14_gram1_run0 := by decide +kernel

def box5674_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram1_run0.bind (run row5674Orientation.signs 8 0xb263321091622130321060323261213032103261213032103261))).map Grid.toRows)
def box5674_14_gram1_run8 : Option (Grid 12) := box5674_14_gram1_run8Rows.map Grid.ofRows
theorem box5674_14_gram1_run8_eq : (box5674_14_gram1_run0.bind (run row5674Orientation.signs 8 0xb263321091622130321060323261213032103261213032103261)) = box5674_14_gram1_run8 := by decide +kernel

def box5674_14_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram1_run8.bind (run row5674Orientation.signs 5 0xb2633210916221303210))).map Grid.toRows)
def box5674_14_gram1_run16 : Option (Grid 12) := box5674_14_gram1_run16Rows.map Grid.ofRows
theorem box5674_14_gram1_run16_eq : (box5674_14_gram1_run8.bind (run row5674Orientation.signs 5 0xb2633210916221303210)) = box5674_14_gram1_run16 := by decide +kernel

theorem box5674_14_gram1_run : box5674_14_gram0_left.bind (run row5674Orientation.signs 21 0xb26332109162213032106032326121303210326121303210326121303210326121303210326121303210) = box5674_14_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xb26332109162213032106032326121303210326121303210326121303210326121303210326121303210 box5674_14_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xb263321091622130321060323261213032103261213032103261 box5674_14_gram1_run8_eq (box5674_14_gram1_run16_eq))

def box5674_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram1_run16 0 0 1 9 (109268351098231) false).map Grid.toRows)
def box5674_14_gram1_left : Option (Grid 12) := box5674_14_gram1_leftRows.map Grid.ofRows
theorem box5674_14_gram1_left_eq : splitChild? row5674Orientation.signs box5674_14_gram1_run16 0 0 1 9 (109268351098231) false = box5674_14_gram1_left := by decide +kernel

def box5674_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram1_run16 0 0 1 9 (109268351098231) true).map Grid.toRows)
def box5674_14_gram1_right : Option (Grid 12) := box5674_14_gram1_rightRows.map Grid.ofRows
theorem box5674_14_gram1_right_eq : splitChild? row5674Orientation.signs box5674_14_gram1_run16 0 0 1 9 (109268351098231) true = box5674_14_gram1_right := by decide +kernel

theorem box5674_14_gram2_run : box5674_14_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram1_left

def box5674_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram1_left 0 0 3 9 (-130142955672645) false).map Grid.toRows)
def box5674_14_gram2_left : Option (Grid 12) := box5674_14_gram2_leftRows.map Grid.ofRows
theorem box5674_14_gram2_left_eq : splitChild? row5674Orientation.signs box5674_14_gram1_left 0 0 3 9 (-130142955672645) false = box5674_14_gram2_left := by decide +kernel

def box5674_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram1_left 0 0 3 9 (-130142955672645) true).map Grid.toRows)
def box5674_14_gram2_right : Option (Grid 12) := box5674_14_gram2_rightRows.map Grid.ofRows
theorem box5674_14_gram2_right_eq : splitChild? row5674Orientation.signs box5674_14_gram1_left 0 0 3 9 (-130142955672645) true = box5674_14_gram2_right := by decide +kernel

def box5674_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram2_left.bind (run row5674Orientation.signs 4 0x40319063b9324391))).map Grid.toRows)
def box5674_14_gram3_run0 : Option (Grid 12) := box5674_14_gram3_run0Rows.map Grid.ofRows
theorem box5674_14_gram3_run0_eq : (box5674_14_gram2_left.bind (run row5674Orientation.signs 4 0x40319063b9324391)) = box5674_14_gram3_run0 := by decide +kernel

theorem box5674_14_gram3_run : box5674_14_gram2_left.bind (run row5674Orientation.signs 4 0x40319063b9324391) = box5674_14_gram3_run0 :=
  box5674_14_gram3_run0_eq

def box5674_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram3_run0 0 0 7 9 (-164191656871557) false).map Grid.toRows)
def box5674_14_gram3_left : Option (Grid 12) := box5674_14_gram3_leftRows.map Grid.ofRows
theorem box5674_14_gram3_left_eq : splitChild? row5674Orientation.signs box5674_14_gram3_run0 0 0 7 9 (-164191656871557) false = box5674_14_gram3_left := by decide +kernel

def box5674_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram3_run0 0 0 7 9 (-164191656871557) true).map Grid.toRows)
def box5674_14_gram3_right : Option (Grid 12) := box5674_14_gram3_rightRows.map Grid.ofRows
theorem box5674_14_gram3_right_eq : splitChild? row5674Orientation.signs box5674_14_gram3_run0 0 0 7 9 (-164191656871557) true = box5674_14_gram3_right := by decide +kernel

def box5674_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram3_right.bind (run row5674Orientation.signs 1 0x7263))).map Grid.toRows)
def box5674_14_gram5_run0 : Option (Grid 12) := box5674_14_gram5_run0Rows.map Grid.ofRows
theorem box5674_14_gram5_run0_eq : (box5674_14_gram3_right.bind (run row5674Orientation.signs 1 0x7263)) = box5674_14_gram5_run0 := by decide +kernel

theorem box5674_14_gram5_run : box5674_14_gram3_right.bind (run row5674Orientation.signs 1 0x7263) = box5674_14_gram5_run0 :=
  box5674_14_gram5_run0_eq

def box5674_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_run0 0 0 1 9 (69023356678470) false).map Grid.toRows)
def box5674_14_gram5_left : Option (Grid 12) := box5674_14_gram5_leftRows.map Grid.ofRows
theorem box5674_14_gram5_left_eq : splitChild? row5674Orientation.signs box5674_14_gram5_run0 0 0 1 9 (69023356678470) false = box5674_14_gram5_left := by decide +kernel

def box5674_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_run0 0 0 1 9 (69023356678470) true).map Grid.toRows)
def box5674_14_gram5_right : Option (Grid 12) := box5674_14_gram5_rightRows.map Grid.ofRows
theorem box5674_14_gram5_right_eq : splitChild? row5674Orientation.signs box5674_14_gram5_run0 0 0 1 9 (69023356678470) true = box5674_14_gram5_right := by decide +kernel

def box5674_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram0_right.bind (run row5674Orientation.signs 8 0x9162213032103261723021303210326121303210603232612130326121303210))).map Grid.toRows)
def box5674_14_gram48_run0 : Option (Grid 12) := box5674_14_gram48_run0Rows.map Grid.ofRows
theorem box5674_14_gram48_run0_eq : (box5674_14_gram0_right.bind (run row5674Orientation.signs 8 0x9162213032103261723021303210326121303210603232612130326121303210)) = box5674_14_gram48_run0 := by decide +kernel

def box5674_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram48_run0.bind (run row5674Orientation.signs 8 0x91622130321032617230213032103261))).map Grid.toRows)
def box5674_14_gram48_run8 : Option (Grid 12) := box5674_14_gram48_run8Rows.map Grid.ofRows
theorem box5674_14_gram48_run8_eq : (box5674_14_gram48_run0.bind (run row5674Orientation.signs 8 0x91622130321032617230213032103261)) = box5674_14_gram48_run8 := by decide +kernel

theorem box5674_14_gram48_run : box5674_14_gram0_right.bind (run row5674Orientation.signs 16 0x9162213032103261723021303210326121303210603232612130326121303210) = box5674_14_gram48_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x9162213032103261723021303210326121303210603232612130326121303210 box5674_14_gram48_run0_eq (box5674_14_gram48_run8_eq)

def box5674_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram48_run8 0 0 1 9 (109268351098231) false).map Grid.toRows)
def box5674_14_gram48_left : Option (Grid 12) := box5674_14_gram48_leftRows.map Grid.ofRows
theorem box5674_14_gram48_left_eq : splitChild? row5674Orientation.signs box5674_14_gram48_run8 0 0 1 9 (109268351098231) false = box5674_14_gram48_left := by decide +kernel

def box5674_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram48_run8 0 0 1 9 (109268351098231) true).map Grid.toRows)
def box5674_14_gram48_right : Option (Grid 12) := box5674_14_gram48_rightRows.map Grid.ofRows
theorem box5674_14_gram48_right_eq : splitChild? row5674Orientation.signs box5674_14_gram48_run8 0 0 1 9 (109268351098231) true = box5674_14_gram48_right := by decide +kernel

theorem box5674_14_gram49_run : box5674_14_gram48_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram48_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram48_left

def box5674_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram48_left 0 0 3 9 (-130142955672645) false).map Grid.toRows)
def box5674_14_gram49_left : Option (Grid 12) := box5674_14_gram49_leftRows.map Grid.ofRows
theorem box5674_14_gram49_left_eq : splitChild? row5674Orientation.signs box5674_14_gram48_left 0 0 3 9 (-130142955672645) false = box5674_14_gram49_left := by decide +kernel

def box5674_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram48_left 0 0 3 9 (-130142955672645) true).map Grid.toRows)
def box5674_14_gram49_right : Option (Grid 12) := box5674_14_gram49_rightRows.map Grid.ofRows
theorem box5674_14_gram49_right_eq : splitChild? row5674Orientation.signs box5674_14_gram48_left 0 0 3 9 (-130142955672645) true = box5674_14_gram49_right := by decide +kernel

theorem box5674_14_gram50_run : box5674_14_gram49_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram49_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram49_left

def box5674_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram49_left 0 0 7 9 (-73916127129659) false).map Grid.toRows)
def box5674_14_gram50_left : Option (Grid 12) := box5674_14_gram50_leftRows.map Grid.ofRows
theorem box5674_14_gram50_left_eq : splitChild? row5674Orientation.signs box5674_14_gram49_left 0 0 7 9 (-73916127129659) false = box5674_14_gram50_left := by decide +kernel

def box5674_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram49_left 0 0 7 9 (-73916127129659) true).map Grid.toRows)
def box5674_14_gram50_right : Option (Grid 12) := box5674_14_gram50_rightRows.map Grid.ofRows
theorem box5674_14_gram50_right_eq : splitChild? row5674Orientation.signs box5674_14_gram49_left 0 0 7 9 (-73916127129659) true = box5674_14_gram50_right := by decide +kernel

theorem box5674_14_gram51_run : box5674_14_gram50_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram50_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram50_left

def box5674_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram50_left 0 0 3 9 (-169736188707576) false).map Grid.toRows)
def box5674_14_gram51_left : Option (Grid 12) := box5674_14_gram51_leftRows.map Grid.ofRows
theorem box5674_14_gram51_left_eq : splitChild? row5674Orientation.signs box5674_14_gram50_left 0 0 3 9 (-169736188707576) false = box5674_14_gram51_left := by decide +kernel

def box5674_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram50_left 0 0 3 9 (-169736188707576) true).map Grid.toRows)
def box5674_14_gram51_right : Option (Grid 12) := box5674_14_gram51_rightRows.map Grid.ofRows
theorem box5674_14_gram51_right_eq : splitChild? row5674Orientation.signs box5674_14_gram50_left 0 0 3 9 (-169736188707576) true = box5674_14_gram51_right := by decide +kernel

theorem box5674_14_gram53_run : box5674_14_gram51_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram51_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram51_right

def box5674_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram51_right 0 0 1 9 (61324835932848) false).map Grid.toRows)
def box5674_14_gram53_left : Option (Grid 12) := box5674_14_gram53_leftRows.map Grid.ofRows
theorem box5674_14_gram53_left_eq : splitChild? row5674Orientation.signs box5674_14_gram51_right 0 0 1 9 (61324835932848) false = box5674_14_gram53_left := by decide +kernel

def box5674_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram51_right 0 0 1 9 (61324835932848) true).map Grid.toRows)
def box5674_14_gram53_right : Option (Grid 12) := box5674_14_gram53_rightRows.map Grid.ofRows
theorem box5674_14_gram53_right_eq : splitChild? row5674Orientation.signs box5674_14_gram51_right 0 0 1 9 (61324835932848) true = box5674_14_gram53_right := by decide +kernel

def box5674_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram53_left.bind (run row5674Orientation.signs 3 0x804140314391))).map Grid.toRows)
def box5674_14_gram54_run0 : Option (Grid 12) := box5674_14_gram54_run0Rows.map Grid.ofRows
theorem box5674_14_gram54_run0_eq : (box5674_14_gram53_left.bind (run row5674Orientation.signs 3 0x804140314391)) = box5674_14_gram54_run0 := by decide +kernel

theorem box5674_14_gram54_run : box5674_14_gram53_left.bind (run row5674Orientation.signs 3 0x804140314391) = box5674_14_gram54_run0 :=
  box5674_14_gram54_run0_eq

def box5674_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram54_run0 0 0 7 9 (-96485009565134) false).map Grid.toRows)
def box5674_14_gram54_left : Option (Grid 12) := box5674_14_gram54_leftRows.map Grid.ofRows
theorem box5674_14_gram54_left_eq : splitChild? row5674Orientation.signs box5674_14_gram54_run0 0 0 7 9 (-96485009565134) false = box5674_14_gram54_left := by decide +kernel

def box5674_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram54_run0 0 0 7 9 (-96485009565134) true).map Grid.toRows)
def box5674_14_gram54_right : Option (Grid 12) := box5674_14_gram54_rightRows.map Grid.ofRows
theorem box5674_14_gram54_right_eq : splitChild? row5674Orientation.signs box5674_14_gram54_run0 0 0 7 9 (-96485009565134) true = box5674_14_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
