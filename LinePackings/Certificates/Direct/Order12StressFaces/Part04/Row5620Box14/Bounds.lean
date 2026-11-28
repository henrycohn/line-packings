module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box5620_14_start : Option (Grid 12) := box5620_14_startRows.map Grid.ofRows
theorem box5620_14_start_eq : (some (angleStart row5620Pattern row5620Cuts (208959985835573, 209329421742506))) = box5620_14_start := by decide +kernel

def box5620_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_start.bind (run row5620Orientation.signs 3 0x2130a2956592))).map Grid.toRows)
def box5620_14_gram0_run0 : Option (Grid 12) := box5620_14_gram0_run0Rows.map Grid.ofRows
theorem box5620_14_gram0_run0_eq : (box5620_14_start.bind (run row5620Orientation.signs 3 0x2130a2956592)) = box5620_14_gram0_run0 := by decide +kernel

theorem box5620_14_gram0_run : box5620_14_start.bind (run row5620Orientation.signs 3 0x2130a2956592) = box5620_14_gram0_run0 :=
  box5620_14_gram0_run0_eq

def box5620_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram0_run0 0 0 7 9 (-119053892000608) false).map Grid.toRows)
def box5620_14_gram0_left : Option (Grid 12) := box5620_14_gram0_leftRows.map Grid.ofRows
theorem box5620_14_gram0_left_eq : splitChild? row5620Orientation.signs box5620_14_gram0_run0 0 0 7 9 (-119053892000608) false = box5620_14_gram0_left := by decide +kernel

def box5620_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram0_run0 0 0 7 9 (-119053892000608) true).map Grid.toRows)
def box5620_14_gram0_right : Option (Grid 12) := box5620_14_gram0_rightRows.map Grid.ofRows
theorem box5620_14_gram0_right_eq : splitChild? row5620Orientation.signs box5620_14_gram0_run0 0 0 7 9 (-119053892000608) true = box5620_14_gram0_right := by decide +kernel

def box5620_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram0_left.bind (run row5620Orientation.signs 8 0x32109162213032103261213032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_14_gram1_run0 : Option (Grid 12) := box5620_14_gram1_run0Rows.map Grid.ofRows
theorem box5620_14_gram1_run0_eq : (box5620_14_gram0_left.bind (run row5620Orientation.signs 8 0x32109162213032103261213032106032326121303210326121303210326121303210326121303210)) = box5620_14_gram1_run0 := by decide +kernel

def box5620_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram1_run0.bind (run row5620Orientation.signs 8 0x321091622130321032612130321060323261213032103261))).map Grid.toRows)
def box5620_14_gram1_run8 : Option (Grid 12) := box5620_14_gram1_run8Rows.map Grid.ofRows
theorem box5620_14_gram1_run8_eq : (box5620_14_gram1_run0.bind (run row5620Orientation.signs 8 0x321091622130321032612130321060323261213032103261)) = box5620_14_gram1_run8 := by decide +kernel

def box5620_14_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram1_run8.bind (run row5620Orientation.signs 4 0x3210916221303210))).map Grid.toRows)
def box5620_14_gram1_run16 : Option (Grid 12) := box5620_14_gram1_run16Rows.map Grid.ofRows
theorem box5620_14_gram1_run16_eq : (box5620_14_gram1_run8.bind (run row5620Orientation.signs 4 0x3210916221303210)) = box5620_14_gram1_run16 := by decide +kernel

theorem box5620_14_gram1_run : box5620_14_gram0_left.bind (run row5620Orientation.signs 20 0x32109162213032103261213032106032326121303210326121303210326121303210326121303210) = box5620_14_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x32109162213032103261213032106032326121303210326121303210326121303210326121303210 box5620_14_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x321091622130321032612130321060323261213032103261 box5620_14_gram1_run8_eq (box5620_14_gram1_run16_eq))

def box5620_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram1_run16 0 0 1 9 (109268351098231) false).map Grid.toRows)
def box5620_14_gram1_left : Option (Grid 12) := box5620_14_gram1_leftRows.map Grid.ofRows
theorem box5620_14_gram1_left_eq : splitChild? row5620Orientation.signs box5620_14_gram1_run16 0 0 1 9 (109268351098231) false = box5620_14_gram1_left := by decide +kernel

def box5620_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram1_run16 0 0 1 9 (109268351098231) true).map Grid.toRows)
def box5620_14_gram1_right : Option (Grid 12) := box5620_14_gram1_rightRows.map Grid.ofRows
theorem box5620_14_gram1_right_eq : splitChild? row5620Orientation.signs box5620_14_gram1_run16 0 0 1 9 (109268351098231) true = box5620_14_gram1_right := by decide +kernel

theorem box5620_14_gram2_run : box5620_14_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram1_left

def box5620_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram1_left 0 0 3 9 (-130142955672645) false).map Grid.toRows)
def box5620_14_gram2_left : Option (Grid 12) := box5620_14_gram2_leftRows.map Grid.ofRows
theorem box5620_14_gram2_left_eq : splitChild? row5620Orientation.signs box5620_14_gram1_left 0 0 3 9 (-130142955672645) false = box5620_14_gram2_left := by decide +kernel

def box5620_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram1_left 0 0 3 9 (-130142955672645) true).map Grid.toRows)
def box5620_14_gram2_right : Option (Grid 12) := box5620_14_gram2_rightRows.map Grid.ofRows
theorem box5620_14_gram2_right_eq : splitChild? row5620Orientation.signs box5620_14_gram1_left 0 0 3 9 (-130142955672645) true = box5620_14_gram2_right := by decide +kernel

def box5620_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_14_gram3_run0 : Option (Grid 12) := box5620_14_gram3_run0Rows.map Grid.ofRows
theorem box5620_14_gram3_run0_eq : (box5620_14_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_14_gram3_run0 := by decide +kernel

theorem box5620_14_gram3_run : box5620_14_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_14_gram3_run0 :=
  box5620_14_gram3_run0_eq

def box5620_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram3_run0 0 0 7 9 (-164191656871557) false).map Grid.toRows)
def box5620_14_gram3_left : Option (Grid 12) := box5620_14_gram3_leftRows.map Grid.ofRows
theorem box5620_14_gram3_left_eq : splitChild? row5620Orientation.signs box5620_14_gram3_run0 0 0 7 9 (-164191656871557) false = box5620_14_gram3_left := by decide +kernel

def box5620_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram3_run0 0 0 7 9 (-164191656871557) true).map Grid.toRows)
def box5620_14_gram3_right : Option (Grid 12) := box5620_14_gram3_rightRows.map Grid.ofRows
theorem box5620_14_gram3_right_eq : splitChild? row5620Orientation.signs box5620_14_gram3_run0 0 0 7 9 (-164191656871557) true = box5620_14_gram3_right := by decide +kernel

theorem box5620_14_gram4_run : box5620_14_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram3_left

def box5620_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram3_left 0 0 1 9 (69023356678470) false).map Grid.toRows)
def box5620_14_gram4_left : Option (Grid 12) := box5620_14_gram4_leftRows.map Grid.ofRows
theorem box5620_14_gram4_left_eq : splitChild? row5620Orientation.signs box5620_14_gram3_left 0 0 1 9 (69023356678470) false = box5620_14_gram4_left := by decide +kernel

def box5620_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram3_left 0 0 1 9 (69023356678470) true).map Grid.toRows)
def box5620_14_gram4_right : Option (Grid 12) := box5620_14_gram4_rightRows.map Grid.ofRows
theorem box5620_14_gram4_right_eq : splitChild? row5620Orientation.signs box5620_14_gram3_left 0 0 1 9 (69023356678470) true = box5620_14_gram4_right := by decide +kernel

theorem box5620_14_gram5_run : box5620_14_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram4_left

def box5620_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram4_left 0 0 3 9 (-169736188707576) false).map Grid.toRows)
def box5620_14_gram5_left : Option (Grid 12) := box5620_14_gram5_leftRows.map Grid.ofRows
theorem box5620_14_gram5_left_eq : splitChild? row5620Orientation.signs box5620_14_gram4_left 0 0 3 9 (-169736188707576) false = box5620_14_gram5_left := by decide +kernel

def box5620_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram4_left 0 0 3 9 (-169736188707576) true).map Grid.toRows)
def box5620_14_gram5_right : Option (Grid 12) := box5620_14_gram5_rightRows.map Grid.ofRows
theorem box5620_14_gram5_right_eq : splitChild? row5620Orientation.signs box5620_14_gram4_left 0 0 3 9 (-169736188707576) true = box5620_14_gram5_right := by decide +kernel

def box5620_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693))).map Grid.toRows)
def box5620_14_gram7_run0 : Option (Grid 12) := box5620_14_gram7_run0Rows.map Grid.ofRows
theorem box5620_14_gram7_run0_eq : (box5620_14_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693)) = box5620_14_gram7_run0 := by decide +kernel

theorem box5620_14_gram7_run : box5620_14_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693) = box5620_14_gram7_run0 :=
  box5620_14_gram7_run0_eq

def box5620_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram7_run0 0 0 7 9 (-186760539307032) false).map Grid.toRows)
def box5620_14_gram7_left : Option (Grid 12) := box5620_14_gram7_leftRows.map Grid.ofRows
theorem box5620_14_gram7_left_eq : splitChild? row5620Orientation.signs box5620_14_gram7_run0 0 0 7 9 (-186760539307032) false = box5620_14_gram7_left := by decide +kernel

def box5620_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram7_run0 0 0 7 9 (-186760539307032) true).map Grid.toRows)
def box5620_14_gram7_right : Option (Grid 12) := box5620_14_gram7_rightRows.map Grid.ofRows
theorem box5620_14_gram7_right_eq : splitChild? row5620Orientation.signs box5620_14_gram7_run0 0 0 7 9 (-186760539307032) true = box5620_14_gram7_right := by decide +kernel

def box5620_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_14_gram45_run0 : Option (Grid 12) := box5620_14_gram45_run0Rows.map Grid.ofRows
theorem box5620_14_gram45_run0_eq : (box5620_14_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_14_gram45_run0 := by decide +kernel

theorem box5620_14_gram45_run : box5620_14_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_14_gram45_run0 :=
  box5620_14_gram45_run0_eq

def box5620_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram45_run0 0 0 1 9 (69023356678470) false).map Grid.toRows)
def box5620_14_gram45_left : Option (Grid 12) := box5620_14_gram45_leftRows.map Grid.ofRows
theorem box5620_14_gram45_left_eq : splitChild? row5620Orientation.signs box5620_14_gram45_run0 0 0 1 9 (69023356678470) false = box5620_14_gram45_left := by decide +kernel

def box5620_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram45_run0 0 0 1 9 (69023356678470) true).map Grid.toRows)
def box5620_14_gram45_right : Option (Grid 12) := box5620_14_gram45_rightRows.map Grid.ofRows
theorem box5620_14_gram45_right_eq : splitChild? row5620Orientation.signs box5620_14_gram45_run0 0 0 1 9 (69023356678470) true = box5620_14_gram45_right := by decide +kernel

theorem box5620_14_gram46_run : box5620_14_gram45_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram45_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram45_left

def box5620_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram45_left 0 0 3 9 (-169736188707576) false).map Grid.toRows)
def box5620_14_gram46_left : Option (Grid 12) := box5620_14_gram46_leftRows.map Grid.ofRows
theorem box5620_14_gram46_left_eq : splitChild? row5620Orientation.signs box5620_14_gram45_left 0 0 3 9 (-169736188707576) false = box5620_14_gram46_left := by decide +kernel

def box5620_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram45_left 0 0 3 9 (-169736188707576) true).map Grid.toRows)
def box5620_14_gram46_right : Option (Grid 12) := box5620_14_gram46_rightRows.map Grid.ofRows
theorem box5620_14_gram46_right_eq : splitChild? row5620Orientation.signs box5620_14_gram45_left 0 0 3 9 (-169736188707576) true = box5620_14_gram46_right := by decide +kernel

def box5620_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram46_right.bind (run row5620Orientation.signs 1 0x8396))).map Grid.toRows)
def box5620_14_gram48_run0 : Option (Grid 12) := box5620_14_gram48_run0Rows.map Grid.ofRows
theorem box5620_14_gram48_run0_eq : (box5620_14_gram46_right.bind (run row5620Orientation.signs 1 0x8396)) = box5620_14_gram48_run0 := by decide +kernel

theorem box5620_14_gram48_run : box5620_14_gram46_right.bind (run row5620Orientation.signs 1 0x8396) = box5620_14_gram48_run0 :=
  box5620_14_gram48_run0_eq

def box5620_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_run0 0 0 7 9 (-141622774436083) false).map Grid.toRows)
def box5620_14_gram48_left : Option (Grid 12) := box5620_14_gram48_leftRows.map Grid.ofRows
theorem box5620_14_gram48_left_eq : splitChild? row5620Orientation.signs box5620_14_gram48_run0 0 0 7 9 (-141622774436083) false = box5620_14_gram48_left := by decide +kernel

def box5620_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_run0 0 0 7 9 (-141622774436083) true).map Grid.toRows)
def box5620_14_gram48_right : Option (Grid 12) := box5620_14_gram48_rightRows.map Grid.ofRows
theorem box5620_14_gram48_right_eq : splitChild? row5620Orientation.signs box5620_14_gram48_run0 0 0 7 9 (-141622774436083) true = box5620_14_gram48_right := by decide +kernel

theorem box5620_14_gram80_run : box5620_14_gram48_right.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram48_right :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram48_right

def box5620_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_right 0 0 1 9 (48900859468590) false).map Grid.toRows)
def box5620_14_gram80_left : Option (Grid 12) := box5620_14_gram80_leftRows.map Grid.ofRows
theorem box5620_14_gram80_left_eq : splitChild? row5620Orientation.signs box5620_14_gram48_right 0 0 1 9 (48900859468590) false = box5620_14_gram80_left := by decide +kernel

def box5620_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_right 0 0 1 9 (48900859468590) true).map Grid.toRows)
def box5620_14_gram80_right : Option (Grid 12) := box5620_14_gram80_rightRows.map Grid.ofRows
theorem box5620_14_gram80_right_eq : splitChild? row5620Orientation.signs box5620_14_gram48_right 0 0 1 9 (48900859468590) true = box5620_14_gram80_right := by decide +kernel

def box5620_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221303210603232612130321032612130321032612130326121303210))).map Grid.toRows)
def box5620_14_gram120_run0 : Option (Grid 12) := box5620_14_gram120_run0Rows.map Grid.ofRows
theorem box5620_14_gram120_run0_eq : (box5620_14_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221303210603232612130321032612130321032612130326121303210)) = box5620_14_gram120_run0 := by decide +kernel

def box5620_14_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram120_run0.bind (run row5620Orientation.signs 8 0x32109162213032106032326121303210))).map Grid.toRows)
def box5620_14_gram120_run8 : Option (Grid 12) := box5620_14_gram120_run8Rows.map Grid.ofRows
theorem box5620_14_gram120_run8_eq : (box5620_14_gram120_run0.bind (run row5620Orientation.signs 8 0x32109162213032106032326121303210)) = box5620_14_gram120_run8 := by decide +kernel

theorem box5620_14_gram120_run : box5620_14_gram0_right.bind (run row5620Orientation.signs 16 0x3210916221303210603232612130321032612130321032612130326121303210) = box5620_14_gram120_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x3210916221303210603232612130321032612130321032612130326121303210 box5620_14_gram120_run0_eq (box5620_14_gram120_run8_eq)

def box5620_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram120_run8 0 0 1 9 (109268351098231) false).map Grid.toRows)
def box5620_14_gram120_left : Option (Grid 12) := box5620_14_gram120_leftRows.map Grid.ofRows
theorem box5620_14_gram120_left_eq : splitChild? row5620Orientation.signs box5620_14_gram120_run8 0 0 1 9 (109268351098231) false = box5620_14_gram120_left := by decide +kernel

def box5620_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram120_run8 0 0 1 9 (109268351098231) true).map Grid.toRows)
def box5620_14_gram120_right : Option (Grid 12) := box5620_14_gram120_rightRows.map Grid.ofRows
theorem box5620_14_gram120_right_eq : splitChild? row5620Orientation.signs box5620_14_gram120_run8 0 0 1 9 (109268351098231) true = box5620_14_gram120_right := by decide +kernel

theorem box5620_14_gram121_run : box5620_14_gram120_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram120_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram120_left

def box5620_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram120_left 0 0 3 9 (-130142955672645) false).map Grid.toRows)
def box5620_14_gram121_left : Option (Grid 12) := box5620_14_gram121_leftRows.map Grid.ofRows
theorem box5620_14_gram121_left_eq : splitChild? row5620Orientation.signs box5620_14_gram120_left 0 0 3 9 (-130142955672645) false = box5620_14_gram121_left := by decide +kernel

def box5620_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram120_left 0 0 3 9 (-130142955672645) true).map Grid.toRows)
def box5620_14_gram121_right : Option (Grid 12) := box5620_14_gram121_rightRows.map Grid.ofRows
theorem box5620_14_gram121_right_eq : splitChild? row5620Orientation.signs box5620_14_gram120_left 0 0 3 9 (-130142955672645) true = box5620_14_gram121_right := by decide +kernel

def box5620_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram121_left.bind (run row5620Orientation.signs 2 0x72639843))).map Grid.toRows)
def box5620_14_gram122_run0 : Option (Grid 12) := box5620_14_gram122_run0Rows.map Grid.ofRows
theorem box5620_14_gram122_run0_eq : (box5620_14_gram121_left.bind (run row5620Orientation.signs 2 0x72639843)) = box5620_14_gram122_run0 := by decide +kernel

theorem box5620_14_gram122_run : box5620_14_gram121_left.bind (run row5620Orientation.signs 2 0x72639843) = box5620_14_gram122_run0 :=
  box5620_14_gram122_run0_eq

def box5620_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram122_run0 0 0 7 9 (-73916127129659) false).map Grid.toRows)
def box5620_14_gram122_left : Option (Grid 12) := box5620_14_gram122_leftRows.map Grid.ofRows
theorem box5620_14_gram122_left_eq : splitChild? row5620Orientation.signs box5620_14_gram122_run0 0 0 7 9 (-73916127129659) false = box5620_14_gram122_left := by decide +kernel

def box5620_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram122_run0 0 0 7 9 (-73916127129659) true).map Grid.toRows)
def box5620_14_gram122_right : Option (Grid 12) := box5620_14_gram122_rightRows.map Grid.ofRows
theorem box5620_14_gram122_right_eq : splitChild? row5620Orientation.signs box5620_14_gram122_run0 0 0 7 9 (-73916127129659) true = box5620_14_gram122_right := by decide +kernel

theorem box5620_14_gram123_run : box5620_14_gram122_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram122_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram122_left

def box5620_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram122_left 0 0 3 9 (-169736188707576) false).map Grid.toRows)
def box5620_14_gram123_left : Option (Grid 12) := box5620_14_gram123_leftRows.map Grid.ofRows
theorem box5620_14_gram123_left_eq : splitChild? row5620Orientation.signs box5620_14_gram122_left 0 0 3 9 (-169736188707576) false = box5620_14_gram123_left := by decide +kernel

def box5620_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram122_left 0 0 3 9 (-169736188707576) true).map Grid.toRows)
def box5620_14_gram123_right : Option (Grid 12) := box5620_14_gram123_rightRows.map Grid.ofRows
theorem box5620_14_gram123_right_eq : splitChild? row5620Orientation.signs box5620_14_gram122_left 0 0 3 9 (-169736188707576) true = box5620_14_gram123_right := by decide +kernel

def box5620_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram123_right.bind (run row5620Orientation.signs 2 0x83969173))).map Grid.toRows)
def box5620_14_gram125_run0 : Option (Grid 12) := box5620_14_gram125_run0Rows.map Grid.ofRows
theorem box5620_14_gram125_run0_eq : (box5620_14_gram123_right.bind (run row5620Orientation.signs 2 0x83969173)) = box5620_14_gram125_run0 := by decide +kernel

theorem box5620_14_gram125_run : box5620_14_gram123_right.bind (run row5620Orientation.signs 2 0x83969173) = box5620_14_gram125_run0 :=
  box5620_14_gram125_run0_eq

def box5620_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram125_run0 0 0 1 9 (61324835932848) false).map Grid.toRows)
def box5620_14_gram125_left : Option (Grid 12) := box5620_14_gram125_leftRows.map Grid.ofRows
theorem box5620_14_gram125_left_eq : splitChild? row5620Orientation.signs box5620_14_gram125_run0 0 0 1 9 (61324835932848) false = box5620_14_gram125_left := by decide +kernel

def box5620_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram125_run0 0 0 1 9 (61324835932848) true).map Grid.toRows)
def box5620_14_gram125_right : Option (Grid 12) := box5620_14_gram125_rightRows.map Grid.ofRows
theorem box5620_14_gram125_right_eq : splitChild? row5620Orientation.signs box5620_14_gram125_run0 0 0 1 9 (61324835932848) true = box5620_14_gram125_right := by decide +kernel

theorem box5620_14_gram126_run : box5620_14_gram125_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram125_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram125_left

def box5620_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram125_left 0 0 7 9 (-96485009565134) false).map Grid.toRows)
def box5620_14_gram126_left : Option (Grid 12) := box5620_14_gram126_leftRows.map Grid.ofRows
theorem box5620_14_gram126_left_eq : splitChild? row5620Orientation.signs box5620_14_gram125_left 0 0 7 9 (-96485009565134) false = box5620_14_gram126_left := by decide +kernel

def box5620_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram125_left 0 0 7 9 (-96485009565134) true).map Grid.toRows)
def box5620_14_gram126_right : Option (Grid 12) := box5620_14_gram126_rightRows.map Grid.ofRows
theorem box5620_14_gram126_right_eq : splitChild? row5620Orientation.signs box5620_14_gram125_left 0 0 7 9 (-96485009565134) true = box5620_14_gram126_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
