module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box5620_13_start : Option (Grid 12) := box5620_13_startRows.map Grid.ofRows
theorem box5620_13_start_eq : (some (angleStart row5620Pattern row5620Cuts (208590549928640, 208959985835573))) = box5620_13_start := by decide +kernel

def box5620_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_start.bind (run row5620Orientation.signs 8 0x326121303210a295326121303210659232612130))).map Grid.toRows)
def box5620_13_gram0_run0 : Option (Grid 12) := box5620_13_gram0_run0Rows.map Grid.ofRows
theorem box5620_13_gram0_run0_eq : (box5620_13_start.bind (run row5620Orientation.signs 8 0x326121303210a295326121303210659232612130)) = box5620_13_gram0_run0 := by decide +kernel

def box5620_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram0_run0.bind (run row5620Orientation.signs 2 0x32612130))).map Grid.toRows)
def box5620_13_gram0_run8 : Option (Grid 12) := box5620_13_gram0_run8Rows.map Grid.ofRows
theorem box5620_13_gram0_run8_eq : (box5620_13_gram0_run0.bind (run row5620Orientation.signs 2 0x32612130)) = box5620_13_gram0_run8 := by decide +kernel

theorem box5620_13_gram0_run : box5620_13_start.bind (run row5620Orientation.signs 10 0x326121303210a295326121303210659232612130) = box5620_13_gram0_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x326121303210a295326121303210659232612130 box5620_13_gram0_run0_eq (box5620_13_gram0_run8_eq)

def box5620_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram0_run8 0 0 7 9 (-118321138968951) false).map Grid.toRows)
def box5620_13_gram0_left : Option (Grid 12) := box5620_13_gram0_leftRows.map Grid.ofRows
theorem box5620_13_gram0_left_eq : splitChild? row5620Orientation.signs box5620_13_gram0_run8 0 0 7 9 (-118321138968951) false = box5620_13_gram0_left := by decide +kernel

def box5620_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram0_run8 0 0 7 9 (-118321138968951) true).map Grid.toRows)
def box5620_13_gram0_right : Option (Grid 12) := box5620_13_gram0_rightRows.map Grid.ofRows
theorem box5620_13_gram0_right_eq : splitChild? row5620Orientation.signs box5620_13_gram0_run8 0 0 7 9 (-118321138968951) true = box5620_13_gram0_right := by decide +kernel

def box5620_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram0_left.bind (run row5620Orientation.signs 8 0x3210213032103261213032106032326121303210326121303210))).map Grid.toRows)
def box5620_13_gram1_run0 : Option (Grid 12) := box5620_13_gram1_run0Rows.map Grid.ofRows
theorem box5620_13_gram1_run0_eq : (box5620_13_gram0_left.bind (run row5620Orientation.signs 8 0x3210213032103261213032106032326121303210326121303210)) = box5620_13_gram1_run0 := by decide +kernel

def box5620_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram1_run0.bind (run row5620Orientation.signs 5 0x32102130321032612130))).map Grid.toRows)
def box5620_13_gram1_run8 : Option (Grid 12) := box5620_13_gram1_run8Rows.map Grid.ofRows
theorem box5620_13_gram1_run8_eq : (box5620_13_gram1_run0.bind (run row5620Orientation.signs 5 0x32102130321032612130)) = box5620_13_gram1_run8 := by decide +kernel

theorem box5620_13_gram1_run : box5620_13_gram0_left.bind (run row5620Orientation.signs 13 0x3210213032103261213032106032326121303210326121303210) = box5620_13_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x3210213032103261213032106032326121303210326121303210 box5620_13_gram1_run0_eq (box5620_13_gram1_run8_eq)

def box5620_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram1_run8 0 0 1 9 (108907434460378) false).map Grid.toRows)
def box5620_13_gram1_left : Option (Grid 12) := box5620_13_gram1_leftRows.map Grid.ofRows
theorem box5620_13_gram1_left_eq : splitChild? row5620Orientation.signs box5620_13_gram1_run8 0 0 1 9 (108907434460378) false = box5620_13_gram1_left := by decide +kernel

def box5620_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram1_run8 0 0 1 9 (108907434460378) true).map Grid.toRows)
def box5620_13_gram1_right : Option (Grid 12) := box5620_13_gram1_rightRows.map Grid.ofRows
theorem box5620_13_gram1_right_eq : splitChild? row5620Orientation.signs box5620_13_gram1_run8 0 0 1 9 (108907434460378) true = box5620_13_gram1_right := by decide +kernel

theorem box5620_13_gram2_run : box5620_13_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram1_left

def box5620_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram1_left 0 0 3 9 (-129841901415784) false).map Grid.toRows)
def box5620_13_gram2_left : Option (Grid 12) := box5620_13_gram2_leftRows.map Grid.ofRows
theorem box5620_13_gram2_left_eq : splitChild? row5620Orientation.signs box5620_13_gram1_left 0 0 3 9 (-129841901415784) false = box5620_13_gram2_left := by decide +kernel

def box5620_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram1_left 0 0 3 9 (-129841901415784) true).map Grid.toRows)
def box5620_13_gram2_right : Option (Grid 12) := box5620_13_gram2_rightRows.map Grid.ofRows
theorem box5620_13_gram2_right_eq : splitChild? row5620Orientation.signs box5620_13_gram1_left 0 0 3 9 (-129841901415784) true = box5620_13_gram2_right := by decide +kernel

def box5620_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_13_gram3_run0 : Option (Grid 12) := box5620_13_gram3_run0Rows.map Grid.ofRows
theorem box5620_13_gram3_run0_eq : (box5620_13_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_13_gram3_run0 := by decide +kernel

theorem box5620_13_gram3_run : box5620_13_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_13_gram3_run0 :=
  box5620_13_gram3_run0_eq

def box5620_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram3_run0 0 0 7 9 (-163640562402262) false).map Grid.toRows)
def box5620_13_gram3_left : Option (Grid 12) := box5620_13_gram3_leftRows.map Grid.ofRows
theorem box5620_13_gram3_left_eq : splitChild? row5620Orientation.signs box5620_13_gram3_run0 0 0 7 9 (-163640562402262) false = box5620_13_gram3_left := by decide +kernel

def box5620_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram3_run0 0 0 7 9 (-163640562402262) true).map Grid.toRows)
def box5620_13_gram3_right : Option (Grid 12) := box5620_13_gram3_rightRows.map Grid.ofRows
theorem box5620_13_gram3_right_eq : splitChild? row5620Orientation.signs box5620_13_gram3_run0 0 0 7 9 (-163640562402262) true = box5620_13_gram3_right := by decide +kernel

theorem box5620_13_gram4_run : box5620_13_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram3_left

def box5620_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram3_left 0 0 1 9 (68294863281353) false).map Grid.toRows)
def box5620_13_gram4_left : Option (Grid 12) := box5620_13_gram4_leftRows.map Grid.ofRows
theorem box5620_13_gram4_left_eq : splitChild? row5620Orientation.signs box5620_13_gram3_left 0 0 1 9 (68294863281353) false = box5620_13_gram4_left := by decide +kernel

def box5620_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram3_left 0 0 1 9 (68294863281353) true).map Grid.toRows)
def box5620_13_gram4_right : Option (Grid 12) := box5620_13_gram4_rightRows.map Grid.ofRows
theorem box5620_13_gram4_right_eq : splitChild? row5620Orientation.signs box5620_13_gram3_left 0 0 1 9 (68294863281353) true = box5620_13_gram4_right := by decide +kernel

theorem box5620_13_gram5_run : box5620_13_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram4_left

def box5620_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram4_left 0 0 3 9 (-169400943625679) false).map Grid.toRows)
def box5620_13_gram5_left : Option (Grid 12) := box5620_13_gram5_leftRows.map Grid.ofRows
theorem box5620_13_gram5_left_eq : splitChild? row5620Orientation.signs box5620_13_gram4_left 0 0 3 9 (-169400943625679) false = box5620_13_gram5_left := by decide +kernel

def box5620_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram4_left 0 0 3 9 (-169400943625679) true).map Grid.toRows)
def box5620_13_gram5_right : Option (Grid 12) := box5620_13_gram5_rightRows.map Grid.ofRows
theorem box5620_13_gram5_right_eq : splitChild? row5620Orientation.signs box5620_13_gram4_left 0 0 3 9 (-169400943625679) true = box5620_13_gram5_right := by decide +kernel

def box5620_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693))).map Grid.toRows)
def box5620_13_gram7_run0 : Option (Grid 12) := box5620_13_gram7_run0Rows.map Grid.ofRows
theorem box5620_13_gram7_run0_eq : (box5620_13_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693)) = box5620_13_gram7_run0 := by decide +kernel

theorem box5620_13_gram7_run : box5620_13_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693) = box5620_13_gram7_run0 :=
  box5620_13_gram7_run0_eq

def box5620_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram7_run0 0 0 7 9 (-186300274118918) false).map Grid.toRows)
def box5620_13_gram7_left : Option (Grid 12) := box5620_13_gram7_leftRows.map Grid.ofRows
theorem box5620_13_gram7_left_eq : splitChild? row5620Orientation.signs box5620_13_gram7_run0 0 0 7 9 (-186300274118918) false = box5620_13_gram7_left := by decide +kernel

def box5620_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram7_run0 0 0 7 9 (-186300274118918) true).map Grid.toRows)
def box5620_13_gram7_right : Option (Grid 12) := box5620_13_gram7_rightRows.map Grid.ofRows
theorem box5620_13_gram7_right_eq : splitChild? row5620Orientation.signs box5620_13_gram7_run0 0 0 7 9 (-186300274118918) true = box5620_13_gram7_right := by decide +kernel

def box5620_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_13_gram43_run0 : Option (Grid 12) := box5620_13_gram43_run0Rows.map Grid.ofRows
theorem box5620_13_gram43_run0_eq : (box5620_13_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_13_gram43_run0 := by decide +kernel

theorem box5620_13_gram43_run : box5620_13_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_13_gram43_run0 :=
  box5620_13_gram43_run0_eq

def box5620_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram43_run0 0 0 1 9 (68294863281353) false).map Grid.toRows)
def box5620_13_gram43_left : Option (Grid 12) := box5620_13_gram43_leftRows.map Grid.ofRows
theorem box5620_13_gram43_left_eq : splitChild? row5620Orientation.signs box5620_13_gram43_run0 0 0 1 9 (68294863281353) false = box5620_13_gram43_left := by decide +kernel

def box5620_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram43_run0 0 0 1 9 (68294863281353) true).map Grid.toRows)
def box5620_13_gram43_right : Option (Grid 12) := box5620_13_gram43_rightRows.map Grid.ofRows
theorem box5620_13_gram43_right_eq : splitChild? row5620Orientation.signs box5620_13_gram43_run0 0 0 1 9 (68294863281353) true = box5620_13_gram43_right := by decide +kernel

theorem box5620_13_gram44_run : box5620_13_gram43_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram43_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram43_left

def box5620_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram43_left 0 0 3 9 (-169400943625679) false).map Grid.toRows)
def box5620_13_gram44_left : Option (Grid 12) := box5620_13_gram44_leftRows.map Grid.ofRows
theorem box5620_13_gram44_left_eq : splitChild? row5620Orientation.signs box5620_13_gram43_left 0 0 3 9 (-169400943625679) false = box5620_13_gram44_left := by decide +kernel

def box5620_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram43_left 0 0 3 9 (-169400943625679) true).map Grid.toRows)
def box5620_13_gram44_right : Option (Grid 12) := box5620_13_gram44_rightRows.map Grid.ofRows
theorem box5620_13_gram44_right_eq : splitChild? row5620Orientation.signs box5620_13_gram43_left 0 0 3 9 (-169400943625679) true = box5620_13_gram44_right := by decide +kernel

def box5620_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram44_right.bind (run row5620Orientation.signs 1 0x8396))).map Grid.toRows)
def box5620_13_gram46_run0 : Option (Grid 12) := box5620_13_gram46_run0Rows.map Grid.ofRows
theorem box5620_13_gram46_run0_eq : (box5620_13_gram44_right.bind (run row5620Orientation.signs 1 0x8396)) = box5620_13_gram46_run0 := by decide +kernel

theorem box5620_13_gram46_run : box5620_13_gram44_right.bind (run row5620Orientation.signs 1 0x8396) = box5620_13_gram46_run0 :=
  box5620_13_gram46_run0_eq

def box5620_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram46_run0 0 0 7 9 (-140980850685607) false).map Grid.toRows)
def box5620_13_gram46_left : Option (Grid 12) := box5620_13_gram46_leftRows.map Grid.ofRows
theorem box5620_13_gram46_left_eq : splitChild? row5620Orientation.signs box5620_13_gram46_run0 0 0 7 9 (-140980850685607) false = box5620_13_gram46_left := by decide +kernel

def box5620_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram46_run0 0 0 7 9 (-140980850685607) true).map Grid.toRows)
def box5620_13_gram46_right : Option (Grid 12) := box5620_13_gram46_rightRows.map Grid.ofRows
theorem box5620_13_gram46_right_eq : splitChild? row5620Orientation.signs box5620_13_gram46_run0 0 0 7 9 (-140980850685607) true = box5620_13_gram46_right := by decide +kernel

def box5620_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram0_right.bind (run row5620Orientation.signs 8 0x3210213032103261213032103261213032103261213032106032326121303210326121303210))).map Grid.toRows)
def box5620_13_gram104_run0 : Option (Grid 12) := box5620_13_gram104_run0Rows.map Grid.ofRows
theorem box5620_13_gram104_run0_eq : (box5620_13_gram0_right.bind (run row5620Orientation.signs 8 0x3210213032103261213032103261213032103261213032106032326121303210326121303210)) = box5620_13_gram104_run0 := by decide +kernel

def box5620_13_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram104_run0.bind (run row5620Orientation.signs 8 0x32102130321032612130321032612130321032612130))).map Grid.toRows)
def box5620_13_gram104_run8 : Option (Grid 12) := box5620_13_gram104_run8Rows.map Grid.ofRows
theorem box5620_13_gram104_run8_eq : (box5620_13_gram104_run0.bind (run row5620Orientation.signs 8 0x32102130321032612130321032612130321032612130)) = box5620_13_gram104_run8 := by decide +kernel

def box5620_13_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram104_run8.bind (run row5620Orientation.signs 3 0x321021303210))).map Grid.toRows)
def box5620_13_gram104_run16 : Option (Grid 12) := box5620_13_gram104_run16Rows.map Grid.ofRows
theorem box5620_13_gram104_run16_eq : (box5620_13_gram104_run8.bind (run row5620Orientation.signs 3 0x321021303210)) = box5620_13_gram104_run16 := by decide +kernel

theorem box5620_13_gram104_run : box5620_13_gram0_right.bind (run row5620Orientation.signs 19 0x3210213032103261213032103261213032103261213032106032326121303210326121303210) = box5620_13_gram104_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3210213032103261213032103261213032103261213032106032326121303210326121303210 box5620_13_gram104_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32102130321032612130321032612130321032612130 box5620_13_gram104_run8_eq (box5620_13_gram104_run16_eq))

def box5620_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram104_run16 0 0 1 9 (108907434460378) false).map Grid.toRows)
def box5620_13_gram104_left : Option (Grid 12) := box5620_13_gram104_leftRows.map Grid.ofRows
theorem box5620_13_gram104_left_eq : splitChild? row5620Orientation.signs box5620_13_gram104_run16 0 0 1 9 (108907434460378) false = box5620_13_gram104_left := by decide +kernel

def box5620_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram104_run16 0 0 1 9 (108907434460378) true).map Grid.toRows)
def box5620_13_gram104_right : Option (Grid 12) := box5620_13_gram104_rightRows.map Grid.ofRows
theorem box5620_13_gram104_right_eq : splitChild? row5620Orientation.signs box5620_13_gram104_run16 0 0 1 9 (108907434460378) true = box5620_13_gram104_right := by decide +kernel

theorem box5620_13_gram105_run : box5620_13_gram104_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram104_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram104_left

def box5620_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram104_left 0 0 3 9 (-129841901415784) false).map Grid.toRows)
def box5620_13_gram105_left : Option (Grid 12) := box5620_13_gram105_leftRows.map Grid.ofRows
theorem box5620_13_gram105_left_eq : splitChild? row5620Orientation.signs box5620_13_gram104_left 0 0 3 9 (-129841901415784) false = box5620_13_gram105_left := by decide +kernel

def box5620_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram104_left 0 0 3 9 (-129841901415784) true).map Grid.toRows)
def box5620_13_gram105_right : Option (Grid 12) := box5620_13_gram105_rightRows.map Grid.ofRows
theorem box5620_13_gram105_right_eq : splitChild? row5620Orientation.signs box5620_13_gram104_left 0 0 3 9 (-129841901415784) true = box5620_13_gram105_right := by decide +kernel

def box5620_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram105_left.bind (run row5620Orientation.signs 2 0x72639843))).map Grid.toRows)
def box5620_13_gram106_run0 : Option (Grid 12) := box5620_13_gram106_run0Rows.map Grid.ofRows
theorem box5620_13_gram106_run0_eq : (box5620_13_gram105_left.bind (run row5620Orientation.signs 2 0x72639843)) = box5620_13_gram106_run0 := by decide +kernel

theorem box5620_13_gram106_run : box5620_13_gram105_left.bind (run row5620Orientation.signs 2 0x72639843) = box5620_13_gram106_run0 :=
  box5620_13_gram106_run0_eq

def box5620_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram106_run0 0 0 7 9 (-73001715535640) false).map Grid.toRows)
def box5620_13_gram106_left : Option (Grid 12) := box5620_13_gram106_leftRows.map Grid.ofRows
theorem box5620_13_gram106_left_eq : splitChild? row5620Orientation.signs box5620_13_gram106_run0 0 0 7 9 (-73001715535640) false = box5620_13_gram106_left := by decide +kernel

def box5620_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram106_run0 0 0 7 9 (-73001715535640) true).map Grid.toRows)
def box5620_13_gram106_right : Option (Grid 12) := box5620_13_gram106_rightRows.map Grid.ofRows
theorem box5620_13_gram106_right_eq : splitChild? row5620Orientation.signs box5620_13_gram106_run0 0 0 7 9 (-73001715535640) true = box5620_13_gram106_right := by decide +kernel

def box5620_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram106_left.bind (run row5620Orientation.signs 1 0x9173))).map Grid.toRows)
def box5620_13_gram107_run0 : Option (Grid 12) := box5620_13_gram107_run0Rows.map Grid.ofRows
theorem box5620_13_gram107_run0_eq : (box5620_13_gram106_left.bind (run row5620Orientation.signs 1 0x9173)) = box5620_13_gram107_run0 := by decide +kernel

theorem box5620_13_gram107_run : box5620_13_gram106_left.bind (run row5620Orientation.signs 1 0x9173) = box5620_13_gram107_run0 :=
  box5620_13_gram107_run0_eq

def box5620_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram107_run0 0 0 1 9 (67609620450844) false).map Grid.toRows)
def box5620_13_gram107_left : Option (Grid 12) := box5620_13_gram107_leftRows.map Grid.ofRows
theorem box5620_13_gram107_left_eq : splitChild? row5620Orientation.signs box5620_13_gram107_run0 0 0 1 9 (67609620450844) false = box5620_13_gram107_left := by decide +kernel

def box5620_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram107_run0 0 0 1 9 (67609620450844) true).map Grid.toRows)
def box5620_13_gram107_right : Option (Grid 12) := box5620_13_gram107_rightRows.map Grid.ofRows
theorem box5620_13_gram107_right_eq : splitChild? row5620Orientation.signs box5620_13_gram107_run0 0 0 1 9 (67609620450844) true = box5620_13_gram107_right := by decide +kernel

theorem box5620_13_gram108_run : box5620_13_gram107_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram107_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram107_left

def box5620_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram107_left 0 0 3 9 (-169400943625679) false).map Grid.toRows)
def box5620_13_gram108_left : Option (Grid 12) := box5620_13_gram108_leftRows.map Grid.ofRows
theorem box5620_13_gram108_left_eq : splitChild? row5620Orientation.signs box5620_13_gram107_left 0 0 3 9 (-169400943625679) false = box5620_13_gram108_left := by decide +kernel

def box5620_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram107_left 0 0 3 9 (-169400943625679) true).map Grid.toRows)
def box5620_13_gram108_right : Option (Grid 12) := box5620_13_gram108_rightRows.map Grid.ofRows
theorem box5620_13_gram108_right_eq : splitChild? row5620Orientation.signs box5620_13_gram107_left 0 0 3 9 (-169400943625679) true = box5620_13_gram108_right := by decide +kernel

def box5620_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram108_right.bind (run row5620Orientation.signs 2 0x83969063))).map Grid.toRows)
def box5620_13_gram110_run0 : Option (Grid 12) := box5620_13_gram110_run0Rows.map Grid.ofRows
theorem box5620_13_gram110_run0_eq : (box5620_13_gram108_right.bind (run row5620Orientation.signs 2 0x83969063)) = box5620_13_gram110_run0 := by decide +kernel

theorem box5620_13_gram110_run : box5620_13_gram108_right.bind (run row5620Orientation.signs 2 0x83969063) = box5620_13_gram110_run0 :=
  box5620_13_gram110_run0_eq

def box5620_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram110_run0 0 0 7 9 (-95661427252296) false).map Grid.toRows)
def box5620_13_gram110_left : Option (Grid 12) := box5620_13_gram110_leftRows.map Grid.ofRows
theorem box5620_13_gram110_left_eq : splitChild? row5620Orientation.signs box5620_13_gram110_run0 0 0 7 9 (-95661427252296) false = box5620_13_gram110_left := by decide +kernel

def box5620_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram110_run0 0 0 7 9 (-95661427252296) true).map Grid.toRows)
def box5620_13_gram110_right : Option (Grid 12) := box5620_13_gram110_rightRows.map Grid.ofRows
theorem box5620_13_gram110_right_eq : splitChild? row5620Orientation.signs box5620_13_gram110_run0 0 0 7 9 (-95661427252296) true = box5620_13_gram110_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
