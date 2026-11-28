module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12133_13_start : Option (Grid 12) := box12133_13_startRows.map Grid.ofRows
theorem box12133_13_start_eq : (some (angleStart row12133Pattern row12133Cuts (208590549928640, 208959985835573))) = box12133_13_start := by decide +kernel

def box12133_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173))).map Grid.toRows)
def box12133_13_gram0_run0 : Option (Grid 12) := box12133_13_gram0_run0Rows.map Grid.ofRows
theorem box12133_13_gram0_run0_eq : (box12133_13_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173)) = box12133_13_gram0_run0 := by decide +kernel

theorem box12133_13_gram0_run : box12133_13_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173) = box12133_13_gram0_run0 :=
  box12133_13_gram0_run0_eq

def box12133_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram0_run0 0 0 1 10 (118321138968950) false).map Grid.toRows)
def box12133_13_gram0_left : Option (Grid 12) := box12133_13_gram0_leftRows.map Grid.ofRows
theorem box12133_13_gram0_left_eq : splitChild? row12133Orientation.signs box12133_13_gram0_run0 0 0 1 10 (118321138968950) false = box12133_13_gram0_left := by decide +kernel

def box12133_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram0_run0 0 0 1 10 (118321138968950) true).map Grid.toRows)
def box12133_13_gram0_right : Option (Grid 12) := box12133_13_gram0_rightRows.map Grid.ofRows
theorem box12133_13_gram0_right_eq : splitChild? row12133Orientation.signs box12133_13_gram0_run0 0 0 1 10 (118321138968950) true = box12133_13_gram0_right := by decide +kernel

theorem box12133_13_gram1_run : box12133_13_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram0_left

def box12133_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram0_left 0 0 1 8 (120321873988820) false).map Grid.toRows)
def box12133_13_gram1_left : Option (Grid 12) := box12133_13_gram1_leftRows.map Grid.ofRows
theorem box12133_13_gram1_left_eq : splitChild? row12133Orientation.signs box12133_13_gram0_left 0 0 1 8 (120321873988820) false = box12133_13_gram1_left := by decide +kernel

def box12133_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram0_left 0 0 1 8 (120321873988820) true).map Grid.toRows)
def box12133_13_gram1_right : Option (Grid 12) := box12133_13_gram1_rightRows.map Grid.ofRows
theorem box12133_13_gram1_right_eq : splitChild? row12133Orientation.signs box12133_13_gram0_left 0 0 1 8 (120321873988820) true = box12133_13_gram1_right := by decide +kernel

theorem box12133_13_gram2_run : box12133_13_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram1_left

def box12133_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram1_left 0 0 4 8 (103107571433114) false).map Grid.toRows)
def box12133_13_gram2_left : Option (Grid 12) := box12133_13_gram2_leftRows.map Grid.ofRows
theorem box12133_13_gram2_left_eq : splitChild? row12133Orientation.signs box12133_13_gram1_left 0 0 4 8 (103107571433114) false = box12133_13_gram2_left := by decide +kernel

def box12133_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram1_left 0 0 4 8 (103107571433114) true).map Grid.toRows)
def box12133_13_gram2_right : Option (Grid 12) := box12133_13_gram2_rightRows.map Grid.ofRows
theorem box12133_13_gram2_right_eq : splitChild? row12133Orientation.signs box12133_13_gram1_left 0 0 4 8 (103107571433114) true = box12133_13_gram2_right := by decide +kernel

def box12133_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_13_gram3_run0 : Option (Grid 12) := box12133_13_gram3_run0Rows.map Grid.ofRows
theorem box12133_13_gram3_run0_eq : (box12133_13_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_13_gram3_run0 := by decide +kernel

theorem box12133_13_gram3_run : box12133_13_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_13_gram3_run0 :=
  box12133_13_gram3_run0_eq

def box12133_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram3_run0 0 0 1 10 (73001715535639) false).map Grid.toRows)
def box12133_13_gram3_left : Option (Grid 12) := box12133_13_gram3_leftRows.map Grid.ofRows
theorem box12133_13_gram3_left_eq : splitChild? row12133Orientation.signs box12133_13_gram3_run0 0 0 1 10 (73001715535639) false = box12133_13_gram3_left := by decide +kernel

def box12133_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram3_run0 0 0 1 10 (73001715535639) true).map Grid.toRows)
def box12133_13_gram3_right : Option (Grid 12) := box12133_13_gram3_rightRows.map Grid.ofRows
theorem box12133_13_gram3_right_eq : splitChild? row12133Orientation.signs box12133_13_gram3_run0 0 0 1 10 (73001715535639) true = box12133_13_gram3_right := by decide +kernel

theorem box12133_13_gram29_run : box12133_13_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram3_right

def box12133_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram3_right 0 0 1 8 (76002818065444) false).map Grid.toRows)
def box12133_13_gram29_left : Option (Grid 12) := box12133_13_gram29_leftRows.map Grid.ofRows
theorem box12133_13_gram29_left_eq : splitChild? row12133Orientation.signs box12133_13_gram3_right 0 0 1 8 (76002818065444) false = box12133_13_gram29_left := by decide +kernel

def box12133_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram3_right 0 0 1 8 (76002818065444) true).map Grid.toRows)
def box12133_13_gram29_right : Option (Grid 12) := box12133_13_gram29_rightRows.map Grid.ofRows
theorem box12133_13_gram29_right_eq : splitChild? row12133Orientation.signs box12133_13_gram3_right 0 0 1 8 (76002818065444) true = box12133_13_gram29_right := by decide +kernel

theorem box12133_13_gram85_run : box12133_13_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram1_right

def box12133_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram1_right 0 0 4 8 (103107571433114) false).map Grid.toRows)
def box12133_13_gram85_left : Option (Grid 12) := box12133_13_gram85_leftRows.map Grid.ofRows
theorem box12133_13_gram85_left_eq : splitChild? row12133Orientation.signs box12133_13_gram1_right 0 0 4 8 (103107571433114) false = box12133_13_gram85_left := by decide +kernel

def box12133_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram1_right 0 0 4 8 (103107571433114) true).map Grid.toRows)
def box12133_13_gram85_right : Option (Grid 12) := box12133_13_gram85_rightRows.map Grid.ofRows
theorem box12133_13_gram85_right_eq : splitChild? row12133Orientation.signs box12133_13_gram1_right 0 0 4 8 (103107571433114) true = box12133_13_gram85_right := by decide +kernel

theorem box12133_13_gram86_run : box12133_13_gram85_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram85_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram85_left

def box12133_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram85_left 0 0 1 10 (73001715535639) false).map Grid.toRows)
def box12133_13_gram86_left : Option (Grid 12) := box12133_13_gram86_leftRows.map Grid.ofRows
theorem box12133_13_gram86_left_eq : splitChild? row12133Orientation.signs box12133_13_gram85_left 0 0 1 10 (73001715535639) false = box12133_13_gram86_left := by decide +kernel

def box12133_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram85_left 0 0 1 10 (73001715535639) true).map Grid.toRows)
def box12133_13_gram86_right : Option (Grid 12) := box12133_13_gram86_rightRows.map Grid.ofRows
theorem box12133_13_gram86_right_eq : splitChild? row12133Orientation.signs box12133_13_gram85_left 0 0 1 10 (73001715535639) true = box12133_13_gram86_right := by decide +kernel

theorem box12133_13_gram87_run : box12133_13_gram86_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram86_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram86_left

def box12133_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram86_left 0 0 1 8 (164640929912196) false).map Grid.toRows)
def box12133_13_gram87_left : Option (Grid 12) := box12133_13_gram87_leftRows.map Grid.ofRows
theorem box12133_13_gram87_left_eq : splitChild? row12133Orientation.signs box12133_13_gram86_left 0 0 1 8 (164640929912196) false = box12133_13_gram87_left := by decide +kernel

def box12133_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram86_left 0 0 1 8 (164640929912196) true).map Grid.toRows)
def box12133_13_gram87_right : Option (Grid 12) := box12133_13_gram87_rightRows.map Grid.ofRows
theorem box12133_13_gram87_right_eq : splitChild? row12133Orientation.signs box12133_13_gram86_left 0 0 1 8 (164640929912196) true = box12133_13_gram87_right := by decide +kernel

theorem box12133_13_gram88_run : box12133_13_gram87_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram87_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram87_left

def box12133_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram87_left 0 0 4 8 (65394931767721) false).map Grid.toRows)
def box12133_13_gram88_left : Option (Grid 12) := box12133_13_gram88_leftRows.map Grid.ofRows
theorem box12133_13_gram88_left_eq : splitChild? row12133Orientation.signs box12133_13_gram87_left 0 0 4 8 (65394931767721) false = box12133_13_gram88_left := by decide +kernel

def box12133_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram87_left 0 0 4 8 (65394931767721) true).map Grid.toRows)
def box12133_13_gram88_right : Option (Grid 12) := box12133_13_gram88_rightRows.map Grid.ofRows
theorem box12133_13_gram88_right_eq : splitChild? row12133Orientation.signs box12133_13_gram87_left 0 0 4 8 (65394931767721) true = box12133_13_gram88_right := by decide +kernel

def box12133_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram88_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
def box12133_13_gram89_run0 : Option (Grid 12) := box12133_13_gram89_run0Rows.map Grid.ofRows
theorem box12133_13_gram89_run0_eq : (box12133_13_gram88_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_13_gram89_run0 := by decide +kernel

theorem box12133_13_gram89_run : box12133_13_gram88_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_13_gram89_run0 :=
  box12133_13_gram89_run0_eq

def box12133_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_run0 0 0 1 10 (50342003818983) false).map Grid.toRows)
def box12133_13_gram89_left : Option (Grid 12) := box12133_13_gram89_leftRows.map Grid.ofRows
theorem box12133_13_gram89_left_eq : splitChild? row12133Orientation.signs box12133_13_gram89_run0 0 0 1 10 (50342003818983) false = box12133_13_gram89_left := by decide +kernel

def box12133_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_run0 0 0 1 10 (50342003818983) true).map Grid.toRows)
def box12133_13_gram89_right : Option (Grid 12) := box12133_13_gram89_rightRows.map Grid.ofRows
theorem box12133_13_gram89_right_eq : splitChild? row12133Orientation.signs box12133_13_gram89_run0 0 0 1 10 (50342003818983) true = box12133_13_gram89_right := by decide +kernel

def box12133_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram87_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_13_gram151_run0 : Option (Grid 12) := box12133_13_gram151_run0Rows.map Grid.ofRows
theorem box12133_13_gram151_run0_eq : (box12133_13_gram87_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_13_gram151_run0 := by decide +kernel

theorem box12133_13_gram151_run : box12133_13_gram87_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_13_gram151_run0 :=
  box12133_13_gram151_run0_eq

def box12133_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram151_run0 0 0 4 8 (68705863455967) false).map Grid.toRows)
def box12133_13_gram151_left : Option (Grid 12) := box12133_13_gram151_leftRows.map Grid.ofRows
theorem box12133_13_gram151_left_eq : splitChild? row12133Orientation.signs box12133_13_gram151_run0 0 0 4 8 (68705863455967) false = box12133_13_gram151_left := by decide +kernel

def box12133_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram151_run0 0 0 4 8 (68705863455967) true).map Grid.toRows)
def box12133_13_gram151_right : Option (Grid 12) := box12133_13_gram151_rightRows.map Grid.ofRows
theorem box12133_13_gram151_right_eq : splitChild? row12133Orientation.signs box12133_13_gram151_run0 0 0 4 8 (68705863455967) true = box12133_13_gram151_right := by decide +kernel

def box12133_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram151_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
def box12133_13_gram163_run0 : Option (Grid 12) := box12133_13_gram163_run0Rows.map Grid.ofRows
theorem box12133_13_gram163_run0_eq : (box12133_13_gram151_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_13_gram163_run0 := by decide +kernel

theorem box12133_13_gram163_run : box12133_13_gram151_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_13_gram163_run0 :=
  box12133_13_gram163_run0_eq

def box12133_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram163_run0 0 0 1 10 (50342003818983) false).map Grid.toRows)
def box12133_13_gram163_left : Option (Grid 12) := box12133_13_gram163_leftRows.map Grid.ofRows
theorem box12133_13_gram163_left_eq : splitChild? row12133Orientation.signs box12133_13_gram163_run0 0 0 1 10 (50342003818983) false = box12133_13_gram163_left := by decide +kernel

def box12133_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram163_run0 0 0 1 10 (50342003818983) true).map Grid.toRows)
def box12133_13_gram163_right : Option (Grid 12) := box12133_13_gram163_rightRows.map Grid.ofRows
theorem box12133_13_gram163_right_eq : splitChild? row12133Orientation.signs box12133_13_gram163_run0 0 0 1 10 (50342003818983) true = box12133_13_gram163_right := by decide +kernel

theorem box12133_13_gram196_run : box12133_13_gram86_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram86_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram86_right

def box12133_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram86_right 0 0 1 8 (164640929912196) false).map Grid.toRows)
def box12133_13_gram196_left : Option (Grid 12) := box12133_13_gram196_leftRows.map Grid.ofRows
theorem box12133_13_gram196_left_eq : splitChild? row12133Orientation.signs box12133_13_gram86_right 0 0 1 8 (164640929912196) false = box12133_13_gram196_left := by decide +kernel

def box12133_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram86_right 0 0 1 8 (164640929912196) true).map Grid.toRows)
def box12133_13_gram196_right : Option (Grid 12) := box12133_13_gram196_rightRows.map Grid.ofRows
theorem box12133_13_gram196_right_eq : splitChild? row12133Orientation.signs box12133_13_gram86_right 0 0 1 8 (164640929912196) true = box12133_13_gram196_right := by decide +kernel

def box12133_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_13_gram262_run0 : Option (Grid 12) := box12133_13_gram262_run0Rows.map Grid.ofRows
theorem box12133_13_gram262_run0_eq : (box12133_13_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_13_gram262_run0 := by decide +kernel

theorem box12133_13_gram262_run : box12133_13_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_13_gram262_run0 :=
  box12133_13_gram262_run0_eq

def box12133_13_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_run0 0 0 1 8 (120321873988820) false).map Grid.toRows)
def box12133_13_gram262_left : Option (Grid 12) := box12133_13_gram262_leftRows.map Grid.ofRows
theorem box12133_13_gram262_left_eq : splitChild? row12133Orientation.signs box12133_13_gram262_run0 0 0 1 8 (120321873988820) false = box12133_13_gram262_left := by decide +kernel

def box12133_13_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_run0 0 0 1 8 (120321873988820) true).map Grid.toRows)
def box12133_13_gram262_right : Option (Grid 12) := box12133_13_gram262_rightRows.map Grid.ofRows
theorem box12133_13_gram262_right_eq : splitChild? row12133Orientation.signs box12133_13_gram262_run0 0 0 1 8 (120321873988820) true = box12133_13_gram262_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
