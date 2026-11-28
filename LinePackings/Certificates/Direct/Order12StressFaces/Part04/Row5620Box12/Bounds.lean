module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box5620_12_start : Option (Grid 12) := box5620_12_startRows.map Grid.ofRows
theorem box5620_12_start_eq : (some (angleStart row5620Pattern row5620Cuts (208221114021707, 208590549928640))) = box5620_12_start := by decide +kernel

def box5620_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_start.bind (run row5620Orientation.signs 6 0x326121303210326121306592))).map Grid.toRows)
def box5620_12_gram0_run0 : Option (Grid 12) := box5620_12_gram0_run0Rows.map Grid.ofRows
theorem box5620_12_gram0_run0_eq : (box5620_12_start.bind (run row5620Orientation.signs 6 0x326121303210326121306592)) = box5620_12_gram0_run0 := by decide +kernel

theorem box5620_12_gram0_run : box5620_12_start.bind (run row5620Orientation.signs 6 0x326121303210326121306592) = box5620_12_gram0_run0 :=
  box5620_12_gram0_run0_eq

def box5620_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram0_run0 0 0 7 9 (-117589355706549) false).map Grid.toRows)
def box5620_12_gram0_left : Option (Grid 12) := box5620_12_gram0_leftRows.map Grid.ofRows
theorem box5620_12_gram0_left_eq : splitChild? row5620Orientation.signs box5620_12_gram0_run0 0 0 7 9 (-117589355706549) false = box5620_12_gram0_left := by decide +kernel

def box5620_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram0_run0 0 0 7 9 (-117589355706549) true).map Grid.toRows)
def box5620_12_gram0_right : Option (Grid 12) := box5620_12_gram0_rightRows.map Grid.ofRows
theorem box5620_12_gram0_right_eq : splitChild? row5620Orientation.signs box5620_12_gram0_run0 0 0 7 9 (-117589355706549) true = box5620_12_gram0_right := by decide +kernel

def box5620_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram0_left.bind (run row5620Orientation.signs 8 0x3210826391622130321093623261213032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_12_gram1_run0 : Option (Grid 12) := box5620_12_gram1_run0Rows.map Grid.ofRows
theorem box5620_12_gram1_run0_eq : (box5620_12_gram0_left.bind (run row5620Orientation.signs 8 0x3210826391622130321093623261213032106032326121303210326121303210326121303210326121303210)) = box5620_12_gram1_run0 := by decide +kernel

def box5620_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram1_run0.bind (run row5620Orientation.signs 8 0x32108263916221303210936232612130321060323261213032103261))).map Grid.toRows)
def box5620_12_gram1_run8 : Option (Grid 12) := box5620_12_gram1_run8Rows.map Grid.ofRows
theorem box5620_12_gram1_run8_eq : (box5620_12_gram1_run0.bind (run row5620Orientation.signs 8 0x32108263916221303210936232612130321060323261213032103261)) = box5620_12_gram1_run8 := by decide +kernel

def box5620_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram1_run8.bind (run row5620Orientation.signs 6 0x321082639162213032109362))).map Grid.toRows)
def box5620_12_gram1_run16 : Option (Grid 12) := box5620_12_gram1_run16Rows.map Grid.ofRows
theorem box5620_12_gram1_run16_eq : (box5620_12_gram1_run8.bind (run row5620Orientation.signs 6 0x321082639162213032109362)) = box5620_12_gram1_run16 := by decide +kernel

theorem box5620_12_gram1_run : box5620_12_gram0_left.bind (run row5620Orientation.signs 22 0x3210826391622130321093623261213032106032326121303210326121303210326121303210326121303210) = box5620_12_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x3210826391622130321093623261213032106032326121303210326121303210326121303210326121303210 box5620_12_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x32108263916221303210936232612130321060323261213032103261 box5620_12_gram1_run8_eq (box5620_12_gram1_run16_eq))

def box5620_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram1_run16 0 0 1 9 (108546625882130) false).map Grid.toRows)
def box5620_12_gram1_left : Option (Grid 12) := box5620_12_gram1_leftRows.map Grid.ofRows
theorem box5620_12_gram1_left_eq : splitChild? row5620Orientation.signs box5620_12_gram1_run16 0 0 1 9 (108546625882130) false = box5620_12_gram1_left := by decide +kernel

def box5620_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram1_run16 0 0 1 9 (108546625882130) true).map Grid.toRows)
def box5620_12_gram1_right : Option (Grid 12) := box5620_12_gram1_rightRows.map Grid.ofRows
theorem box5620_12_gram1_right_eq : splitChild? row5620Orientation.signs box5620_12_gram1_run16 0 0 1 9 (108546625882130) true = box5620_12_gram1_right := by decide +kernel

theorem box5620_12_gram2_run : box5620_12_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram1_left

def box5620_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram1_left 0 0 3 9 (-129540102370058) false).map Grid.toRows)
def box5620_12_gram2_left : Option (Grid 12) := box5620_12_gram2_leftRows.map Grid.ofRows
theorem box5620_12_gram2_left_eq : splitChild? row5620Orientation.signs box5620_12_gram1_left 0 0 3 9 (-129540102370058) false = box5620_12_gram2_left := by decide +kernel

def box5620_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram1_left 0 0 3 9 (-129540102370058) true).map Grid.toRows)
def box5620_12_gram2_right : Option (Grid 12) := box5620_12_gram2_rightRows.map Grid.ofRows
theorem box5620_12_gram2_right_eq : splitChild? row5620Orientation.signs box5620_12_gram1_left 0 0 3 9 (-129540102370058) true = box5620_12_gram2_right := by decide +kernel

def box5620_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_12_gram3_run0 : Option (Grid 12) := box5620_12_gram3_run0Rows.map Grid.ofRows
theorem box5620_12_gram3_run0_eq : (box5620_12_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_12_gram3_run0 := by decide +kernel

theorem box5620_12_gram3_run : box5620_12_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_12_gram3_run0 :=
  box5620_12_gram3_run0_eq

def box5620_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram3_run0 0 0 7 9 (-163089952817595) false).map Grid.toRows)
def box5620_12_gram3_left : Option (Grid 12) := box5620_12_gram3_leftRows.map Grid.ofRows
theorem box5620_12_gram3_left_eq : splitChild? row5620Orientation.signs box5620_12_gram3_run0 0 0 7 9 (-163089952817595) false = box5620_12_gram3_left := by decide +kernel

def box5620_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram3_run0 0 0 7 9 (-163089952817595) true).map Grid.toRows)
def box5620_12_gram3_right : Option (Grid 12) := box5620_12_gram3_rightRows.map Grid.ofRows
theorem box5620_12_gram3_right_eq : splitChild? row5620Orientation.signs box5620_12_gram3_run0 0 0 7 9 (-163089952817595) true = box5620_12_gram3_right := by decide +kernel

theorem box5620_12_gram4_run : box5620_12_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram3_left

def box5620_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram3_left 0 0 1 9 (67567393683294) false).map Grid.toRows)
def box5620_12_gram4_left : Option (Grid 12) := box5620_12_gram4_leftRows.map Grid.ofRows
theorem box5620_12_gram4_left_eq : splitChild? row5620Orientation.signs box5620_12_gram3_left 0 0 1 9 (67567393683294) false = box5620_12_gram4_left := by decide +kernel

def box5620_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram3_left 0 0 1 9 (67567393683294) true).map Grid.toRows)
def box5620_12_gram4_right : Option (Grid 12) := box5620_12_gram4_rightRows.map Grid.ofRows
theorem box5620_12_gram4_right_eq : splitChild? row5620Orientation.signs box5620_12_gram3_left 0 0 1 9 (67567393683294) true = box5620_12_gram4_right := by decide +kernel

theorem box5620_12_gram5_run : box5620_12_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram4_left

def box5620_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram4_left 0 0 3 9 (-169065326149349) false).map Grid.toRows)
def box5620_12_gram5_left : Option (Grid 12) := box5620_12_gram5_leftRows.map Grid.ofRows
theorem box5620_12_gram5_left_eq : splitChild? row5620Orientation.signs box5620_12_gram4_left 0 0 3 9 (-169065326149349) false = box5620_12_gram5_left := by decide +kernel

def box5620_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram4_left 0 0 3 9 (-169065326149349) true).map Grid.toRows)
def box5620_12_gram5_right : Option (Grid 12) := box5620_12_gram5_rightRows.map Grid.ofRows
theorem box5620_12_gram5_right_eq : splitChild? row5620Orientation.signs box5620_12_gram4_left 0 0 3 9 (-169065326149349) true = box5620_12_gram5_right := by decide +kernel

def box5620_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693))).map Grid.toRows)
def box5620_12_gram7_run0 : Option (Grid 12) := box5620_12_gram7_run0Rows.map Grid.ofRows
theorem box5620_12_gram7_run0_eq : (box5620_12_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693)) = box5620_12_gram7_run0 := by decide +kernel

theorem box5620_12_gram7_run : box5620_12_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693) = box5620_12_gram7_run0 :=
  box5620_12_gram7_run0_eq

def box5620_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram7_run0 0 0 7 9 (-185840251373118) false).map Grid.toRows)
def box5620_12_gram7_left : Option (Grid 12) := box5620_12_gram7_leftRows.map Grid.ofRows
theorem box5620_12_gram7_left_eq : splitChild? row5620Orientation.signs box5620_12_gram7_run0 0 0 7 9 (-185840251373118) false = box5620_12_gram7_left := by decide +kernel

def box5620_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram7_run0 0 0 7 9 (-185840251373118) true).map Grid.toRows)
def box5620_12_gram7_right : Option (Grid 12) := box5620_12_gram7_rightRows.map Grid.ofRows
theorem box5620_12_gram7_right_eq : splitChild? row5620Orientation.signs box5620_12_gram7_run0 0 0 7 9 (-185840251373118) true = box5620_12_gram7_right := by decide +kernel

def box5620_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_12_gram45_run0 : Option (Grid 12) := box5620_12_gram45_run0Rows.map Grid.ofRows
theorem box5620_12_gram45_run0_eq : (box5620_12_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_12_gram45_run0 := by decide +kernel

theorem box5620_12_gram45_run : box5620_12_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_12_gram45_run0 :=
  box5620_12_gram45_run0_eq

def box5620_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram45_run0 0 0 1 9 (67567393683294) false).map Grid.toRows)
def box5620_12_gram45_left : Option (Grid 12) := box5620_12_gram45_leftRows.map Grid.ofRows
theorem box5620_12_gram45_left_eq : splitChild? row5620Orientation.signs box5620_12_gram45_run0 0 0 1 9 (67567393683294) false = box5620_12_gram45_left := by decide +kernel

def box5620_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram45_run0 0 0 1 9 (67567393683294) true).map Grid.toRows)
def box5620_12_gram45_right : Option (Grid 12) := box5620_12_gram45_rightRows.map Grid.ofRows
theorem box5620_12_gram45_right_eq : splitChild? row5620Orientation.signs box5620_12_gram45_run0 0 0 1 9 (67567393683294) true = box5620_12_gram45_right := by decide +kernel

theorem box5620_12_gram46_run : box5620_12_gram45_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram45_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram45_left

def box5620_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram45_left 0 0 3 9 (-169065326149349) false).map Grid.toRows)
def box5620_12_gram46_left : Option (Grid 12) := box5620_12_gram46_leftRows.map Grid.ofRows
theorem box5620_12_gram46_left_eq : splitChild? row5620Orientation.signs box5620_12_gram45_left 0 0 3 9 (-169065326149349) false = box5620_12_gram46_left := by decide +kernel

def box5620_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram45_left 0 0 3 9 (-169065326149349) true).map Grid.toRows)
def box5620_12_gram46_right : Option (Grid 12) := box5620_12_gram46_rightRows.map Grid.ofRows
theorem box5620_12_gram46_right_eq : splitChild? row5620Orientation.signs box5620_12_gram45_left 0 0 3 9 (-169065326149349) true = box5620_12_gram46_right := by decide +kernel

def box5620_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram46_right.bind (run row5620Orientation.signs 1 0x8396))).map Grid.toRows)
def box5620_12_gram48_run0 : Option (Grid 12) := box5620_12_gram48_run0Rows.map Grid.ofRows
theorem box5620_12_gram48_run0_eq : (box5620_12_gram46_right.bind (run row5620Orientation.signs 1 0x8396)) = box5620_12_gram48_run0 := by decide +kernel

theorem box5620_12_gram48_run : box5620_12_gram46_right.bind (run row5620Orientation.signs 1 0x8396) = box5620_12_gram48_run0 :=
  box5620_12_gram48_run0_eq

def box5620_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram48_run0 0 0 7 9 (-140339654262072) false).map Grid.toRows)
def box5620_12_gram48_left : Option (Grid 12) := box5620_12_gram48_leftRows.map Grid.ofRows
theorem box5620_12_gram48_left_eq : splitChild? row5620Orientation.signs box5620_12_gram48_run0 0 0 7 9 (-140339654262072) false = box5620_12_gram48_left := by decide +kernel

def box5620_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram48_run0 0 0 7 9 (-140339654262072) true).map Grid.toRows)
def box5620_12_gram48_right : Option (Grid 12) := box5620_12_gram48_rightRows.map Grid.ofRows
theorem box5620_12_gram48_right_eq : splitChild? row5620Orientation.signs box5620_12_gram48_run0 0 0 7 9 (-140339654262072) true = box5620_12_gram48_right := by decide +kernel

def box5620_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram0_right.bind (run row5620Orientation.signs 8 0x8263936232102130321032612130321091623261213032103261213032106032326121303210326121303210))).map Grid.toRows)
def box5620_12_gram104_run0 : Option (Grid 12) := box5620_12_gram104_run0Rows.map Grid.ofRows
theorem box5620_12_gram104_run0_eq : (box5620_12_gram0_right.bind (run row5620Orientation.signs 8 0x8263936232102130321032612130321091623261213032103261213032106032326121303210326121303210)) = box5620_12_gram104_run0 := by decide +kernel

def box5620_12_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram104_run0.bind (run row5620Orientation.signs 8 0x82639362321021303210326121303210916232612130321032612130))).map Grid.toRows)
def box5620_12_gram104_run8 : Option (Grid 12) := box5620_12_gram104_run8Rows.map Grid.ofRows
theorem box5620_12_gram104_run8_eq : (box5620_12_gram104_run0.bind (run row5620Orientation.signs 8 0x82639362321021303210326121303210916232612130321032612130)) = box5620_12_gram104_run8 := by decide +kernel

def box5620_12_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram104_run8.bind (run row5620Orientation.signs 6 0x826393623210213032103261))).map Grid.toRows)
def box5620_12_gram104_run16 : Option (Grid 12) := box5620_12_gram104_run16Rows.map Grid.ofRows
theorem box5620_12_gram104_run16_eq : (box5620_12_gram104_run8.bind (run row5620Orientation.signs 6 0x826393623210213032103261)) = box5620_12_gram104_run16 := by decide +kernel

theorem box5620_12_gram104_run : box5620_12_gram0_right.bind (run row5620Orientation.signs 22 0x8263936232102130321032612130321091623261213032103261213032106032326121303210326121303210) = box5620_12_gram104_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x8263936232102130321032612130321091623261213032103261213032106032326121303210326121303210 box5620_12_gram104_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x82639362321021303210326121303210916232612130321032612130 box5620_12_gram104_run8_eq (box5620_12_gram104_run16_eq))

def box5620_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram104_run16 0 0 1 9 (108546625882130) false).map Grid.toRows)
def box5620_12_gram104_left : Option (Grid 12) := box5620_12_gram104_leftRows.map Grid.ofRows
theorem box5620_12_gram104_left_eq : splitChild? row5620Orientation.signs box5620_12_gram104_run16 0 0 1 9 (108546625882130) false = box5620_12_gram104_left := by decide +kernel

def box5620_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram104_run16 0 0 1 9 (108546625882130) true).map Grid.toRows)
def box5620_12_gram104_right : Option (Grid 12) := box5620_12_gram104_rightRows.map Grid.ofRows
theorem box5620_12_gram104_right_eq : splitChild? row5620Orientation.signs box5620_12_gram104_run16 0 0 1 9 (108546625882130) true = box5620_12_gram104_right := by decide +kernel

theorem box5620_12_gram105_run : box5620_12_gram104_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram104_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram104_left

def box5620_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram104_left 0 0 3 9 (-129540102370058) false).map Grid.toRows)
def box5620_12_gram105_left : Option (Grid 12) := box5620_12_gram105_leftRows.map Grid.ofRows
theorem box5620_12_gram105_left_eq : splitChild? row5620Orientation.signs box5620_12_gram104_left 0 0 3 9 (-129540102370058) false = box5620_12_gram105_left := by decide +kernel

def box5620_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram104_left 0 0 3 9 (-129540102370058) true).map Grid.toRows)
def box5620_12_gram105_right : Option (Grid 12) := box5620_12_gram105_rightRows.map Grid.ofRows
theorem box5620_12_gram105_right_eq : splitChild? row5620Orientation.signs box5620_12_gram104_left 0 0 3 9 (-129540102370058) true = box5620_12_gram105_right := by decide +kernel

def box5620_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram105_left.bind (run row5620Orientation.signs 2 0x72639843))).map Grid.toRows)
def box5620_12_gram106_run0 : Option (Grid 12) := box5620_12_gram106_run0Rows.map Grid.ofRows
theorem box5620_12_gram106_run0_eq : (box5620_12_gram105_left.bind (run row5620Orientation.signs 2 0x72639843)) = box5620_12_gram106_run0 := by decide +kernel

theorem box5620_12_gram106_run : box5620_12_gram105_left.bind (run row5620Orientation.signs 2 0x72639843) = box5620_12_gram106_run0 :=
  box5620_12_gram106_run0_eq

def box5620_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram106_run0 0 0 7 9 (-72088758595504) false).map Grid.toRows)
def box5620_12_gram106_left : Option (Grid 12) := box5620_12_gram106_leftRows.map Grid.ofRows
theorem box5620_12_gram106_left_eq : splitChild? row5620Orientation.signs box5620_12_gram106_run0 0 0 7 9 (-72088758595504) false = box5620_12_gram106_left := by decide +kernel

def box5620_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram106_run0 0 0 7 9 (-72088758595504) true).map Grid.toRows)
def box5620_12_gram106_right : Option (Grid 12) := box5620_12_gram106_rightRows.map Grid.ofRows
theorem box5620_12_gram106_right_eq : splitChild? row5620Orientation.signs box5620_12_gram106_run0 0 0 7 9 (-72088758595504) true = box5620_12_gram106_right := by decide +kernel

theorem box5620_12_gram107_run : box5620_12_gram106_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram106_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram106_left

def box5620_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram106_left 0 0 1 9 (67551030045803) false).map Grid.toRows)
def box5620_12_gram107_left : Option (Grid 12) := box5620_12_gram107_leftRows.map Grid.ofRows
theorem box5620_12_gram107_left_eq : splitChild? row5620Orientation.signs box5620_12_gram106_left 0 0 1 9 (67551030045803) false = box5620_12_gram107_left := by decide +kernel

def box5620_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram106_left 0 0 1 9 (67551030045803) true).map Grid.toRows)
def box5620_12_gram107_right : Option (Grid 12) := box5620_12_gram107_rightRows.map Grid.ofRows
theorem box5620_12_gram107_right_eq : splitChild? row5620Orientation.signs box5620_12_gram106_left 0 0 1 9 (67551030045803) true = box5620_12_gram107_right := by decide +kernel

theorem box5620_12_gram108_run : box5620_12_gram107_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram107_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram107_left

def box5620_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram107_left 0 0 3 9 (-169065326149349) false).map Grid.toRows)
def box5620_12_gram108_left : Option (Grid 12) := box5620_12_gram108_leftRows.map Grid.ofRows
theorem box5620_12_gram108_left_eq : splitChild? row5620Orientation.signs box5620_12_gram107_left 0 0 3 9 (-169065326149349) false = box5620_12_gram108_left := by decide +kernel

def box5620_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram107_left 0 0 3 9 (-169065326149349) true).map Grid.toRows)
def box5620_12_gram108_right : Option (Grid 12) := box5620_12_gram108_rightRows.map Grid.ofRows
theorem box5620_12_gram108_right_eq : splitChild? row5620Orientation.signs box5620_12_gram107_left 0 0 3 9 (-169065326149349) true = box5620_12_gram108_right := by decide +kernel

def box5620_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram108_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
def box5620_12_gram110_run0 : Option (Grid 12) := box5620_12_gram110_run0Rows.map Grid.ofRows
theorem box5620_12_gram110_run0_eq : (box5620_12_gram108_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_12_gram110_run0 := by decide +kernel

theorem box5620_12_gram110_run : box5620_12_gram108_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_12_gram110_run0 :=
  box5620_12_gram110_run0_eq

def box5620_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram110_run0 0 0 7 9 (-94839057151027) false).map Grid.toRows)
def box5620_12_gram110_left : Option (Grid 12) := box5620_12_gram110_leftRows.map Grid.ofRows
theorem box5620_12_gram110_left_eq : splitChild? row5620Orientation.signs box5620_12_gram110_run0 0 0 7 9 (-94839057151027) false = box5620_12_gram110_left := by decide +kernel

def box5620_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram110_run0 0 0 7 9 (-94839057151027) true).map Grid.toRows)
def box5620_12_gram110_right : Option (Grid 12) := box5620_12_gram110_rightRows.map Grid.ofRows
theorem box5620_12_gram110_right_eq : splitChild? row5620Orientation.signs box5620_12_gram110_run0 0 0 7 9 (-94839057151027) true = box5620_12_gram110_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
