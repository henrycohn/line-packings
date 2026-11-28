module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box6980_10_start : Option (Grid 12) := box6980_10_startRows.map Grid.ofRows
theorem box6980_10_start_eq : (some (angleStart row6980Pattern row6980Cuts (207482242207841, 207851678114774))) = box6980_10_start := by decide +kernel

def box6980_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_start.bind (run row6980Orientation.signs 1 0x9586))).map Grid.toRows)
def box6980_10_gram0_run0 : Option (Grid 12) := box6980_10_gram0_run0Rows.map Grid.ofRows
theorem box6980_10_gram0_run0_eq : (box6980_10_start.bind (run row6980Orientation.signs 1 0x9586)) = box6980_10_gram0_run0 := by decide +kernel

theorem box6980_10_gram0_run : box6980_10_start.bind (run row6980Orientation.signs 1 0x9586) = box6980_10_gram0_run0 :=
  box6980_10_gram0_run0_eq

def box6980_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram0_run0 0 0 1 5 (-35359697127343) false).map Grid.toRows)
def box6980_10_gram0_left : Option (Grid 12) := box6980_10_gram0_leftRows.map Grid.ofRows
theorem box6980_10_gram0_left_eq : splitChild? row6980Orientation.signs box6980_10_gram0_run0 0 0 1 5 (-35359697127343) false = box6980_10_gram0_left := by decide +kernel

def box6980_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram0_run0 0 0 1 5 (-35359697127343) true).map Grid.toRows)
def box6980_10_gram0_right : Option (Grid 12) := box6980_10_gram0_rightRows.map Grid.ofRows
theorem box6980_10_gram0_right_eq : splitChild? row6980Orientation.signs box6980_10_gram0_run0 0 0 1 5 (-35359697127343) true = box6980_10_gram0_right := by decide +kernel

def box6980_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram0_right.bind (run row6980Orientation.signs 8 0x7261762121303261321021303210326121303210326121303210326121303210547132612130))).map Grid.toRows)
def box6980_10_gram18_run0 : Option (Grid 12) := box6980_10_gram18_run0Rows.map Grid.ofRows
theorem box6980_10_gram18_run0_eq : (box6980_10_gram0_right.bind (run row6980Orientation.signs 8 0x7261762121303261321021303210326121303210326121303210326121303210547132612130)) = box6980_10_gram18_run0 := by decide +kernel

def box6980_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram18_run0.bind (run row6980Orientation.signs 8 0x72617621213032613210213032103261213032103261))).map Grid.toRows)
def box6980_10_gram18_run8 : Option (Grid 12) := box6980_10_gram18_run8Rows.map Grid.ofRows
theorem box6980_10_gram18_run8_eq : (box6980_10_gram18_run0.bind (run row6980Orientation.signs 8 0x72617621213032613210213032103261213032103261)) = box6980_10_gram18_run8 := by decide +kernel

def box6980_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram18_run8.bind (run row6980Orientation.signs 3 0x726176212130))).map Grid.toRows)
def box6980_10_gram18_run16 : Option (Grid 12) := box6980_10_gram18_run16Rows.map Grid.ofRows
theorem box6980_10_gram18_run16_eq : (box6980_10_gram18_run8.bind (run row6980Orientation.signs 3 0x726176212130)) = box6980_10_gram18_run16 := by decide +kernel

theorem box6980_10_gram18_run : box6980_10_gram0_right.bind (run row6980Orientation.signs 19 0x7261762121303261321021303210326121303210326121303210326121303210547132612130) = box6980_10_gram18_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x7261762121303261321021303210326121303210326121303210326121303210547132612130 box6980_10_gram18_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x72617621213032613210213032103261213032103261 box6980_10_gram18_run8_eq (box6980_10_gram18_run16_eq))

def box6980_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram18_run16 0 0 3 4 (113685203772148) false).map Grid.toRows)
def box6980_10_gram18_left : Option (Grid 12) := box6980_10_gram18_leftRows.map Grid.ofRows
theorem box6980_10_gram18_left_eq : splitChild? row6980Orientation.signs box6980_10_gram18_run16 0 0 3 4 (113685203772148) false = box6980_10_gram18_left := by decide +kernel

def box6980_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram18_run16 0 0 3 4 (113685203772148) true).map Grid.toRows)
def box6980_10_gram18_right : Option (Grid 12) := box6980_10_gram18_rightRows.map Grid.ofRows
theorem box6980_10_gram18_right_eq : splitChild? row6980Orientation.signs box6980_10_gram18_run16 0 0 3 4 (113685203772148) true = box6980_10_gram18_right := by decide +kernel

theorem box6980_10_gram19_run : box6980_10_gram18_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram18_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram18_left

def box6980_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram18_left 0 0 1 5 (26037421898433) false).map Grid.toRows)
def box6980_10_gram19_left : Option (Grid 12) := box6980_10_gram19_leftRows.map Grid.ofRows
theorem box6980_10_gram19_left_eq : splitChild? row6980Orientation.signs box6980_10_gram18_left 0 0 1 5 (26037421898433) false = box6980_10_gram19_left := by decide +kernel

def box6980_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram18_left 0 0 1 5 (26037421898433) true).map Grid.toRows)
def box6980_10_gram19_right : Option (Grid 12) := box6980_10_gram19_rightRows.map Grid.ofRows
theorem box6980_10_gram19_right_eq : splitChild? row6980Orientation.signs box6980_10_gram18_left 0 0 1 5 (26037421898433) true = box6980_10_gram19_right := by decide +kernel

theorem box6980_10_gram20_run : box6980_10_gram19_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram19_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram19_left

def box6980_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram19_left 0 0 3 5 (-77895372422534) false).map Grid.toRows)
def box6980_10_gram20_left : Option (Grid 12) := box6980_10_gram20_leftRows.map Grid.ofRows
theorem box6980_10_gram20_left_eq : splitChild? row6980Orientation.signs box6980_10_gram19_left 0 0 3 5 (-77895372422534) false = box6980_10_gram20_left := by decide +kernel

def box6980_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram19_left 0 0 3 5 (-77895372422534) true).map Grid.toRows)
def box6980_10_gram20_right : Option (Grid 12) := box6980_10_gram20_rightRows.map Grid.ofRows
theorem box6980_10_gram20_right_eq : splitChild? row6980Orientation.signs box6980_10_gram19_left 0 0 3 5 (-77895372422534) true = box6980_10_gram20_right := by decide +kernel

def box6980_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram20_left.bind (run row6980Orientation.signs 8 0x827072512170725121707063765172515163))).map Grid.toRows)
def box6980_10_gram21_run0 : Option (Grid 12) := box6980_10_gram21_run0Rows.map Grid.ofRows
theorem box6980_10_gram21_run0_eq : (box6980_10_gram20_left.bind (run row6980Orientation.signs 8 0x827072512170725121707063765172515163)) = box6980_10_gram21_run0 := by decide +kernel

def box6980_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram21_run0.bind (run row6980Orientation.signs 1 0x8270))).map Grid.toRows)
def box6980_10_gram21_run8 : Option (Grid 12) := box6980_10_gram21_run8Rows.map Grid.ofRows
theorem box6980_10_gram21_run8_eq : (box6980_10_gram21_run0.bind (run row6980Orientation.signs 1 0x8270)) = box6980_10_gram21_run8 := by decide +kernel

theorem box6980_10_gram21_run : box6980_10_gram20_left.bind (run row6980Orientation.signs 9 0x827072512170725121707063765172515163) = box6980_10_gram21_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x827072512170725121707063765172515163 box6980_10_gram21_run0_eq (box6980_10_gram21_run8_eq)

def box6980_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram21_run8 0 0 3 4 (69045461318199) false).map Grid.toRows)
def box6980_10_gram21_left : Option (Grid 12) := box6980_10_gram21_leftRows.map Grid.ofRows
theorem box6980_10_gram21_left_eq : splitChild? row6980Orientation.signs box6980_10_gram21_run8 0 0 3 4 (69045461318199) false = box6980_10_gram21_left := by decide +kernel

def box6980_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram21_run8 0 0 3 4 (69045461318199) true).map Grid.toRows)
def box6980_10_gram21_right : Option (Grid 12) := box6980_10_gram21_rightRows.map Grid.ofRows
theorem box6980_10_gram21_right_eq : splitChild? row6980Orientation.signs box6980_10_gram21_run8 0 0 3 4 (69045461318199) true = box6980_10_gram21_right := by decide +kernel

def box6980_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram21_left.bind (run row6980Orientation.signs 4 0x9043904164314031))).map Grid.toRows)
def box6980_10_gram22_run0 : Option (Grid 12) := box6980_10_gram22_run0Rows.map Grid.ofRows
theorem box6980_10_gram22_run0_eq : (box6980_10_gram21_left.bind (run row6980Orientation.signs 4 0x9043904164314031)) = box6980_10_gram22_run0 := by decide +kernel

theorem box6980_10_gram22_run : box6980_10_gram21_left.bind (run row6980Orientation.signs 4 0x9043904164314031) = box6980_10_gram22_run0 :=
  box6980_10_gram22_run0_eq

def box6980_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram22_run0 0 0 1 5 (-8775164757382) false).map Grid.toRows)
def box6980_10_gram22_left : Option (Grid 12) := box6980_10_gram22_leftRows.map Grid.ofRows
theorem box6980_10_gram22_left_eq : splitChild? row6980Orientation.signs box6980_10_gram22_run0 0 0 1 5 (-8775164757382) false = box6980_10_gram22_left := by decide +kernel

def box6980_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram22_run0 0 0 1 5 (-8775164757382) true).map Grid.toRows)
def box6980_10_gram22_right : Option (Grid 12) := box6980_10_gram22_rightRows.map Grid.ofRows
theorem box6980_10_gram22_right_eq : splitChild? row6980Orientation.signs box6980_10_gram22_run0 0 0 1 5 (-8775164757382) true = box6980_10_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
