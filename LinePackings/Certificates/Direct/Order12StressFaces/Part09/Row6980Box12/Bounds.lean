module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box6980_12_start : Option (Grid 12) := box6980_12_startRows.map Grid.ofRows
theorem box6980_12_start_eq : (some (angleStart row6980Pattern row6980Cuts (208221114021707, 208590549928640))) = box6980_12_start := by decide +kernel

def box6980_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_start.bind (run row6980Orientation.signs 1 0x9586))).map Grid.toRows)
def box6980_12_gram0_run0 : Option (Grid 12) := box6980_12_gram0_run0Rows.map Grid.ofRows
theorem box6980_12_gram0_run0_eq : (box6980_12_start.bind (run row6980Orientation.signs 1 0x9586)) = box6980_12_gram0_run0 := by decide +kernel

theorem box6980_12_gram0_run : box6980_12_start.bind (run row6980Orientation.signs 1 0x9586) = box6980_12_gram0_run0 :=
  box6980_12_gram0_run0_eq

def box6980_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram0_run0 0 0 1 5 (-34124096787778) false).map Grid.toRows)
def box6980_12_gram0_left : Option (Grid 12) := box6980_12_gram0_leftRows.map Grid.ofRows
theorem box6980_12_gram0_left_eq : splitChild? row6980Orientation.signs box6980_12_gram0_run0 0 0 1 5 (-34124096787778) false = box6980_12_gram0_left := by decide +kernel

def box6980_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram0_run0 0 0 1 5 (-34124096787778) true).map Grid.toRows)
def box6980_12_gram0_right : Option (Grid 12) := box6980_12_gram0_rightRows.map Grid.ofRows
theorem box6980_12_gram0_right_eq : splitChild? row6980Orientation.signs box6980_12_gram0_run0 0 0 1 5 (-34124096787778) true = box6980_12_gram0_right := by decide +kernel

def box6980_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram0_right.bind (run row6980Orientation.signs 8 0x2130321072613261762121303210326121303210326121303210326121303210547132612130))).map Grid.toRows)
def box6980_12_gram20_run0 : Option (Grid 12) := box6980_12_gram20_run0Rows.map Grid.ofRows
theorem box6980_12_gram20_run0_eq : (box6980_12_gram0_right.bind (run row6980Orientation.signs 8 0x2130321072613261762121303210326121303210326121303210326121303210547132612130)) = box6980_12_gram20_run0 := by decide +kernel

def box6980_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram20_run0.bind (run row6980Orientation.signs 8 0x21303210726132617621213032103261213032103261))).map Grid.toRows)
def box6980_12_gram20_run8 : Option (Grid 12) := box6980_12_gram20_run8Rows.map Grid.ofRows
theorem box6980_12_gram20_run8_eq : (box6980_12_gram20_run0.bind (run row6980Orientation.signs 8 0x21303210726132617621213032103261213032103261)) = box6980_12_gram20_run8 := by decide +kernel

def box6980_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram20_run8.bind (run row6980Orientation.signs 3 0x213032107261))).map Grid.toRows)
def box6980_12_gram20_run16 : Option (Grid 12) := box6980_12_gram20_run16Rows.map Grid.ofRows
theorem box6980_12_gram20_run16_eq : (box6980_12_gram20_run8.bind (run row6980Orientation.signs 3 0x213032107261)) = box6980_12_gram20_run16 := by decide +kernel

theorem box6980_12_gram20_run : box6980_12_gram0_right.bind (run row6980Orientation.signs 19 0x2130321072613261762121303210326121303210326121303210326121303210547132612130) = box6980_12_gram20_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x2130321072613261762121303210326121303210326121303210326121303210547132612130 box6980_12_gram20_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x21303210726132617621213032103261213032103261 box6980_12_gram20_run8_eq (box6980_12_gram20_run16_eq))

def box6980_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram20_run16 0 0 3 4 (113861550204089) false).map Grid.toRows)
def box6980_12_gram20_left : Option (Grid 12) := box6980_12_gram20_leftRows.map Grid.ofRows
theorem box6980_12_gram20_left_eq : splitChild? row6980Orientation.signs box6980_12_gram20_run16 0 0 3 4 (113861550204089) false = box6980_12_gram20_left := by decide +kernel

def box6980_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram20_run16 0 0 3 4 (113861550204089) true).map Grid.toRows)
def box6980_12_gram20_right : Option (Grid 12) := box6980_12_gram20_rightRows.map Grid.ofRows
theorem box6980_12_gram20_right_eq : splitChild? row6980Orientation.signs box6980_12_gram20_run16 0 0 3 4 (113861550204089) true = box6980_12_gram20_right := by decide +kernel

def box6980_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram20_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
def box6980_12_gram21_run0 : Option (Grid 12) := box6980_12_gram21_run0Rows.map Grid.ofRows
theorem box6980_12_gram21_run0_eq : (box6980_12_gram20_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_12_gram21_run0 := by decide +kernel

theorem box6980_12_gram21_run : box6980_12_gram20_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_12_gram21_run0 :=
  box6980_12_gram21_run0_eq

def box6980_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram21_run0 0 0 1 5 (26322305054475) false).map Grid.toRows)
def box6980_12_gram21_left : Option (Grid 12) := box6980_12_gram21_leftRows.map Grid.ofRows
theorem box6980_12_gram21_left_eq : splitChild? row6980Orientation.signs box6980_12_gram21_run0 0 0 1 5 (26322305054475) false = box6980_12_gram21_left := by decide +kernel

def box6980_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram21_run0 0 0 1 5 (26322305054475) true).map Grid.toRows)
def box6980_12_gram21_right : Option (Grid 12) := box6980_12_gram21_rightRows.map Grid.ofRows
theorem box6980_12_gram21_right_eq : splitChild? row6980Orientation.signs box6980_12_gram21_run0 0 0 1 5 (26322305054475) true = box6980_12_gram21_right := by decide +kernel

theorem box6980_12_gram22_run : box6980_12_gram21_left.bind (run row6980Orientation.signs 0 0x0) = box6980_12_gram21_left :=
  run_from_zero row6980Orientation.signs 0 box6980_12_gram21_left

def box6980_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram21_left 0 0 3 5 (-77974044981311) false).map Grid.toRows)
def box6980_12_gram22_left : Option (Grid 12) := box6980_12_gram22_leftRows.map Grid.ofRows
theorem box6980_12_gram22_left_eq : splitChild? row6980Orientation.signs box6980_12_gram21_left 0 0 3 5 (-77974044981311) false = box6980_12_gram22_left := by decide +kernel

def box6980_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram21_left 0 0 3 5 (-77974044981311) true).map Grid.toRows)
def box6980_12_gram22_right : Option (Grid 12) := box6980_12_gram22_rightRows.map Grid.ofRows
theorem box6980_12_gram22_right_eq : splitChild? row6980Orientation.signs box6980_12_gram21_left 0 0 3 5 (-77974044981311) true = box6980_12_gram22_right := by decide +kernel

def box6980_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram22_left.bind (run row6980Orientation.signs 5 0x81635361867365215163))).map Grid.toRows)
def box6980_12_gram23_run0 : Option (Grid 12) := box6980_12_gram23_run0Rows.map Grid.ofRows
theorem box6980_12_gram23_run0_eq : (box6980_12_gram22_left.bind (run row6980Orientation.signs 5 0x81635361867365215163)) = box6980_12_gram23_run0 := by decide +kernel

theorem box6980_12_gram23_run : box6980_12_gram22_left.bind (run row6980Orientation.signs 5 0x81635361867365215163) = box6980_12_gram23_run0 :=
  box6980_12_gram23_run0_eq

def box6980_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram23_run0 0 0 3 4 (70224855844273) false).map Grid.toRows)
def box6980_12_gram23_left : Option (Grid 12) := box6980_12_gram23_leftRows.map Grid.ofRows
theorem box6980_12_gram23_left_eq : splitChild? row6980Orientation.signs box6980_12_gram23_run0 0 0 3 4 (70224855844273) false = box6980_12_gram23_left := by decide +kernel

def box6980_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram23_run0 0 0 3 4 (70224855844273) true).map Grid.toRows)
def box6980_12_gram23_right : Option (Grid 12) := box6980_12_gram23_rightRows.map Grid.ofRows
theorem box6980_12_gram23_right_eq : splitChild? row6980Orientation.signs box6980_12_gram23_run0 0 0 3 4 (70224855844273) true = box6980_12_gram23_right := by decide +kernel

def box6980_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram23_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
def box6980_12_gram24_run0 : Option (Grid 12) := box6980_12_gram24_run0Rows.map Grid.ofRows
theorem box6980_12_gram24_run0_eq : (box6980_12_gram23_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_12_gram24_run0 := by decide +kernel

theorem box6980_12_gram24_run : box6980_12_gram23_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_12_gram24_run0 :=
  box6980_12_gram24_run0_eq

def box6980_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram24_run0 0 0 3 5 (-102555490211516) false).map Grid.toRows)
def box6980_12_gram24_left : Option (Grid 12) := box6980_12_gram24_leftRows.map Grid.ofRows
theorem box6980_12_gram24_left_eq : splitChild? row6980Orientation.signs box6980_12_gram24_run0 0 0 3 5 (-102555490211516) false = box6980_12_gram24_left := by decide +kernel

def box6980_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram24_run0 0 0 3 5 (-102555490211516) true).map Grid.toRows)
def box6980_12_gram24_right : Option (Grid 12) := box6980_12_gram24_rightRows.map Grid.ofRows
theorem box6980_12_gram24_right_eq : splitChild? row6980Orientation.signs box6980_12_gram24_run0 0 0 3 5 (-102555490211516) true = box6980_12_gram24_right := by decide +kernel

def box6980_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram24_right.bind (run row6980Orientation.signs 8 0x4210217072517483608386737063875376536153))).map Grid.toRows)
def box6980_12_gram26_run0 : Option (Grid 12) := box6980_12_gram26_run0Rows.map Grid.ofRows
theorem box6980_12_gram26_run0_eq : (box6980_12_gram24_right.bind (run row6980Orientation.signs 8 0x4210217072517483608386737063875376536153)) = box6980_12_gram26_run0 := by decide +kernel

def box6980_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram26_run0.bind (run row6980Orientation.signs 2 0x42102170))).map Grid.toRows)
def box6980_12_gram26_run8 : Option (Grid 12) := box6980_12_gram26_run8Rows.map Grid.ofRows
theorem box6980_12_gram26_run8_eq : (box6980_12_gram26_run0.bind (run row6980Orientation.signs 2 0x42102170)) = box6980_12_gram26_run8 := by decide +kernel

theorem box6980_12_gram26_run : box6980_12_gram24_right.bind (run row6980Orientation.signs 10 0x4210217072517483608386737063875376536153) = box6980_12_gram26_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x4210217072517483608386737063875376536153 box6980_12_gram26_run0_eq (box6980_12_gram26_run8_eq)

def box6980_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram26_run8 0 0 1 5 (-9727852714334) false).map Grid.toRows)
def box6980_12_gram26_left : Option (Grid 12) := box6980_12_gram26_leftRows.map Grid.ofRows
theorem box6980_12_gram26_left_eq : splitChild? row6980Orientation.signs box6980_12_gram26_run8 0 0 1 5 (-9727852714334) false = box6980_12_gram26_left := by decide +kernel

def box6980_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram26_run8 0 0 1 5 (-9727852714334) true).map Grid.toRows)
def box6980_12_gram26_right : Option (Grid 12) := box6980_12_gram26_rightRows.map Grid.ofRows
theorem box6980_12_gram26_right_eq : splitChild? row6980Orientation.signs box6980_12_gram26_run8 0 0 1 5 (-9727852714334) true = box6980_12_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
