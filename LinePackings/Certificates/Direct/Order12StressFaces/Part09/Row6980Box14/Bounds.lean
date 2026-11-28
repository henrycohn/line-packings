module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box6980_14_start : Option (Grid 12) := box6980_14_startRows.map Grid.ofRows
theorem box6980_14_start_eq : (some (angleStart row6980Pattern row6980Cuts (208959985835573, 209329421742506))) = box6980_14_start := by decide +kernel

def box6980_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_start.bind (run row6980Orientation.signs 1 0x9586))).map Grid.toRows)
def box6980_14_gram0_run0 : Option (Grid 12) := box6980_14_gram0_run0Rows.map Grid.ofRows
theorem box6980_14_gram0_run0_eq : (box6980_14_start.bind (run row6980Orientation.signs 1 0x9586)) = box6980_14_gram0_run0 := by decide +kernel

theorem box6980_14_gram0_run : box6980_14_start.bind (run row6980Orientation.signs 1 0x9586) = box6980_14_gram0_run0 :=
  box6980_14_gram0_run0_eq

def box6980_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram0_run0 0 0 1 5 (-32902614389916) false).map Grid.toRows)
def box6980_14_gram0_left : Option (Grid 12) := box6980_14_gram0_leftRows.map Grid.ofRows
theorem box6980_14_gram0_left_eq : splitChild? row6980Orientation.signs box6980_14_gram0_run0 0 0 1 5 (-32902614389916) false = box6980_14_gram0_left := by decide +kernel

def box6980_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram0_run0 0 0 1 5 (-32902614389916) true).map Grid.toRows)
def box6980_14_gram0_right : Option (Grid 12) := box6980_14_gram0_rightRows.map Grid.ofRows
theorem box6980_14_gram0_right_eq : splitChild? row6980Orientation.signs box6980_14_gram0_run0 0 0 1 5 (-32902614389916) true = box6980_14_gram0_right := by decide +kernel

def box6980_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram0_right.bind (run row6980Orientation.signs 8 0x213032107261326121303210326176212130321032612130321032612130321032612130))).map Grid.toRows)
def box6980_14_gram30_run0 : Option (Grid 12) := box6980_14_gram30_run0Rows.map Grid.ofRows
theorem box6980_14_gram30_run0_eq : (box6980_14_gram0_right.bind (run row6980Orientation.signs 8 0x213032107261326121303210326176212130321032612130321032612130321032612130)) = box6980_14_gram30_run0 := by decide +kernel

def box6980_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram30_run0.bind (run row6980Orientation.signs 8 0x2130321072613261213032103261762121303210))).map Grid.toRows)
def box6980_14_gram30_run8 : Option (Grid 12) := box6980_14_gram30_run8Rows.map Grid.ofRows
theorem box6980_14_gram30_run8_eq : (box6980_14_gram30_run0.bind (run row6980Orientation.signs 8 0x2130321072613261213032103261762121303210)) = box6980_14_gram30_run8 := by decide +kernel

def box6980_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram30_run8.bind (run row6980Orientation.signs 2 0x21303210))).map Grid.toRows)
def box6980_14_gram30_run16 : Option (Grid 12) := box6980_14_gram30_run16Rows.map Grid.ofRows
theorem box6980_14_gram30_run16_eq : (box6980_14_gram30_run8.bind (run row6980Orientation.signs 2 0x21303210)) = box6980_14_gram30_run16 := by decide +kernel

theorem box6980_14_gram30_run : box6980_14_gram0_right.bind (run row6980Orientation.signs 18 0x213032107261326121303210326176212130321032612130321032612130321032612130) = box6980_14_gram30_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x213032107261326121303210326176212130321032612130321032612130321032612130 box6980_14_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x2130321072613261213032103261762121303210 box6980_14_gram30_run8_eq (box6980_14_gram30_run16_eq))

def box6980_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram30_run16 0 0 3 4 (114015544846834) false).map Grid.toRows)
def box6980_14_gram30_left : Option (Grid 12) := box6980_14_gram30_leftRows.map Grid.ofRows
theorem box6980_14_gram30_left_eq : splitChild? row6980Orientation.signs box6980_14_gram30_run16 0 0 3 4 (114015544846834) false = box6980_14_gram30_left := by decide +kernel

def box6980_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram30_run16 0 0 3 4 (114015544846834) true).map Grid.toRows)
def box6980_14_gram30_right : Option (Grid 12) := box6980_14_gram30_rightRows.map Grid.ofRows
theorem box6980_14_gram30_right_eq : splitChild? row6980Orientation.signs box6980_14_gram30_run16 0 0 3 4 (114015544846834) true = box6980_14_gram30_right := by decide +kernel

theorem box6980_14_gram31_run : box6980_14_gram30_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram30_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram30_left

def box6980_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram30_left 0 0 1 5 (26531312623614) false).map Grid.toRows)
def box6980_14_gram31_left : Option (Grid 12) := box6980_14_gram31_leftRows.map Grid.ofRows
theorem box6980_14_gram31_left_eq : splitChild? row6980Orientation.signs box6980_14_gram30_left 0 0 1 5 (26531312623614) false = box6980_14_gram31_left := by decide +kernel

def box6980_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram30_left 0 0 1 5 (26531312623614) true).map Grid.toRows)
def box6980_14_gram31_right : Option (Grid 12) := box6980_14_gram31_rightRows.map Grid.ofRows
theorem box6980_14_gram31_right_eq : splitChild? row6980Orientation.signs box6980_14_gram30_left 0 0 1 5 (26531312623614) true = box6980_14_gram31_right := by decide +kernel

theorem box6980_14_gram32_run : box6980_14_gram31_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram31_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram31_left

def box6980_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram31_left 0 0 3 5 (-78047815318841) false).map Grid.toRows)
def box6980_14_gram32_left : Option (Grid 12) := box6980_14_gram32_leftRows.map Grid.ofRows
theorem box6980_14_gram32_left_eq : splitChild? row6980Orientation.signs box6980_14_gram31_left 0 0 3 5 (-78047815318841) false = box6980_14_gram32_left := by decide +kernel

def box6980_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram31_left 0 0 3 5 (-78047815318841) true).map Grid.toRows)
def box6980_14_gram32_right : Option (Grid 12) := box6980_14_gram32_rightRows.map Grid.ofRows
theorem box6980_14_gram32_right_eq : splitChild? row6980Orientation.signs box6980_14_gram31_left 0 0 3 5 (-78047815318841) true = box6980_14_gram32_right := by decide +kernel

def box6980_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram32_left.bind (run row6980Orientation.signs 8 0x536172512170816370636153536186736153536176516153536172515163))).map Grid.toRows)
def box6980_14_gram33_run0 : Option (Grid 12) := box6980_14_gram33_run0Rows.map Grid.ofRows
theorem box6980_14_gram33_run0_eq : (box6980_14_gram32_left.bind (run row6980Orientation.signs 8 0x536172512170816370636153536186736153536176516153536172515163)) = box6980_14_gram33_run0 := by decide +kernel

def box6980_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram33_run0.bind (run row6980Orientation.signs 7 0x5361725121708163706361535361))).map Grid.toRows)
def box6980_14_gram33_run8 : Option (Grid 12) := box6980_14_gram33_run8Rows.map Grid.ofRows
theorem box6980_14_gram33_run8_eq : (box6980_14_gram33_run0.bind (run row6980Orientation.signs 7 0x5361725121708163706361535361)) = box6980_14_gram33_run8 := by decide +kernel

theorem box6980_14_gram33_run : box6980_14_gram32_left.bind (run row6980Orientation.signs 15 0x536172512170816370636153536186736153536176516153536172515163) = box6980_14_gram33_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x536172512170816370636153536186736153536176516153536172515163 box6980_14_gram33_run0_eq (box6980_14_gram33_run8_eq)

def box6980_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram33_run8 0 0 3 4 (71396953552772) false).map Grid.toRows)
def box6980_14_gram33_left : Option (Grid 12) := box6980_14_gram33_leftRows.map Grid.ofRows
theorem box6980_14_gram33_left_eq : splitChild? row6980Orientation.signs box6980_14_gram33_run8 0 0 3 4 (71396953552772) false = box6980_14_gram33_left := by decide +kernel

def box6980_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram33_run8 0 0 3 4 (71396953552772) true).map Grid.toRows)
def box6980_14_gram33_right : Option (Grid 12) := box6980_14_gram33_rightRows.map Grid.ofRows
theorem box6980_14_gram33_right_eq : splitChild? row6980Orientation.signs box6980_14_gram33_run8 0 0 3 4 (71396953552772) true = box6980_14_gram33_right := by decide +kernel

def box6980_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram33_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
def box6980_14_gram34_run0 : Option (Grid 12) := box6980_14_gram34_run0Rows.map Grid.ofRows
theorem box6980_14_gram34_run0_eq : (box6980_14_gram33_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_14_gram34_run0 := by decide +kernel

theorem box6980_14_gram34_run : box6980_14_gram33_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_14_gram34_run0 :=
  box6980_14_gram34_run0_eq

def box6980_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram34_run0 0 0 3 5 (-100833199127074) false).map Grid.toRows)
def box6980_14_gram34_left : Option (Grid 12) := box6980_14_gram34_leftRows.map Grid.ofRows
theorem box6980_14_gram34_left_eq : splitChild? row6980Orientation.signs box6980_14_gram34_run0 0 0 3 5 (-100833199127074) false = box6980_14_gram34_left := by decide +kernel

def box6980_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram34_run0 0 0 3 5 (-100833199127074) true).map Grid.toRows)
def box6980_14_gram34_right : Option (Grid 12) := box6980_14_gram34_rightRows.map Grid.ofRows
theorem box6980_14_gram34_right_eq : splitChild? row6980Orientation.signs box6980_14_gram34_run0 0 0 3 5 (-100833199127074) true = box6980_14_gram34_right := by decide +kernel

def box6980_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram34_right.bind (run row6980Orientation.signs 3 0x421060838753))).map Grid.toRows)
def box6980_14_gram36_run0 : Option (Grid 12) := box6980_14_gram36_run0Rows.map Grid.ofRows
theorem box6980_14_gram36_run0_eq : (box6980_14_gram34_right.bind (run row6980Orientation.signs 3 0x421060838753)) = box6980_14_gram36_run0 := by decide +kernel

theorem box6980_14_gram36_run : box6980_14_gram34_right.bind (run row6980Orientation.signs 3 0x421060838753) = box6980_14_gram36_run0 :=
  box6980_14_gram36_run0_eq

def box6980_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram36_run0 0 0 1 5 (-10714422352197) false).map Grid.toRows)
def box6980_14_gram36_left : Option (Grid 12) := box6980_14_gram36_leftRows.map Grid.ofRows
theorem box6980_14_gram36_left_eq : splitChild? row6980Orientation.signs box6980_14_gram36_run0 0 0 1 5 (-10714422352197) false = box6980_14_gram36_left := by decide +kernel

def box6980_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram36_run0 0 0 1 5 (-10714422352197) true).map Grid.toRows)
def box6980_14_gram36_right : Option (Grid 12) := box6980_14_gram36_rightRows.map Grid.ofRows
theorem box6980_14_gram36_right_eq : splitChild? row6980Orientation.signs box6980_14_gram36_run0 0 0 1 5 (-10714422352197) true = box6980_14_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
