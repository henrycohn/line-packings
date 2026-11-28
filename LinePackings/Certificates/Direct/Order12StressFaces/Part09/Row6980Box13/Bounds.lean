module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box6980_13_start : Option (Grid 12) := box6980_13_startRows.map Grid.ofRows
theorem box6980_13_start_eq : (some (angleStart row6980Pattern row6980Cuts (208590549928640, 208959985835573))) = box6980_13_start := by decide +kernel

def box6980_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_start.bind (run row6980Orientation.signs 1 0x9586))).map Grid.toRows)
def box6980_13_gram0_run0 : Option (Grid 12) := box6980_13_gram0_run0Rows.map Grid.ofRows
theorem box6980_13_gram0_run0_eq : (box6980_13_start.bind (run row6980Orientation.signs 1 0x9586)) = box6980_13_gram0_run0 := by decide +kernel

theorem box6980_13_gram0_run : box6980_13_start.bind (run row6980Orientation.signs 1 0x9586) = box6980_13_gram0_run0 :=
  box6980_13_gram0_run0_eq

def box6980_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram0_run0 0 0 1 5 (-33511372229863) false).map Grid.toRows)
def box6980_13_gram0_left : Option (Grid 12) := box6980_13_gram0_leftRows.map Grid.ofRows
theorem box6980_13_gram0_left_eq : splitChild? row6980Orientation.signs box6980_13_gram0_run0 0 0 1 5 (-33511372229863) false = box6980_13_gram0_left := by decide +kernel

def box6980_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram0_run0 0 0 1 5 (-33511372229863) true).map Grid.toRows)
def box6980_13_gram0_right : Option (Grid 12) := box6980_13_gram0_rightRows.map Grid.ofRows
theorem box6980_13_gram0_right_eq : splitChild? row6980Orientation.signs box6980_13_gram0_run0 0 0 1 5 (-33511372229863) true = box6980_13_gram0_right := by decide +kernel

def box6980_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram0_right.bind (run row6980Orientation.signs 8 0x213032107261326176212130321032612130321032612130321032612130321032612130))).map Grid.toRows)
def box6980_13_gram24_run0 : Option (Grid 12) := box6980_13_gram24_run0Rows.map Grid.ofRows
theorem box6980_13_gram24_run0_eq : (box6980_13_gram0_right.bind (run row6980Orientation.signs 8 0x213032107261326176212130321032612130321032612130321032612130321032612130)) = box6980_13_gram24_run0 := by decide +kernel

def box6980_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram24_run0.bind (run row6980Orientation.signs 8 0x2130321072613261762121303210326121303210))).map Grid.toRows)
def box6980_13_gram24_run8 : Option (Grid 12) := box6980_13_gram24_run8Rows.map Grid.ofRows
theorem box6980_13_gram24_run8_eq : (box6980_13_gram24_run0.bind (run row6980Orientation.signs 8 0x2130321072613261762121303210326121303210)) = box6980_13_gram24_run8 := by decide +kernel

def box6980_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram24_run8.bind (run row6980Orientation.signs 2 0x21303210))).map Grid.toRows)
def box6980_13_gram24_run16 : Option (Grid 12) := box6980_13_gram24_run16Rows.map Grid.ofRows
theorem box6980_13_gram24_run16_eq : (box6980_13_gram24_run8.bind (run row6980Orientation.signs 2 0x21303210)) = box6980_13_gram24_run16 := by decide +kernel

theorem box6980_13_gram24_run : box6980_13_gram0_right.bind (run row6980Orientation.signs 18 0x213032107261326176212130321032612130321032612130321032612130321032612130) = box6980_13_gram24_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x213032107261326176212130321032612130321032612130321032612130321032612130 box6980_13_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x2130321072613261762121303210326121303210 box6980_13_gram24_run8_eq (box6980_13_gram24_run16_eq))

def box6980_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram24_run16 0 0 3 4 (113941420972003) false).map Grid.toRows)
def box6980_13_gram24_left : Option (Grid 12) := box6980_13_gram24_leftRows.map Grid.ofRows
theorem box6980_13_gram24_left_eq : splitChild? row6980Orientation.signs box6980_13_gram24_run16 0 0 3 4 (113941420972003) false = box6980_13_gram24_left := by decide +kernel

def box6980_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram24_run16 0 0 3 4 (113941420972003) true).map Grid.toRows)
def box6980_13_gram24_right : Option (Grid 12) := box6980_13_gram24_rightRows.map Grid.ofRows
theorem box6980_13_gram24_right_eq : splitChild? row6980Orientation.signs box6980_13_gram24_run16 0 0 3 4 (113941420972003) true = box6980_13_gram24_right := by decide +kernel

def box6980_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram24_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
def box6980_13_gram25_run0 : Option (Grid 12) := box6980_13_gram25_run0Rows.map Grid.ofRows
theorem box6980_13_gram25_run0_eq : (box6980_13_gram24_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_13_gram25_run0 := by decide +kernel

theorem box6980_13_gram25_run : box6980_13_gram24_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_13_gram25_run0 :=
  box6980_13_gram25_run0_eq

def box6980_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram25_run0 0 0 1 5 (26436699119026) false).map Grid.toRows)
def box6980_13_gram25_left : Option (Grid 12) := box6980_13_gram25_leftRows.map Grid.ofRows
theorem box6980_13_gram25_left_eq : splitChild? row6980Orientation.signs box6980_13_gram25_run0 0 0 1 5 (26436699119026) false = box6980_13_gram25_left := by decide +kernel

def box6980_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram25_run0 0 0 1 5 (26436699119026) true).map Grid.toRows)
def box6980_13_gram25_right : Option (Grid 12) := box6980_13_gram25_rightRows.map Grid.ofRows
theorem box6980_13_gram25_right_eq : splitChild? row6980Orientation.signs box6980_13_gram25_run0 0 0 1 5 (26436699119026) true = box6980_13_gram25_right := by decide +kernel

theorem box6980_13_gram26_run : box6980_13_gram25_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram25_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram25_left

def box6980_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram25_left 0 0 3 5 (-78011526242645) false).map Grid.toRows)
def box6980_13_gram26_left : Option (Grid 12) := box6980_13_gram26_leftRows.map Grid.ofRows
theorem box6980_13_gram26_left_eq : splitChild? row6980Orientation.signs box6980_13_gram25_left 0 0 3 5 (-78011526242645) false = box6980_13_gram26_left := by decide +kernel

def box6980_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram25_left 0 0 3 5 (-78011526242645) true).map Grid.toRows)
def box6980_13_gram26_right : Option (Grid 12) := box6980_13_gram26_rightRows.map Grid.ofRows
theorem box6980_13_gram26_right_eq : splitChild? row6980Orientation.signs box6980_13_gram25_left 0 0 3 5 (-78011526242645) true = box6980_13_gram26_right := by decide +kernel

def box6980_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram26_left.bind (run row6980Orientation.signs 8 0xb286536182707251217087308673706361535361765172512170706361535361765172515163))).map Grid.toRows)
def box6980_13_gram27_run0 : Option (Grid 12) := box6980_13_gram27_run0Rows.map Grid.ofRows
theorem box6980_13_gram27_run0_eq : (box6980_13_gram26_left.bind (run row6980Orientation.signs 8 0xb286536182707251217087308673706361535361765172512170706361535361765172515163)) = box6980_13_gram27_run0 := by decide +kernel

def box6980_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram27_run0.bind (run row6980Orientation.signs 8 0xb2865361827072512170873086737063615353617651))).map Grid.toRows)
def box6980_13_gram27_run8 : Option (Grid 12) := box6980_13_gram27_run8Rows.map Grid.ofRows
theorem box6980_13_gram27_run8_eq : (box6980_13_gram27_run0.bind (run row6980Orientation.signs 8 0xb2865361827072512170873086737063615353617651)) = box6980_13_gram27_run8 := by decide +kernel

def box6980_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram27_run8.bind (run row6980Orientation.signs 3 0xb28653618270))).map Grid.toRows)
def box6980_13_gram27_run16 : Option (Grid 12) := box6980_13_gram27_run16Rows.map Grid.ofRows
theorem box6980_13_gram27_run16_eq : (box6980_13_gram27_run8.bind (run row6980Orientation.signs 3 0xb28653618270)) = box6980_13_gram27_run16 := by decide +kernel

theorem box6980_13_gram27_run : box6980_13_gram26_left.bind (run row6980Orientation.signs 19 0xb286536182707251217087308673706361535361765172512170706361535361765172515163) = box6980_13_gram27_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0xb286536182707251217087308673706361535361765172512170706361535361765172515163 box6980_13_gram27_run0_eq (run_from_eq row6980Orientation.signs 8 3 0xb2865361827072512170873086737063615353617651 box6980_13_gram27_run8_eq (box6980_13_gram27_run16_eq))

def box6980_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram27_run16 0 0 3 4 (70811856537165) false).map Grid.toRows)
def box6980_13_gram27_left : Option (Grid 12) := box6980_13_gram27_leftRows.map Grid.ofRows
theorem box6980_13_gram27_left_eq : splitChild? row6980Orientation.signs box6980_13_gram27_run16 0 0 3 4 (70811856537165) false = box6980_13_gram27_left := by decide +kernel

def box6980_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram27_run16 0 0 3 4 (70811856537165) true).map Grid.toRows)
def box6980_13_gram27_right : Option (Grid 12) := box6980_13_gram27_rightRows.map Grid.ofRows
theorem box6980_13_gram27_right_eq : splitChild? row6980Orientation.signs box6980_13_gram27_run16 0 0 3 4 (70811856537165) true = box6980_13_gram27_right := by decide +kernel

theorem box6980_13_gram28_run : box6980_13_gram27_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram27_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram27_left

def box6980_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram27_left 0 0 3 5 (-101708796626916) false).map Grid.toRows)
def box6980_13_gram28_left : Option (Grid 12) := box6980_13_gram28_leftRows.map Grid.ofRows
theorem box6980_13_gram28_left_eq : splitChild? row6980Orientation.signs box6980_13_gram27_left 0 0 3 5 (-101708796626916) false = box6980_13_gram28_left := by decide +kernel

def box6980_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram27_left 0 0 3 5 (-101708796626916) true).map Grid.toRows)
def box6980_13_gram28_right : Option (Grid 12) := box6980_13_gram28_rightRows.map Grid.ofRows
theorem box6980_13_gram28_right_eq : splitChild? row6980Orientation.signs box6980_13_gram27_left 0 0 3 5 (-101708796626916) true = box6980_13_gram28_right := by decide +kernel

def box6980_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram28_right.bind (run row6980Orientation.signs 4 0x4210608387536153))).map Grid.toRows)
def box6980_13_gram30_run0 : Option (Grid 12) := box6980_13_gram30_run0Rows.map Grid.ofRows
theorem box6980_13_gram30_run0_eq : (box6980_13_gram28_right.bind (run row6980Orientation.signs 4 0x4210608387536153)) = box6980_13_gram30_run0 := by decide +kernel

theorem box6980_13_gram30_run : box6980_13_gram28_right.bind (run row6980Orientation.signs 4 0x4210608387536153) = box6980_13_gram30_run0 :=
  box6980_13_gram30_run0_eq

def box6980_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram30_run0 0 0 1 5 (-10216698527305) false).map Grid.toRows)
def box6980_13_gram30_left : Option (Grid 12) := box6980_13_gram30_leftRows.map Grid.ofRows
theorem box6980_13_gram30_left_eq : splitChild? row6980Orientation.signs box6980_13_gram30_run0 0 0 1 5 (-10216698527305) false = box6980_13_gram30_left := by decide +kernel

def box6980_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram30_run0 0 0 1 5 (-10216698527305) true).map Grid.toRows)
def box6980_13_gram30_right : Option (Grid 12) := box6980_13_gram30_rightRows.map Grid.ofRows
theorem box6980_13_gram30_right_eq : splitChild? row6980Orientation.signs box6980_13_gram30_run0 0 0 1 5 (-10216698527305) true = box6980_13_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
