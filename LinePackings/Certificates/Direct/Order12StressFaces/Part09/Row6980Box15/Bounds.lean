module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box6980_15_start : Option (Grid 12) := box6980_15_startRows.map Grid.ofRows
theorem box6980_15_start_eq : (some (angleStart row6980Pattern row6980Cuts (209329421742506, 209698857649439))) = box6980_15_start := by decide +kernel

def box6980_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_start.bind (run row6980Orientation.signs 3 0x958632612130))).map Grid.toRows)
def box6980_15_gram0_run0 : Option (Grid 12) := box6980_15_gram0_run0Rows.map Grid.ofRows
theorem box6980_15_gram0_run0_eq : (box6980_15_start.bind (run row6980Orientation.signs 3 0x958632612130)) = box6980_15_gram0_run0 := by decide +kernel

theorem box6980_15_gram0_run : box6980_15_start.bind (run row6980Orientation.signs 3 0x958632612130) = box6980_15_gram0_run0 :=
  box6980_15_gram0_run0_eq

def box6980_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram0_run0 0 0 1 5 (-32391229532391) false).map Grid.toRows)
def box6980_15_gram0_left : Option (Grid 12) := box6980_15_gram0_leftRows.map Grid.ofRows
theorem box6980_15_gram0_left_eq : splitChild? row6980Orientation.signs box6980_15_gram0_run0 0 0 1 5 (-32391229532391) false = box6980_15_gram0_left := by decide +kernel

def box6980_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram0_run0 0 0 1 5 (-32391229532391) true).map Grid.toRows)
def box6980_15_gram0_right : Option (Grid 12) := box6980_15_gram0_rightRows.map Grid.ofRows
theorem box6980_15_gram0_right_eq : splitChild? row6980Orientation.signs box6980_15_gram0_run0 0 0 1 5 (-32391229532391) true = box6980_15_gram0_right := by decide +kernel

def box6980_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram0_right.bind (run row6980Orientation.signs 8 0x7621213032612130321021303210726132612130321032612130326121303210326121303210))).map Grid.toRows)
def box6980_15_gram30_run0 : Option (Grid 12) := box6980_15_gram30_run0Rows.map Grid.ofRows
theorem box6980_15_gram30_run0_eq : (box6980_15_gram0_right.bind (run row6980Orientation.signs 8 0x7621213032612130321021303210726132612130321032612130326121303210326121303210)) = box6980_15_gram30_run0 := by decide +kernel

def box6980_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram30_run0.bind (run row6980Orientation.signs 8 0x76212130326121303210213032107261326121303210))).map Grid.toRows)
def box6980_15_gram30_run8 : Option (Grid 12) := box6980_15_gram30_run8Rows.map Grid.ofRows
theorem box6980_15_gram30_run8_eq : (box6980_15_gram30_run0.bind (run row6980Orientation.signs 8 0x76212130326121303210213032107261326121303210)) = box6980_15_gram30_run8 := by decide +kernel

def box6980_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram30_run8.bind (run row6980Orientation.signs 3 0x762121303261))).map Grid.toRows)
def box6980_15_gram30_run16 : Option (Grid 12) := box6980_15_gram30_run16Rows.map Grid.ofRows
theorem box6980_15_gram30_run16_eq : (box6980_15_gram30_run8.bind (run row6980Orientation.signs 3 0x762121303261)) = box6980_15_gram30_run16 := by decide +kernel

theorem box6980_15_gram30_run : box6980_15_gram0_right.bind (run row6980Orientation.signs 19 0x7621213032612130321021303210726132612130321032612130326121303210326121303210) = box6980_15_gram30_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x7621213032612130321021303210726132612130321032612130326121303210326121303210 box6980_15_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x76212130326121303210213032107261326121303210 box6980_15_gram30_run8_eq (box6980_15_gram30_run16_eq))

def box6980_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram30_run16 0 0 3 4 (114083754110161) false).map Grid.toRows)
def box6980_15_gram30_left : Option (Grid 12) := box6980_15_gram30_leftRows.map Grid.ofRows
theorem box6980_15_gram30_left_eq : splitChild? row6980Orientation.signs box6980_15_gram30_run16 0 0 3 4 (114083754110161) false = box6980_15_gram30_left := by decide +kernel

def box6980_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram30_run16 0 0 3 4 (114083754110161) true).map Grid.toRows)
def box6980_15_gram30_right : Option (Grid 12) := box6980_15_gram30_rightRows.map Grid.ofRows
theorem box6980_15_gram30_right_eq : splitChild? row6980Orientation.signs box6980_15_gram30_run16 0 0 3 4 (114083754110161) true = box6980_15_gram30_right := by decide +kernel

theorem box6980_15_gram31_run : box6980_15_gram30_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram30_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram30_left

def box6980_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram30_left 0 0 1 5 (26469537120761) false).map Grid.toRows)
def box6980_15_gram31_left : Option (Grid 12) := box6980_15_gram31_leftRows.map Grid.ofRows
theorem box6980_15_gram31_left_eq : splitChild? row6980Orientation.signs box6980_15_gram30_left 0 0 1 5 (26469537120761) false = box6980_15_gram31_left := by decide +kernel

def box6980_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram30_left 0 0 1 5 (26469537120761) true).map Grid.toRows)
def box6980_15_gram31_right : Option (Grid 12) := box6980_15_gram31_rightRows.map Grid.ofRows
theorem box6980_15_gram31_right_eq : splitChild? row6980Orientation.signs box6980_15_gram30_left 0 0 1 5 (26469537120761) true = box6980_15_gram31_right := by decide +kernel

theorem box6980_15_gram32_run : box6980_15_gram31_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram31_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram31_left

def box6980_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram31_left 0 0 3 5 (-78106775513600) false).map Grid.toRows)
def box6980_15_gram32_left : Option (Grid 12) := box6980_15_gram32_leftRows.map Grid.ofRows
theorem box6980_15_gram32_left_eq : splitChild? row6980Orientation.signs box6980_15_gram31_left 0 0 3 5 (-78106775513600) false = box6980_15_gram32_left := by decide +kernel

def box6980_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram31_left 0 0 3 5 (-78106775513600) true).map Grid.toRows)
def box6980_15_gram32_right : Option (Grid 12) := box6980_15_gram32_rightRows.map Grid.ofRows
theorem box6980_15_gram32_right_eq : splitChild? row6980Orientation.signs box6980_15_gram31_left 0 0 3 5 (-78106775513600) true = box6980_15_gram32_right := by decide +kernel

def box6980_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram32_left.bind (run row6980Orientation.signs 8 0x7251217087308163706353616083867361535361765172515163))).map Grid.toRows)
def box6980_15_gram33_run0 : Option (Grid 12) := box6980_15_gram33_run0Rows.map Grid.ofRows
theorem box6980_15_gram33_run0_eq : (box6980_15_gram32_left.bind (run row6980Orientation.signs 8 0x7251217087308163706353616083867361535361765172515163)) = box6980_15_gram33_run0 := by decide +kernel

def box6980_15_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram33_run0.bind (run row6980Orientation.signs 5 0x72512170873081637063))).map Grid.toRows)
def box6980_15_gram33_run8 : Option (Grid 12) := box6980_15_gram33_run8Rows.map Grid.ofRows
theorem box6980_15_gram33_run8_eq : (box6980_15_gram33_run0.bind (run row6980Orientation.signs 5 0x72512170873081637063)) = box6980_15_gram33_run8 := by decide +kernel

theorem box6980_15_gram33_run : box6980_15_gram32_left.bind (run row6980Orientation.signs 13 0x7251217087308163706353616083867361535361765172515163) = box6980_15_gram33_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x7251217087308163706353616083867361535361765172515163 box6980_15_gram33_run0_eq (box6980_15_gram33_run8_eq)

def box6980_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram33_run8 0 0 3 4 (71980063031881) false).map Grid.toRows)
def box6980_15_gram33_left : Option (Grid 12) := box6980_15_gram33_leftRows.map Grid.ofRows
theorem box6980_15_gram33_left_eq : splitChild? row6980Orientation.signs box6980_15_gram33_run8 0 0 3 4 (71980063031881) false = box6980_15_gram33_left := by decide +kernel

def box6980_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram33_run8 0 0 3 4 (71980063031881) true).map Grid.toRows)
def box6980_15_gram33_right : Option (Grid 12) := box6980_15_gram33_rightRows.map Grid.ofRows
theorem box6980_15_gram33_right_eq : splitChild? row6980Orientation.signs box6980_15_gram33_run8 0 0 3 4 (71980063031881) true = box6980_15_gram33_right := by decide +kernel

def box6980_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram33_left.bind (run row6980Orientation.signs 3 0x421064314031))).map Grid.toRows)
def box6980_15_gram34_run0 : Option (Grid 12) := box6980_15_gram34_run0Rows.map Grid.ofRows
theorem box6980_15_gram34_run0_eq : (box6980_15_gram33_left.bind (run row6980Orientation.signs 3 0x421064314031)) = box6980_15_gram34_run0 := by decide +kernel

theorem box6980_15_gram34_run : box6980_15_gram33_left.bind (run row6980Orientation.signs 3 0x421064314031) = box6980_15_gram34_run0 :=
  box6980_15_gram34_run0_eq

def box6980_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram34_run0 0 0 3 5 (-99978852665146) false).map Grid.toRows)
def box6980_15_gram34_left : Option (Grid 12) := box6980_15_gram34_leftRows.map Grid.ofRows
theorem box6980_15_gram34_left_eq : splitChild? row6980Orientation.signs box6980_15_gram34_run0 0 0 3 5 (-99978852665146) false = box6980_15_gram34_left := by decide +kernel

def box6980_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram34_run0 0 0 3 5 (-99978852665146) true).map Grid.toRows)
def box6980_15_gram34_right : Option (Grid 12) := box6980_15_gram34_rightRows.map Grid.ofRows
theorem box6980_15_gram34_right_eq : splitChild? row6980Orientation.signs box6980_15_gram34_run0 0 0 3 5 (-99978852665146) true = box6980_15_gram34_right := by decide +kernel

def box6980_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram34_right.bind (run row6980Orientation.signs 2 0x87536153))).map Grid.toRows)
def box6980_15_gram36_run0 : Option (Grid 12) := box6980_15_gram36_run0Rows.map Grid.ofRows
theorem box6980_15_gram36_run0_eq : (box6980_15_gram34_right.bind (run row6980Orientation.signs 2 0x87536153)) = box6980_15_gram36_run0 := by decide +kernel

theorem box6980_15_gram36_run : box6980_15_gram34_right.bind (run row6980Orientation.signs 2 0x87536153) = box6980_15_gram36_run0 :=
  box6980_15_gram36_run0_eq

def box6980_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram36_run0 0 0 1 5 (-11288291719080) false).map Grid.toRows)
def box6980_15_gram36_left : Option (Grid 12) := box6980_15_gram36_leftRows.map Grid.ofRows
theorem box6980_15_gram36_left_eq : splitChild? row6980Orientation.signs box6980_15_gram36_run0 0 0 1 5 (-11288291719080) false = box6980_15_gram36_left := by decide +kernel

def box6980_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram36_run0 0 0 1 5 (-11288291719080) true).map Grid.toRows)
def box6980_15_gram36_right : Option (Grid 12) := box6980_15_gram36_rightRows.map Grid.ofRows
theorem box6980_15_gram36_right_eq : splitChild? row6980Orientation.signs box6980_15_gram36_run0 0 0 1 5 (-11288291719080) true = box6980_15_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
