module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30300_14_start : Option (Grid 12) := box30300_14_startRows.map Grid.ofRows
theorem box30300_14_start_eq : (some (angleStart row30300Pattern row30300Cuts (208959985835573, 209329421742506))) = box30300_14_start := by decide +kernel

def box30300_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063))).map Grid.toRows)
def box30300_14_gram0_run0 : Option (Grid 12) := box30300_14_gram0_run0Rows.map Grid.ofRows
theorem box30300_14_gram0_run0_eq : (box30300_14_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063)) = box30300_14_gram0_run0 := by decide +kernel

theorem box30300_14_gram0_run : box30300_14_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063) = box30300_14_gram0_run0 :=
  box30300_14_gram0_run0_eq

def box30300_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram0_run0 0 0 4 5 (112611713634905) false).map Grid.toRows)
def box30300_14_gram0_left : Option (Grid 12) := box30300_14_gram0_leftRows.map Grid.ofRows
theorem box30300_14_gram0_left_eq : splitChild? row30300Orientation.signs box30300_14_gram0_run0 0 0 4 5 (112611713634905) false = box30300_14_gram0_left := by decide +kernel

def box30300_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram0_run0 0 0 4 5 (112611713634905) true).map Grid.toRows)
def box30300_14_gram0_right : Option (Grid 12) := box30300_14_gram0_rightRows.map Grid.ofRows
theorem box30300_14_gram0_right_eq : splitChild? row30300Orientation.signs box30300_14_gram0_run0 0 0 4 5 (112611713634905) true = box30300_14_gram0_right := by decide +kernel

theorem box30300_14_gram1_run : box30300_14_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram0_left

def box30300_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram0_left 0 0 5 6 (107029183785389) false).map Grid.toRows)
def box30300_14_gram1_left : Option (Grid 12) := box30300_14_gram1_leftRows.map Grid.ofRows
theorem box30300_14_gram1_left_eq : splitChild? row30300Orientation.signs box30300_14_gram0_left 0 0 5 6 (107029183785389) false = box30300_14_gram1_left := by decide +kernel

def box30300_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram0_left 0 0 5 6 (107029183785389) true).map Grid.toRows)
def box30300_14_gram1_right : Option (Grid 12) := box30300_14_gram1_rightRows.map Grid.ofRows
theorem box30300_14_gram1_right_eq : splitChild? row30300Orientation.signs box30300_14_gram0_left 0 0 5 6 (107029183785389) true = box30300_14_gram1_right := by decide +kernel

theorem box30300_14_gram2_run : box30300_14_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram1_left

def box30300_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram1_left 0 0 4 5 (70695037946807) false).map Grid.toRows)
def box30300_14_gram2_left : Option (Grid 12) := box30300_14_gram2_leftRows.map Grid.ofRows
theorem box30300_14_gram2_left_eq : splitChild? row30300Orientation.signs box30300_14_gram1_left 0 0 4 5 (70695037946807) false = box30300_14_gram2_left := by decide +kernel

def box30300_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram1_left 0 0 4 5 (70695037946807) true).map Grid.toRows)
def box30300_14_gram2_right : Option (Grid 12) := box30300_14_gram2_rightRows.map Grid.ofRows
theorem box30300_14_gram2_right_eq : splitChild? row30300Orientation.signs box30300_14_gram1_left 0 0 4 5 (70695037946807) true = box30300_14_gram2_right := by decide +kernel

def box30300_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_14_gram4_run0 : Option (Grid 12) := box30300_14_gram4_run0Rows.map Grid.ofRows
theorem box30300_14_gram4_run0_eq : (box30300_14_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_14_gram4_run0 := by decide +kernel

theorem box30300_14_gram4_run : box30300_14_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_14_gram4_run0 :=
  box30300_14_gram4_run0_eq

def box30300_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram4_run0 0 0 5 6 (67903773022049) false).map Grid.toRows)
def box30300_14_gram4_left : Option (Grid 12) := box30300_14_gram4_leftRows.map Grid.ofRows
theorem box30300_14_gram4_left_eq : splitChild? row30300Orientation.signs box30300_14_gram4_run0 0 0 5 6 (67903773022049) false = box30300_14_gram4_left := by decide +kernel

def box30300_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram4_run0 0 0 5 6 (67903773022049) true).map Grid.toRows)
def box30300_14_gram4_right : Option (Grid 12) := box30300_14_gram4_rightRows.map Grid.ofRows
theorem box30300_14_gram4_right_eq : splitChild? row30300Orientation.signs box30300_14_gram4_run0 0 0 5 6 (67903773022049) true = box30300_14_gram4_right := by decide +kernel

def box30300_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_14_gram5_run0 : Option (Grid 12) := box30300_14_gram5_run0Rows.map Grid.ofRows
theorem box30300_14_gram5_run0_eq : (box30300_14_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_14_gram5_run0 := by decide +kernel

theorem box30300_14_gram5_run : box30300_14_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_14_gram5_run0 :=
  box30300_14_gram5_run0_eq

def box30300_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram5_run0 0 0 4 5 (91653375790856) false).map Grid.toRows)
def box30300_14_gram5_left : Option (Grid 12) := box30300_14_gram5_leftRows.map Grid.ofRows
theorem box30300_14_gram5_left_eq : splitChild? row30300Orientation.signs box30300_14_gram5_run0 0 0 4 5 (91653375790856) false = box30300_14_gram5_left := by decide +kernel

def box30300_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram5_run0 0 0 4 5 (91653375790856) true).map Grid.toRows)
def box30300_14_gram5_right : Option (Grid 12) := box30300_14_gram5_rightRows.map Grid.ofRows
theorem box30300_14_gram5_right_eq : splitChild? row30300Orientation.signs box30300_14_gram5_run0 0 0 4 5 (91653375790856) true = box30300_14_gram5_right := by decide +kernel

theorem box30300_14_gram36_run : box30300_14_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram4_right

def box30300_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram4_right 0 0 4 5 (91653375790856) false).map Grid.toRows)
def box30300_14_gram36_left : Option (Grid 12) := box30300_14_gram36_leftRows.map Grid.ofRows
theorem box30300_14_gram36_left_eq : splitChild? row30300Orientation.signs box30300_14_gram4_right 0 0 4 5 (91653375790856) false = box30300_14_gram36_left := by decide +kernel

def box30300_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram4_right 0 0 4 5 (91653375790856) true).map Grid.toRows)
def box30300_14_gram36_right : Option (Grid 12) := box30300_14_gram36_rightRows.map Grid.ofRows
theorem box30300_14_gram36_right_eq : splitChild? row30300Orientation.signs box30300_14_gram4_right 0 0 4 5 (91653375790856) true = box30300_14_gram36_right := by decide +kernel

def box30300_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram36_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_14_gram37_run0 : Option (Grid 12) := box30300_14_gram37_run0Rows.map Grid.ofRows
theorem box30300_14_gram37_run0_eq : (box30300_14_gram36_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_14_gram37_run0 := by decide +kernel

theorem box30300_14_gram37_run : box30300_14_gram36_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_14_gram37_run0 :=
  box30300_14_gram37_run0_eq

def box30300_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram37_run0 0 0 5 6 (87466478403719) false).map Grid.toRows)
def box30300_14_gram37_left : Option (Grid 12) := box30300_14_gram37_leftRows.map Grid.ofRows
theorem box30300_14_gram37_left_eq : splitChild? row30300Orientation.signs box30300_14_gram37_run0 0 0 5 6 (87466478403719) false = box30300_14_gram37_left := by decide +kernel

def box30300_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram37_run0 0 0 5 6 (87466478403719) true).map Grid.toRows)
def box30300_14_gram37_right : Option (Grid 12) := box30300_14_gram37_rightRows.map Grid.ofRows
theorem box30300_14_gram37_right_eq : splitChild? row30300Orientation.signs box30300_14_gram37_run0 0 0 5 6 (87466478403719) true = box30300_14_gram37_right := by decide +kernel

theorem box30300_14_gram53_run : box30300_14_gram37_right.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram37_right :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram37_right

def box30300_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram37_right 0 0 4 5 (81174206868831) false).map Grid.toRows)
def box30300_14_gram53_left : Option (Grid 12) := box30300_14_gram53_leftRows.map Grid.ofRows
theorem box30300_14_gram53_left_eq : splitChild? row30300Orientation.signs box30300_14_gram37_right 0 0 4 5 (81174206868831) false = box30300_14_gram53_left := by decide +kernel

def box30300_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram37_right 0 0 4 5 (81174206868831) true).map Grid.toRows)
def box30300_14_gram53_right : Option (Grid 12) := box30300_14_gram53_rightRows.map Grid.ofRows
theorem box30300_14_gram53_right_eq : splitChild? row30300Orientation.signs box30300_14_gram37_right 0 0 4 5 (81174206868831) true = box30300_14_gram53_right := by decide +kernel

theorem box30300_14_gram76_run : box30300_14_gram36_right.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram36_right :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram36_right

def box30300_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram36_right 0 0 5 6 (87466478403719) false).map Grid.toRows)
def box30300_14_gram76_left : Option (Grid 12) := box30300_14_gram76_leftRows.map Grid.ofRows
theorem box30300_14_gram76_left_eq : splitChild? row30300Orientation.signs box30300_14_gram36_right 0 0 5 6 (87466478403719) false = box30300_14_gram76_left := by decide +kernel

def box30300_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram36_right 0 0 5 6 (87466478403719) true).map Grid.toRows)
def box30300_14_gram76_right : Option (Grid 12) := box30300_14_gram76_rightRows.map Grid.ofRows
theorem box30300_14_gram76_right_eq : splitChild? row30300Orientation.signs box30300_14_gram36_right 0 0 5 6 (87466478403719) true = box30300_14_gram76_right := by decide +kernel

def box30300_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram76_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_14_gram77_run0 : Option (Grid 12) := box30300_14_gram77_run0Rows.map Grid.ofRows
theorem box30300_14_gram77_run0_eq : (box30300_14_gram76_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_14_gram77_run0 := by decide +kernel

theorem box30300_14_gram77_run : box30300_14_gram76_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_14_gram77_run0 :=
  box30300_14_gram77_run0_eq

def box30300_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram77_run0 0 0 4 5 (102132544712880) false).map Grid.toRows)
def box30300_14_gram77_left : Option (Grid 12) := box30300_14_gram77_leftRows.map Grid.ofRows
theorem box30300_14_gram77_left_eq : splitChild? row30300Orientation.signs box30300_14_gram77_run0 0 0 4 5 (102132544712880) false = box30300_14_gram77_left := by decide +kernel

def box30300_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram77_run0 0 0 4 5 (102132544712880) true).map Grid.toRows)
def box30300_14_gram77_right : Option (Grid 12) := box30300_14_gram77_rightRows.map Grid.ofRows
theorem box30300_14_gram77_right_eq : splitChild? row30300Orientation.signs box30300_14_gram77_run0 0 0 4 5 (102132544712880) true = box30300_14_gram77_right := by decide +kernel

def box30300_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram0_right.bind (run row30300Orientation.signs 7 0x31404051b465a254654250425041))).map Grid.toRows)
def box30300_14_gram128_run0 : Option (Grid 12) := box30300_14_gram128_run0Rows.map Grid.ofRows
theorem box30300_14_gram128_run0_eq : (box30300_14_gram0_right.bind (run row30300Orientation.signs 7 0x31404051b465a254654250425041)) = box30300_14_gram128_run0 := by decide +kernel

theorem box30300_14_gram128_run : box30300_14_gram0_right.bind (run row30300Orientation.signs 7 0x31404051b465a254654250425041) = box30300_14_gram128_run0 :=
  box30300_14_gram128_run0_eq

def box30300_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram128_run0 0 0 5 6 (81186014484492) false).map Grid.toRows)
def box30300_14_gram128_left : Option (Grid 12) := box30300_14_gram128_leftRows.map Grid.ofRows
theorem box30300_14_gram128_left_eq : splitChild? row30300Orientation.signs box30300_14_gram128_run0 0 0 5 6 (81186014484492) false = box30300_14_gram128_left := by decide +kernel

def box30300_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram128_run0 0 0 5 6 (81186014484492) true).map Grid.toRows)
def box30300_14_gram128_right : Option (Grid 12) := box30300_14_gram128_rightRows.map Grid.ofRows
theorem box30300_14_gram128_right_eq : splitChild? row30300Orientation.signs box30300_14_gram128_run0 0 0 5 6 (81186014484492) true = box30300_14_gram128_right := by decide +kernel

theorem box30300_14_gram129_run : box30300_14_gram128_left.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram128_left :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram128_left

def box30300_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram128_left 0 0 5 6 (54982188371601) false).map Grid.toRows)
def box30300_14_gram129_left : Option (Grid 12) := box30300_14_gram129_leftRows.map Grid.ofRows
theorem box30300_14_gram129_left_eq : splitChild? row30300Orientation.signs box30300_14_gram128_left 0 0 5 6 (54982188371601) false = box30300_14_gram129_left := by decide +kernel

def box30300_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram128_left 0 0 5 6 (54982188371601) true).map Grid.toRows)
def box30300_14_gram129_right : Option (Grid 12) := box30300_14_gram129_rightRows.map Grid.ofRows
theorem box30300_14_gram129_right_eq : splitChild? row30300Orientation.signs box30300_14_gram128_left 0 0 5 6 (54982188371601) true = box30300_14_gram129_right := by decide +kernel

def box30300_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram129_left.bind (run row30300Orientation.signs 5 0x31655310548631655362))).map Grid.toRows)
def box30300_14_gram130_run0 : Option (Grid 12) := box30300_14_gram130_run0Rows.map Grid.ofRows
theorem box30300_14_gram130_run0_eq : (box30300_14_gram129_left.bind (run row30300Orientation.signs 5 0x31655310548631655362)) = box30300_14_gram130_run0 := by decide +kernel

theorem box30300_14_gram130_run : box30300_14_gram129_left.bind (run row30300Orientation.signs 5 0x31655310548631655362) = box30300_14_gram130_run0 :=
  box30300_14_gram130_run0_eq

def box30300_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram130_run0 0 0 4 5 (133652704457810) false).map Grid.toRows)
def box30300_14_gram130_left : Option (Grid 12) := box30300_14_gram130_leftRows.map Grid.ofRows
theorem box30300_14_gram130_left_eq : splitChild? row30300Orientation.signs box30300_14_gram130_run0 0 0 4 5 (133652704457810) false = box30300_14_gram130_left := by decide +kernel

def box30300_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram130_run0 0 0 4 5 (133652704457810) true).map Grid.toRows)
def box30300_14_gram130_right : Option (Grid 12) := box30300_14_gram130_rightRows.map Grid.ofRows
theorem box30300_14_gram130_right_eq : splitChild? row30300Orientation.signs box30300_14_gram130_run0 0 0 4 5 (133652704457810) true = box30300_14_gram130_right := by decide +kernel

def box30300_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram129_right.bind (run row30300Orientation.signs 2 0x5486a654))).map Grid.toRows)
def box30300_14_gram143_run0 : Option (Grid 12) := box30300_14_gram143_run0Rows.map Grid.ofRows
theorem box30300_14_gram143_run0_eq : (box30300_14_gram129_right.bind (run row30300Orientation.signs 2 0x5486a654)) = box30300_14_gram143_run0 := by decide +kernel

theorem box30300_14_gram143_run : box30300_14_gram129_right.bind (run row30300Orientation.signs 2 0x5486a654) = box30300_14_gram143_run0 :=
  box30300_14_gram143_run0_eq

def box30300_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram143_run0 0 0 4 5 (126920247976209) false).map Grid.toRows)
def box30300_14_gram143_left : Option (Grid 12) := box30300_14_gram143_leftRows.map Grid.ofRows
theorem box30300_14_gram143_left_eq : splitChild? row30300Orientation.signs box30300_14_gram143_run0 0 0 4 5 (126920247976209) false = box30300_14_gram143_left := by decide +kernel

def box30300_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram143_run0 0 0 4 5 (126920247976209) true).map Grid.toRows)
def box30300_14_gram143_right : Option (Grid 12) := box30300_14_gram143_rightRows.map Grid.ofRows
theorem box30300_14_gram143_right_eq : splitChild? row30300Orientation.signs box30300_14_gram143_run0 0 0 4 5 (126920247976209) true = box30300_14_gram143_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
