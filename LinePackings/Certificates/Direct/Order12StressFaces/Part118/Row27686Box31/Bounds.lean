module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_31_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (209514139695972, 209698857649439)))).map Grid.toRows)
def box27686_31_start : Option (Grid 12) := box27686_31_startRows.map Grid.ofRows
theorem box27686_31_start_eq : (some (angleStart row27686Pattern row27686Cuts (209514139695972, 209698857649439))) = box27686_31_start := by decide +kernel

def box27686_31_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_start.bind (run row27686Orientation.signs 4 0xb762439091403210))).map Grid.toRows)
def box27686_31_gram0_run0 : Option (Grid 12) := box27686_31_gram0_run0Rows.map Grid.ofRows
theorem box27686_31_gram0_run0_eq : (box27686_31_start.bind (run row27686Orientation.signs 4 0xb762439091403210)) = box27686_31_gram0_run0 := by decide +kernel

theorem box27686_31_gram0_run : box27686_31_start.bind (run row27686Orientation.signs 4 0xb762439091403210) = box27686_31_gram0_run0 :=
  box27686_31_gram0_run0_eq

def box27686_31_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_run0 0 0 3 7 (22236624512231) false).map Grid.toRows)
def box27686_31_gram0_left : Option (Grid 12) := box27686_31_gram0_leftRows.map Grid.ofRows
theorem box27686_31_gram0_left_eq : splitChild? row27686Orientation.signs box27686_31_gram0_run0 0 0 3 7 (22236624512231) false = box27686_31_gram0_left := by decide +kernel

def box27686_31_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_run0 0 0 3 7 (22236624512231) true).map Grid.toRows)
def box27686_31_gram0_right : Option (Grid 12) := box27686_31_gram0_rightRows.map Grid.ofRows
theorem box27686_31_gram0_right_eq : splitChild? row27686Orientation.signs box27686_31_gram0_run0 0 0 3 7 (22236624512231) true = box27686_31_gram0_right := by decide +kernel

theorem box27686_31_gram1_run : box27686_31_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram0_left

def box27686_31_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_left 0 0 3 7 (-71494492056373) false).map Grid.toRows)
def box27686_31_gram1_left : Option (Grid 12) := box27686_31_gram1_leftRows.map Grid.ofRows
theorem box27686_31_gram1_left_eq : splitChild? row27686Orientation.signs box27686_31_gram0_left 0 0 3 7 (-71494492056373) false = box27686_31_gram1_left := by decide +kernel

def box27686_31_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_left 0 0 3 7 (-71494492056373) true).map Grid.toRows)
def box27686_31_gram1_right : Option (Grid 12) := box27686_31_gram1_rightRows.map Grid.ofRows
theorem box27686_31_gram1_right_eq : splitChild? row27686Orientation.signs box27686_31_gram0_left 0 0 3 7 (-71494492056373) true = box27686_31_gram1_right := by decide +kernel

theorem box27686_31_gram35_run : box27686_31_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1_right

def box27686_31_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1_right 0 0 1 7 (-120062480888715) false).map Grid.toRows)
def box27686_31_gram35_left : Option (Grid 12) := box27686_31_gram35_leftRows.map Grid.ofRows
theorem box27686_31_gram35_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1_right 0 0 1 7 (-120062480888715) false = box27686_31_gram35_left := by decide +kernel

def box27686_31_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1_right 0 0 1 7 (-120062480888715) true).map Grid.toRows)
def box27686_31_gram35_right : Option (Grid 12) := box27686_31_gram35_rightRows.map Grid.ofRows
theorem box27686_31_gram35_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1_right 0 0 1 7 (-120062480888715) true = box27686_31_gram35_right := by decide +kernel

theorem box27686_31_gram36_run : box27686_31_gram35_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram35_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram35_left

def box27686_31_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram35_left 0 0 1 10 (120062480888714) false).map Grid.toRows)
def box27686_31_gram36_left : Option (Grid 12) := box27686_31_gram36_leftRows.map Grid.ofRows
theorem box27686_31_gram36_left_eq : splitChild? row27686Orientation.signs box27686_31_gram35_left 0 0 1 10 (120062480888714) false = box27686_31_gram36_left := by decide +kernel

def box27686_31_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram35_left 0 0 1 10 (120062480888714) true).map Grid.toRows)
def box27686_31_gram36_right : Option (Grid 12) := box27686_31_gram36_rightRows.map Grid.ofRows
theorem box27686_31_gram36_right_eq : splitChild? row27686Orientation.signs box27686_31_gram35_left 0 0 1 10 (120062480888714) true = box27686_31_gram36_right := by decide +kernel

theorem box27686_31_gram37_run : box27686_31_gram36_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram36_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram36_left

def box27686_31_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram36_left 0 0 3 7 (-24628933772071) false).map Grid.toRows)
def box27686_31_gram37_left : Option (Grid 12) := box27686_31_gram37_leftRows.map Grid.ofRows
theorem box27686_31_gram37_left_eq : splitChild? row27686Orientation.signs box27686_31_gram36_left 0 0 3 7 (-24628933772071) false = box27686_31_gram37_left := by decide +kernel

def box27686_31_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram36_left 0 0 3 7 (-24628933772071) true).map Grid.toRows)
def box27686_31_gram37_right : Option (Grid 12) := box27686_31_gram37_rightRows.map Grid.ofRows
theorem box27686_31_gram37_right_eq : splitChild? row27686Orientation.signs box27686_31_gram36_left 0 0 3 7 (-24628933772071) true = box27686_31_gram37_right := by decide +kernel

theorem box27686_31_gram128_run : box27686_31_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram36_right

def box27686_31_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram36_right 0 0 3 7 (-24628933772071) false).map Grid.toRows)
def box27686_31_gram128_left : Option (Grid 12) := box27686_31_gram128_leftRows.map Grid.ofRows
theorem box27686_31_gram128_left_eq : splitChild? row27686Orientation.signs box27686_31_gram36_right 0 0 3 7 (-24628933772071) false = box27686_31_gram128_left := by decide +kernel

def box27686_31_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram36_right 0 0 3 7 (-24628933772071) true).map Grid.toRows)
def box27686_31_gram128_right : Option (Grid 12) := box27686_31_gram128_rightRows.map Grid.ofRows
theorem box27686_31_gram128_right_eq : splitChild? row27686Orientation.signs box27686_31_gram36_right 0 0 3 7 (-24628933772071) true = box27686_31_gram128_right := by decide +kernel

theorem box27686_31_gram180_run : box27686_31_gram128_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram128_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram128_right

def box27686_31_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram128_right 0 0 1 10 (164880669269076) false).map Grid.toRows)
def box27686_31_gram180_left : Option (Grid 12) := box27686_31_gram180_leftRows.map Grid.ofRows
theorem box27686_31_gram180_left_eq : splitChild? row27686Orientation.signs box27686_31_gram128_right 0 0 1 10 (164880669269076) false = box27686_31_gram180_left := by decide +kernel

def box27686_31_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram128_right 0 0 1 10 (164880669269076) true).map Grid.toRows)
def box27686_31_gram180_right : Option (Grid 12) := box27686_31_gram180_rightRows.map Grid.ofRows
theorem box27686_31_gram180_right_eq : splitChild? row27686Orientation.signs box27686_31_gram128_right 0 0 1 10 (164880669269076) true = box27686_31_gram180_right := by decide +kernel

theorem box27686_31_gram181_run : box27686_31_gram180_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram180_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram180_left

def box27686_31_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram180_left 0 0 1 7 (-158923212244651) false).map Grid.toRows)
def box27686_31_gram181_left : Option (Grid 12) := box27686_31_gram181_leftRows.map Grid.ofRows
theorem box27686_31_gram181_left_eq : splitChild? row27686Orientation.signs box27686_31_gram180_left 0 0 1 7 (-158923212244651) false = box27686_31_gram181_left := by decide +kernel

def box27686_31_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram180_left 0 0 1 7 (-158923212244651) true).map Grid.toRows)
def box27686_31_gram181_right : Option (Grid 12) := box27686_31_gram181_rightRows.map Grid.ofRows
theorem box27686_31_gram181_right_eq : splitChild? row27686Orientation.signs box27686_31_gram180_left 0 0 1 7 (-158923212244651) true = box27686_31_gram181_right := by decide +kernel

def box27686_31_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram181_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_31_gram183_run0 : Option (Grid 12) := box27686_31_gram183_run0Rows.map Grid.ofRows
theorem box27686_31_gram183_run0_eq : (box27686_31_gram181_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram183_run0 := by decide +kernel

theorem box27686_31_gram183_run : box27686_31_gram181_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram183_run0 :=
  box27686_31_gram183_run0_eq

def box27686_31_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram183_run0 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram183_left : Option (Grid 12) := box27686_31_gram183_leftRows.map Grid.ofRows
theorem box27686_31_gram183_left_eq : splitChild? row27686Orientation.signs box27686_31_gram183_run0 0 0 3 7 (-1196154629920) false = box27686_31_gram183_left := by decide +kernel

def box27686_31_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram183_run0 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram183_right : Option (Grid 12) := box27686_31_gram183_rightRows.map Grid.ofRows
theorem box27686_31_gram183_right_eq : splitChild? row27686Orientation.signs box27686_31_gram183_run0 0 0 3 7 (-1196154629920) true = box27686_31_gram183_right := by decide +kernel

theorem box27686_31_gram184_run : box27686_31_gram183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram183_left

def box27686_31_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram183_left 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram184_left : Option (Grid 12) := box27686_31_gram184_leftRows.map Grid.ofRows
theorem box27686_31_gram184_left_eq : splitChild? row27686Orientation.signs box27686_31_gram183_left 0 0 1 10 (142471575078895) false = box27686_31_gram184_left := by decide +kernel

def box27686_31_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram183_left 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram184_right : Option (Grid 12) := box27686_31_gram184_rightRows.map Grid.ofRows
theorem box27686_31_gram184_right_eq : splitChild? row27686Orientation.signs box27686_31_gram183_left 0 0 1 10 (142471575078895) true = box27686_31_gram184_right := by decide +kernel

def box27686_31_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram184_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
def box27686_31_gram216_run0 : Option (Grid 12) := box27686_31_gram216_run0Rows.map Grid.ofRows
theorem box27686_31_gram216_run0_eq : (box27686_31_gram184_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_31_gram216_run0 := by decide +kernel

theorem box27686_31_gram216_run : box27686_31_gram184_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_31_gram216_run0 :=
  box27686_31_gram216_run0_eq

def box27686_31_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram216_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
def box27686_31_gram216_left : Option (Grid 12) := box27686_31_gram216_leftRows.map Grid.ofRows
theorem box27686_31_gram216_left_eq : splitChild? row27686Orientation.signs box27686_31_gram216_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram216_left := by decide +kernel

def box27686_31_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram216_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
def box27686_31_gram216_right : Option (Grid 12) := box27686_31_gram216_rightRows.map Grid.ofRows
theorem box27686_31_gram216_right_eq : splitChild? row27686Orientation.signs box27686_31_gram216_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram216_right := by decide +kernel

def box27686_31_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram183_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
def box27686_31_gram247_run0 : Option (Grid 12) := box27686_31_gram247_run0Rows.map Grid.ofRows
theorem box27686_31_gram247_run0_eq : (box27686_31_gram183_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram247_run0 := by decide +kernel

theorem box27686_31_gram247_run : box27686_31_gram183_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram247_run0 :=
  box27686_31_gram247_run0_eq

def box27686_31_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram247_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram247_left : Option (Grid 12) := box27686_31_gram247_leftRows.map Grid.ofRows
theorem box27686_31_gram247_left_eq : splitChild? row27686Orientation.signs box27686_31_gram247_run0 0 0 1 10 (142471575078895) false = box27686_31_gram247_left := by decide +kernel

def box27686_31_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram247_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram247_right : Option (Grid 12) := box27686_31_gram247_rightRows.map Grid.ofRows
theorem box27686_31_gram247_right_eq : splitChild? row27686Orientation.signs box27686_31_gram247_run0 0 0 1 10 (142471575078895) true = box27686_31_gram247_right := by decide +kernel

theorem box27686_31_gram289_run : box27686_31_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram35_right

def box27686_31_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram35_right 0 0 1 10 (120062480888714) false).map Grid.toRows)
def box27686_31_gram289_left : Option (Grid 12) := box27686_31_gram289_leftRows.map Grid.ofRows
theorem box27686_31_gram289_left_eq : splitChild? row27686Orientation.signs box27686_31_gram35_right 0 0 1 10 (120062480888714) false = box27686_31_gram289_left := by decide +kernel

def box27686_31_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram35_right 0 0 1 10 (120062480888714) true).map Grid.toRows)
def box27686_31_gram289_right : Option (Grid 12) := box27686_31_gram289_rightRows.map Grid.ofRows
theorem box27686_31_gram289_right_eq : splitChild? row27686Orientation.signs box27686_31_gram35_right 0 0 1 10 (120062480888714) true = box27686_31_gram289_right := by decide +kernel

theorem box27686_31_gram290_run : box27686_31_gram289_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram289_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram289_left

def box27686_31_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram289_left 0 0 3 7 (-24628933772071) false).map Grid.toRows)
def box27686_31_gram290_left : Option (Grid 12) := box27686_31_gram290_leftRows.map Grid.ofRows
theorem box27686_31_gram290_left_eq : splitChild? row27686Orientation.signs box27686_31_gram289_left 0 0 3 7 (-24628933772071) false = box27686_31_gram290_left := by decide +kernel

def box27686_31_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram289_left 0 0 3 7 (-24628933772071) true).map Grid.toRows)
def box27686_31_gram290_right : Option (Grid 12) := box27686_31_gram290_rightRows.map Grid.ofRows
theorem box27686_31_gram290_right_eq : splitChild? row27686Orientation.signs box27686_31_gram289_left 0 0 3 7 (-24628933772071) true = box27686_31_gram290_right := by decide +kernel

def box27686_31_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram290_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_31_gram291_run0 : Option (Grid 12) := box27686_31_gram291_run0Rows.map Grid.ofRows
theorem box27686_31_gram291_run0_eq : (box27686_31_gram290_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_31_gram291_run0 := by decide +kernel

theorem box27686_31_gram291_run : box27686_31_gram290_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_31_gram291_run0 :=
  box27686_31_gram291_run0_eq

def box27686_31_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram291_run0 0 0 1 7 (-75244292508353) false).map Grid.toRows)
def box27686_31_gram291_left : Option (Grid 12) := box27686_31_gram291_leftRows.map Grid.ofRows
theorem box27686_31_gram291_left_eq : splitChild? row27686Orientation.signs box27686_31_gram291_run0 0 0 1 7 (-75244292508353) false = box27686_31_gram291_left := by decide +kernel

def box27686_31_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram291_run0 0 0 1 7 (-75244292508353) true).map Grid.toRows)
def box27686_31_gram291_right : Option (Grid 12) := box27686_31_gram291_rightRows.map Grid.ofRows
theorem box27686_31_gram291_right_eq : splitChild? row27686Orientation.signs box27686_31_gram291_run0 0 0 1 7 (-75244292508353) true = box27686_31_gram291_right := by decide +kernel

theorem box27686_31_gram292_run : box27686_31_gram291_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram291_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram291_left

def box27686_31_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram291_left 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram292_left : Option (Grid 12) := box27686_31_gram292_leftRows.map Grid.ofRows
theorem box27686_31_gram292_left_eq : splitChild? row27686Orientation.signs box27686_31_gram291_left 0 0 1 10 (75244292508352) false = box27686_31_gram292_left := by decide +kernel

def box27686_31_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram291_left 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram292_right : Option (Grid 12) := box27686_31_gram292_rightRows.map Grid.ofRows
theorem box27686_31_gram292_right_eq : splitChild? row27686Orientation.signs box27686_31_gram291_left 0 0 1 10 (75244292508352) true = box27686_31_gram292_right := by decide +kernel

def box27686_31_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram292_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_31_gram304_run0 : Option (Grid 12) := box27686_31_gram304_run0Rows.map Grid.ofRows
theorem box27686_31_gram304_run0_eq : (box27686_31_gram292_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram304_run0 := by decide +kernel

theorem box27686_31_gram304_run : box27686_31_gram292_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram304_run0 :=
  box27686_31_gram304_run0_eq

def box27686_31_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_run0 0 0 3 7 (-48061712914222) false).map Grid.toRows)
def box27686_31_gram304_left : Option (Grid 12) := box27686_31_gram304_leftRows.map Grid.ofRows
theorem box27686_31_gram304_left_eq : splitChild? row27686Orientation.signs box27686_31_gram304_run0 0 0 3 7 (-48061712914222) false = box27686_31_gram304_left := by decide +kernel

def box27686_31_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_run0 0 0 3 7 (-48061712914222) true).map Grid.toRows)
def box27686_31_gram304_right : Option (Grid 12) := box27686_31_gram304_rightRows.map Grid.ofRows
theorem box27686_31_gram304_right_eq : splitChild? row27686Orientation.signs box27686_31_gram304_run0 0 0 3 7 (-48061712914222) true = box27686_31_gram304_right := by decide +kernel

theorem box27686_31_gram308_run : box27686_31_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram304_right

def box27686_31_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_right 0 0 1 7 (-97653386698534) false).map Grid.toRows)
def box27686_31_gram308_left : Option (Grid 12) := box27686_31_gram308_leftRows.map Grid.ofRows
theorem box27686_31_gram308_left_eq : splitChild? row27686Orientation.signs box27686_31_gram304_right 0 0 1 7 (-97653386698534) false = box27686_31_gram308_left := by decide +kernel

def box27686_31_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_right 0 0 1 7 (-97653386698534) true).map Grid.toRows)
def box27686_31_gram308_right : Option (Grid 12) := box27686_31_gram308_rightRows.map Grid.ofRows
theorem box27686_31_gram308_right_eq : splitChild? row27686Orientation.signs box27686_31_gram304_right 0 0 1 7 (-97653386698534) true = box27686_31_gram308_right := by decide +kernel

def box27686_31_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram308_right.bind (run row27686Orientation.signs 4 0x9230327087a3a371))).map Grid.toRows)
def box27686_31_gram320_run0 : Option (Grid 12) := box27686_31_gram320_run0Rows.map Grid.ofRows
theorem box27686_31_gram320_run0_eq : (box27686_31_gram308_right.bind (run row27686Orientation.signs 4 0x9230327087a3a371)) = box27686_31_gram320_run0 := by decide +kernel

theorem box27686_31_gram320_run : box27686_31_gram308_right.bind (run row27686Orientation.signs 4 0x9230327087a3a371) = box27686_31_gram320_run0 :=
  box27686_31_gram320_run0_eq

def box27686_31_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram320_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram320_left : Option (Grid 12) := box27686_31_gram320_leftRows.map Grid.ofRows
theorem box27686_31_gram320_left_eq : splitChild? row27686Orientation.signs box27686_31_gram320_run0 0 0 1 10 (97653386698533) false = box27686_31_gram320_left := by decide +kernel

def box27686_31_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram320_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram320_right : Option (Grid 12) := box27686_31_gram320_rightRows.map Grid.ofRows
theorem box27686_31_gram320_right_eq : splitChild? row27686Orientation.signs box27686_31_gram320_run0 0 0 1 10 (97653386698533) true = box27686_31_gram320_right := by decide +kernel

def box27686_31_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram291_right.bind (run row27686Orientation.signs 2 0x70327031))).map Grid.toRows)
def box27686_31_gram347_run0 : Option (Grid 12) := box27686_31_gram347_run0Rows.map Grid.ofRows
theorem box27686_31_gram347_run0_eq : (box27686_31_gram291_right.bind (run row27686Orientation.signs 2 0x70327031)) = box27686_31_gram347_run0 := by decide +kernel

theorem box27686_31_gram347_run : box27686_31_gram291_right.bind (run row27686Orientation.signs 2 0x70327031) = box27686_31_gram347_run0 :=
  box27686_31_gram347_run0_eq

def box27686_31_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram347_run0 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram347_left : Option (Grid 12) := box27686_31_gram347_leftRows.map Grid.ofRows
theorem box27686_31_gram347_left_eq : splitChild? row27686Orientation.signs box27686_31_gram347_run0 0 0 1 10 (75244292508352) false = box27686_31_gram347_left := by decide +kernel

def box27686_31_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram347_run0 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram347_right : Option (Grid 12) := box27686_31_gram347_rightRows.map Grid.ofRows
theorem box27686_31_gram347_right_eq : splitChild? row27686Orientation.signs box27686_31_gram347_run0 0 0 1 10 (75244292508352) true = box27686_31_gram347_right := by decide +kernel

theorem box27686_31_gram359_run : box27686_31_gram347_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram347_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram347_right

def box27686_31_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram347_right 0 0 3 7 (-48061712914222) false).map Grid.toRows)
def box27686_31_gram359_left : Option (Grid 12) := box27686_31_gram359_leftRows.map Grid.ofRows
theorem box27686_31_gram359_left_eq : splitChild? row27686Orientation.signs box27686_31_gram347_right 0 0 3 7 (-48061712914222) false = box27686_31_gram359_left := by decide +kernel

def box27686_31_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram347_right 0 0 3 7 (-48061712914222) true).map Grid.toRows)
def box27686_31_gram359_right : Option (Grid 12) := box27686_31_gram359_rightRows.map Grid.ofRows
theorem box27686_31_gram359_right_eq : splitChild? row27686Orientation.signs box27686_31_gram347_right 0 0 3 7 (-48061712914222) true = box27686_31_gram359_right := by decide +kernel

def box27686_31_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram359_right.bind (run row27686Orientation.signs 14 0x87a32173a37121303210217321303210217321303210217321303270))).map Grid.toRows)
def box27686_31_gram361_run0 : Option (Grid 12) := box27686_31_gram361_run0Rows.map Grid.ofRows
theorem box27686_31_gram361_run0_eq : (box27686_31_gram359_right.bind (run row27686Orientation.signs 14 0x87a32173a37121303210217321303210217321303210217321303270)) = box27686_31_gram361_run0 := by decide +kernel

theorem box27686_31_gram361_run : box27686_31_gram359_right.bind (run row27686Orientation.signs 14 0x87a32173a37121303210217321303210217321303210217321303270) = box27686_31_gram361_run0 :=
  box27686_31_gram361_run0_eq

def box27686_31_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram361_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram361_left : Option (Grid 12) := box27686_31_gram361_leftRows.map Grid.ofRows
theorem box27686_31_gram361_left_eq : splitChild? row27686Orientation.signs box27686_31_gram361_run0 0 0 1 10 (97653386698533) false = box27686_31_gram361_left := by decide +kernel

def box27686_31_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram361_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram361_right : Option (Grid 12) := box27686_31_gram361_rightRows.map Grid.ofRows
theorem box27686_31_gram361_right_eq : splitChild? row27686Orientation.signs box27686_31_gram361_run0 0 0 1 10 (97653386698533) true = box27686_31_gram361_right := by decide +kernel

theorem box27686_31_gram382_run : box27686_31_gram290_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram290_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram290_right

def box27686_31_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram290_right 0 0 1 7 (-75244292508353) false).map Grid.toRows)
def box27686_31_gram382_left : Option (Grid 12) := box27686_31_gram382_leftRows.map Grid.ofRows
theorem box27686_31_gram382_left_eq : splitChild? row27686Orientation.signs box27686_31_gram290_right 0 0 1 7 (-75244292508353) false = box27686_31_gram382_left := by decide +kernel

def box27686_31_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram290_right 0 0 1 7 (-75244292508353) true).map Grid.toRows)
def box27686_31_gram382_right : Option (Grid 12) := box27686_31_gram382_rightRows.map Grid.ofRows
theorem box27686_31_gram382_right_eq : splitChild? row27686Orientation.signs box27686_31_gram290_right 0 0 1 7 (-75244292508353) true = box27686_31_gram382_right := by decide +kernel

theorem box27686_31_gram383_run : box27686_31_gram382_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram382_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram382_left

def box27686_31_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram382_left 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram383_left : Option (Grid 12) := box27686_31_gram383_leftRows.map Grid.ofRows
theorem box27686_31_gram383_left_eq : splitChild? row27686Orientation.signs box27686_31_gram382_left 0 0 1 10 (75244292508352) false = box27686_31_gram383_left := by decide +kernel

def box27686_31_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram382_left 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram383_right : Option (Grid 12) := box27686_31_gram383_rightRows.map Grid.ofRows
theorem box27686_31_gram383_right_eq : splitChild? row27686Orientation.signs box27686_31_gram382_left 0 0 1 10 (75244292508352) true = box27686_31_gram383_right := by decide +kernel

theorem box27686_31_gram405_run : box27686_31_gram383_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram383_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram383_right

def box27686_31_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram383_right 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram405_left : Option (Grid 12) := box27686_31_gram405_leftRows.map Grid.ofRows
theorem box27686_31_gram405_left_eq : splitChild? row27686Orientation.signs box27686_31_gram383_right 0 0 3 7 (-1196154629920) false = box27686_31_gram405_left := by decide +kernel

def box27686_31_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram383_right 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram405_right : Option (Grid 12) := box27686_31_gram405_rightRows.map Grid.ofRows
theorem box27686_31_gram405_right_eq : splitChild? row27686Orientation.signs box27686_31_gram383_right 0 0 3 7 (-1196154629920) true = box27686_31_gram405_right := by decide +kernel

theorem box27686_31_gram406_run : box27686_31_gram405_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram405_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram405_left

def box27686_31_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram405_left 0 0 1 7 (-97653386698534) false).map Grid.toRows)
def box27686_31_gram406_left : Option (Grid 12) := box27686_31_gram406_leftRows.map Grid.ofRows
theorem box27686_31_gram406_left_eq : splitChild? row27686Orientation.signs box27686_31_gram405_left 0 0 1 7 (-97653386698534) false = box27686_31_gram406_left := by decide +kernel

def box27686_31_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram405_left 0 0 1 7 (-97653386698534) true).map Grid.toRows)
def box27686_31_gram406_right : Option (Grid 12) := box27686_31_gram406_rightRows.map Grid.ofRows
theorem box27686_31_gram406_right_eq : splitChild? row27686Orientation.signs box27686_31_gram405_left 0 0 1 7 (-97653386698534) true = box27686_31_gram406_right := by decide +kernel

def box27686_31_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram406_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram422_run0 : Option (Grid 12) := box27686_31_gram422_run0Rows.map Grid.ofRows
theorem box27686_31_gram422_run0_eq : (box27686_31_gram406_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram422_run0 := by decide +kernel

theorem box27686_31_gram422_run : box27686_31_gram406_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram422_run0 :=
  box27686_31_gram422_run0_eq

def box27686_31_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram422_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram422_left : Option (Grid 12) := box27686_31_gram422_leftRows.map Grid.ofRows
theorem box27686_31_gram422_left_eq : splitChild? row27686Orientation.signs box27686_31_gram422_run0 0 0 1 10 (97653386698533) false = box27686_31_gram422_left := by decide +kernel

def box27686_31_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram422_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram422_right : Option (Grid 12) := box27686_31_gram422_rightRows.map Grid.ofRows
theorem box27686_31_gram422_right_eq : splitChild? row27686Orientation.signs box27686_31_gram422_run0 0 0 1 10 (97653386698533) true = box27686_31_gram422_right := by decide +kernel

def box27686_31_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram422_right.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471))).map Grid.toRows)
def box27686_31_gram430_run0 : Option (Grid 12) := box27686_31_gram430_run0Rows.map Grid.ofRows
theorem box27686_31_gram430_run0_eq : (box27686_31_gram422_right.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471)) = box27686_31_gram430_run0 := by decide +kernel

theorem box27686_31_gram430_run : box27686_31_gram422_right.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471) = box27686_31_gram430_run0 :=
  box27686_31_gram430_run0_eq

def box27686_31_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram430_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram430_left : Option (Grid 12) := box27686_31_gram430_leftRows.map Grid.ofRows
theorem box27686_31_gram430_left_eq : splitChild? row27686Orientation.signs box27686_31_gram430_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram430_left := by decide +kernel

def box27686_31_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram430_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram430_right : Option (Grid 12) := box27686_31_gram430_rightRows.map Grid.ofRows
theorem box27686_31_gram430_right_eq : splitChild? row27686Orientation.signs box27686_31_gram430_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram430_right := by decide +kernel

theorem box27686_31_gram455_run : box27686_31_gram405_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram405_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram405_right

def box27686_31_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram405_right 0 0 1 7 (-97653386698534) false).map Grid.toRows)
def box27686_31_gram455_left : Option (Grid 12) := box27686_31_gram455_leftRows.map Grid.ofRows
theorem box27686_31_gram455_left_eq : splitChild? row27686Orientation.signs box27686_31_gram405_right 0 0 1 7 (-97653386698534) false = box27686_31_gram455_left := by decide +kernel

def box27686_31_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram405_right 0 0 1 7 (-97653386698534) true).map Grid.toRows)
def box27686_31_gram455_right : Option (Grid 12) := box27686_31_gram455_rightRows.map Grid.ofRows
theorem box27686_31_gram455_right_eq : splitChild? row27686Orientation.signs box27686_31_gram405_right 0 0 1 7 (-97653386698534) true = box27686_31_gram455_right := by decide +kernel

theorem box27686_31_gram488_run : box27686_31_gram382_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram382_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram382_right

def box27686_31_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram382_right 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram488_left : Option (Grid 12) := box27686_31_gram488_leftRows.map Grid.ofRows
theorem box27686_31_gram488_left_eq : splitChild? row27686Orientation.signs box27686_31_gram382_right 0 0 1 10 (75244292508352) false = box27686_31_gram488_left := by decide +kernel

def box27686_31_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram382_right 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram488_right : Option (Grid 12) := box27686_31_gram488_rightRows.map Grid.ofRows
theorem box27686_31_gram488_right_eq : splitChild? row27686Orientation.signs box27686_31_gram382_right 0 0 1 10 (75244292508352) true = box27686_31_gram488_right := by decide +kernel

theorem box27686_31_gram489_run : box27686_31_gram488_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram488_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram488_left

def box27686_31_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram488_left 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram489_left : Option (Grid 12) := box27686_31_gram489_leftRows.map Grid.ofRows
theorem box27686_31_gram489_left_eq : splitChild? row27686Orientation.signs box27686_31_gram488_left 0 0 3 7 (-1196154629920) false = box27686_31_gram489_left := by decide +kernel

def box27686_31_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram488_left 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram489_right : Option (Grid 12) := box27686_31_gram489_rightRows.map Grid.ofRows
theorem box27686_31_gram489_right_eq : splitChild? row27686Orientation.signs box27686_31_gram488_left 0 0 3 7 (-1196154629920) true = box27686_31_gram489_right := by decide +kernel

def box27686_31_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram489_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_31_gram505_run0 : Option (Grid 12) := box27686_31_gram505_run0Rows.map Grid.ofRows
theorem box27686_31_gram505_run0_eq : (box27686_31_gram489_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_31_gram505_run0 := by decide +kernel

theorem box27686_31_gram505_run : box27686_31_gram489_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_31_gram505_run0 :=
  box27686_31_gram505_run0_eq

def box27686_31_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram505_run0 0 0 1 7 (-52835198318172) false).map Grid.toRows)
def box27686_31_gram505_left : Option (Grid 12) := box27686_31_gram505_leftRows.map Grid.ofRows
theorem box27686_31_gram505_left_eq : splitChild? row27686Orientation.signs box27686_31_gram505_run0 0 0 1 7 (-52835198318172) false = box27686_31_gram505_left := by decide +kernel

def box27686_31_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram505_run0 0 0 1 7 (-52835198318172) true).map Grid.toRows)
def box27686_31_gram505_right : Option (Grid 12) := box27686_31_gram505_rightRows.map Grid.ofRows
theorem box27686_31_gram505_right_eq : splitChild? row27686Orientation.signs box27686_31_gram505_run0 0 0 1 7 (-52835198318172) true = box27686_31_gram505_right := by decide +kernel

def box27686_31_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram505_right.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130))).map Grid.toRows)
def box27686_31_gram515_run0 : Option (Grid 12) := box27686_31_gram515_run0Rows.map Grid.ofRows
theorem box27686_31_gram515_run0_eq : (box27686_31_gram505_right.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130)) = box27686_31_gram515_run0 := by decide +kernel

theorem box27686_31_gram515_run : box27686_31_gram505_right.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130) = box27686_31_gram515_run0 :=
  box27686_31_gram515_run0_eq

def box27686_31_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram515_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
def box27686_31_gram515_left : Option (Grid 12) := box27686_31_gram515_leftRows.map Grid.ofRows
theorem box27686_31_gram515_left_eq : splitChild? row27686Orientation.signs box27686_31_gram515_run0 0 0 1 10 (52835198318171) false = box27686_31_gram515_left := by decide +kernel

def box27686_31_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram515_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
def box27686_31_gram515_right : Option (Grid 12) := box27686_31_gram515_rightRows.map Grid.ofRows
theorem box27686_31_gram515_right_eq : splitChild? row27686Orientation.signs box27686_31_gram515_run0 0 0 1 10 (52835198318171) true = box27686_31_gram515_right := by decide +kernel

theorem box27686_31_gram528_run : box27686_31_gram488_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram488_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram488_right

def box27686_31_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram488_right 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram528_left : Option (Grid 12) := box27686_31_gram528_leftRows.map Grid.ofRows
theorem box27686_31_gram528_left_eq : splitChild? row27686Orientation.signs box27686_31_gram488_right 0 0 3 7 (-1196154629920) false = box27686_31_gram528_left := by decide +kernel

def box27686_31_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram488_right 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram528_right : Option (Grid 12) := box27686_31_gram528_rightRows.map Grid.ofRows
theorem box27686_31_gram528_right_eq : splitChild? row27686Orientation.signs box27686_31_gram488_right 0 0 3 7 (-1196154629920) true = box27686_31_gram528_right := by decide +kernel

def box27686_31_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram528_left.bind (run row27686Orientation.signs 12 0x213021733210217321303210217332702130703270313270))).map Grid.toRows)
def box27686_31_gram529_run0 : Option (Grid 12) := box27686_31_gram529_run0Rows.map Grid.ofRows
theorem box27686_31_gram529_run0_eq : (box27686_31_gram528_left.bind (run row27686Orientation.signs 12 0x213021733210217321303210217332702130703270313270)) = box27686_31_gram529_run0 := by decide +kernel

theorem box27686_31_gram529_run : box27686_31_gram528_left.bind (run row27686Orientation.signs 12 0x213021733210217321303210217332702130703270313270) = box27686_31_gram529_run0 :=
  box27686_31_gram529_run0_eq

def box27686_31_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram529_run0 0 0 1 7 (-52835198318172) false).map Grid.toRows)
def box27686_31_gram529_left : Option (Grid 12) := box27686_31_gram529_leftRows.map Grid.ofRows
theorem box27686_31_gram529_left_eq : splitChild? row27686Orientation.signs box27686_31_gram529_run0 0 0 1 7 (-52835198318172) false = box27686_31_gram529_left := by decide +kernel

def box27686_31_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram529_run0 0 0 1 7 (-52835198318172) true).map Grid.toRows)
def box27686_31_gram529_right : Option (Grid 12) := box27686_31_gram529_rightRows.map Grid.ofRows
theorem box27686_31_gram529_right_eq : splitChild? row27686Orientation.signs box27686_31_gram529_run0 0 0 1 7 (-52835198318172) true = box27686_31_gram529_right := by decide +kernel

def box27686_31_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram529_left.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
def box27686_31_gram530_run0 : Option (Grid 12) := box27686_31_gram530_run0Rows.map Grid.ofRows
theorem box27686_31_gram530_run0_eq : (box27686_31_gram529_left.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_31_gram530_run0 := by decide +kernel

theorem box27686_31_gram530_run : box27686_31_gram529_left.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_31_gram530_run0 :=
  box27686_31_gram530_run0_eq

def box27686_31_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram530_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram530_left : Option (Grid 12) := box27686_31_gram530_leftRows.map Grid.ofRows
theorem box27686_31_gram530_left_eq : splitChild? row27686Orientation.signs box27686_31_gram530_run0 0 0 1 10 (97653386698533) false = box27686_31_gram530_left := by decide +kernel

def box27686_31_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram530_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram530_right : Option (Grid 12) := box27686_31_gram530_rightRows.map Grid.ofRows
theorem box27686_31_gram530_right_eq : splitChild? row27686Orientation.signs box27686_31_gram530_run0 0 0 1 10 (97653386698533) true = box27686_31_gram530_right := by decide +kernel

def box27686_31_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram530_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
def box27686_31_gram544_run0 : Option (Grid 12) := box27686_31_gram544_run0Rows.map Grid.ofRows
theorem box27686_31_gram544_run0_eq : (box27686_31_gram530_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_31_gram544_run0 := by decide +kernel

theorem box27686_31_gram544_run : box27686_31_gram530_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_31_gram544_run0 :=
  box27686_31_gram544_run0_eq

def box27686_31_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram544_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram544_left : Option (Grid 12) := box27686_31_gram544_leftRows.map Grid.ofRows
theorem box27686_31_gram544_left_eq : splitChild? row27686Orientation.signs box27686_31_gram544_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram544_left := by decide +kernel

def box27686_31_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram544_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram544_right : Option (Grid 12) := box27686_31_gram544_rightRows.map Grid.ofRows
theorem box27686_31_gram544_right_eq : splitChild? row27686Orientation.signs box27686_31_gram544_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram544_right := by decide +kernel

def box27686_31_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram544_left.bind (run row27686Orientation.signs 11 0x21303210217321306320321021732130321075a32173))).map Grid.toRows)
def box27686_31_gram545_run0 : Option (Grid 12) := box27686_31_gram545_run0Rows.map Grid.ofRows
theorem box27686_31_gram545_run0_eq : (box27686_31_gram544_left.bind (run row27686Orientation.signs 11 0x21303210217321306320321021732130321075a32173)) = box27686_31_gram545_run0 := by decide +kernel

theorem box27686_31_gram545_run : box27686_31_gram544_left.bind (run row27686Orientation.signs 11 0x21303210217321306320321021732130321075a32173) = box27686_31_gram545_run0 :=
  box27686_31_gram545_run0_eq

def box27686_31_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram545_run0 0 0 1 7 (-64039745413263) false).map Grid.toRows)
def box27686_31_gram545_left : Option (Grid 12) := box27686_31_gram545_leftRows.map Grid.ofRows
theorem box27686_31_gram545_left_eq : splitChild? row27686Orientation.signs box27686_31_gram545_run0 0 0 1 7 (-64039745413263) false = box27686_31_gram545_left := by decide +kernel

def box27686_31_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram545_run0 0 0 1 7 (-64039745413263) true).map Grid.toRows)
def box27686_31_gram545_right : Option (Grid 12) := box27686_31_gram545_rightRows.map Grid.ofRows
theorem box27686_31_gram545_right_eq : splitChild? row27686Orientation.signs box27686_31_gram545_run0 0 0 1 7 (-64039745413263) true = box27686_31_gram545_right := by decide +kernel

def box27686_31_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram528_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_31_gram572_run0 : Option (Grid 12) := box27686_31_gram572_run0Rows.map Grid.ofRows
theorem box27686_31_gram572_run0_eq : (box27686_31_gram528_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram572_run0 := by decide +kernel

theorem box27686_31_gram572_run : box27686_31_gram528_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram572_run0 :=
  box27686_31_gram572_run0_eq

def box27686_31_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram572_run0 0 0 1 7 (-52835198318172) false).map Grid.toRows)
def box27686_31_gram572_left : Option (Grid 12) := box27686_31_gram572_leftRows.map Grid.ofRows
theorem box27686_31_gram572_left_eq : splitChild? row27686Orientation.signs box27686_31_gram572_run0 0 0 1 7 (-52835198318172) false = box27686_31_gram572_left := by decide +kernel

def box27686_31_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram572_run0 0 0 1 7 (-52835198318172) true).map Grid.toRows)
def box27686_31_gram572_right : Option (Grid 12) := box27686_31_gram572_rightRows.map Grid.ofRows
theorem box27686_31_gram572_right_eq : splitChild? row27686Orientation.signs box27686_31_gram572_run0 0 0 1 7 (-52835198318172) true = box27686_31_gram572_right := by decide +kernel

def box27686_31_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram572_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_31_gram573_run0 : Option (Grid 12) := box27686_31_gram573_run0Rows.map Grid.ofRows
theorem box27686_31_gram573_run0_eq : (box27686_31_gram572_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_31_gram573_run0 := by decide +kernel

theorem box27686_31_gram573_run : box27686_31_gram572_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_31_gram573_run0 :=
  box27686_31_gram573_run0_eq

def box27686_31_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram573_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram573_left : Option (Grid 12) := box27686_31_gram573_leftRows.map Grid.ofRows
theorem box27686_31_gram573_left_eq : splitChild? row27686Orientation.signs box27686_31_gram573_run0 0 0 1 10 (97653386698533) false = box27686_31_gram573_left := by decide +kernel

def box27686_31_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram573_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram573_right : Option (Grid 12) := box27686_31_gram573_rightRows.map Grid.ofRows
theorem box27686_31_gram573_right_eq : splitChild? row27686Orientation.signs box27686_31_gram573_run0 0 0 1 10 (97653386698533) true = box27686_31_gram573_right := by decide +kernel

def box27686_31_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram573_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371))).map Grid.toRows)
def box27686_31_gram585_run0 : Option (Grid 12) := box27686_31_gram585_run0Rows.map Grid.ofRows
theorem box27686_31_gram585_run0_eq : (box27686_31_gram573_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371)) = box27686_31_gram585_run0 := by decide +kernel

theorem box27686_31_gram585_run : box27686_31_gram573_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371) = box27686_31_gram585_run0 :=
  box27686_31_gram585_run0_eq

def box27686_31_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram585_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram585_left : Option (Grid 12) := box27686_31_gram585_leftRows.map Grid.ofRows
theorem box27686_31_gram585_left_eq : splitChild? row27686Orientation.signs box27686_31_gram585_run0 0 0 3 7 (10520234941155) false = box27686_31_gram585_left := by decide +kernel

def box27686_31_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram585_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram585_right : Option (Grid 12) := box27686_31_gram585_rightRows.map Grid.ofRows
theorem box27686_31_gram585_right_eq : splitChild? row27686Orientation.signs box27686_31_gram585_run0 0 0 3 7 (10520234941155) true = box27686_31_gram585_right := by decide +kernel

def box27686_31_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram572_right.bind (run row27686Orientation.signs 7 0x21732130321087a32173a3712130))).map Grid.toRows)
def box27686_31_gram608_run0 : Option (Grid 12) := box27686_31_gram608_run0Rows.map Grid.ofRows
theorem box27686_31_gram608_run0_eq : (box27686_31_gram572_right.bind (run row27686Orientation.signs 7 0x21732130321087a32173a3712130)) = box27686_31_gram608_run0 := by decide +kernel

theorem box27686_31_gram608_run : box27686_31_gram572_right.bind (run row27686Orientation.signs 7 0x21732130321087a32173a3712130) = box27686_31_gram608_run0 :=
  box27686_31_gram608_run0_eq

def box27686_31_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram608_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram608_left : Option (Grid 12) := box27686_31_gram608_leftRows.map Grid.ofRows
theorem box27686_31_gram608_left_eq : splitChild? row27686Orientation.signs box27686_31_gram608_run0 0 0 1 10 (97653386698533) false = box27686_31_gram608_left := by decide +kernel

def box27686_31_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram608_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram608_right : Option (Grid 12) := box27686_31_gram608_rightRows.map Grid.ofRows
theorem box27686_31_gram608_right_eq : splitChild? row27686Orientation.signs box27686_31_gram608_run0 0 0 1 10 (97653386698533) true = box27686_31_gram608_right := by decide +kernel

theorem box27686_31_gram633_run : box27686_31_gram289_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram289_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram289_right

def box27686_31_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram289_right 0 0 3 7 (-24628933772071) false).map Grid.toRows)
def box27686_31_gram633_left : Option (Grid 12) := box27686_31_gram633_leftRows.map Grid.ofRows
theorem box27686_31_gram633_left_eq : splitChild? row27686Orientation.signs box27686_31_gram289_right 0 0 3 7 (-24628933772071) false = box27686_31_gram633_left := by decide +kernel

def box27686_31_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram289_right 0 0 3 7 (-24628933772071) true).map Grid.toRows)
def box27686_31_gram633_right : Option (Grid 12) := box27686_31_gram633_rightRows.map Grid.ofRows
theorem box27686_31_gram633_right_eq : splitChild? row27686Orientation.signs box27686_31_gram289_right 0 0 3 7 (-24628933772071) true = box27686_31_gram633_right := by decide +kernel

def box27686_31_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram633_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_31_gram634_run0 : Option (Grid 12) := box27686_31_gram634_run0Rows.map Grid.ofRows
theorem box27686_31_gram634_run0_eq : (box27686_31_gram633_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_31_gram634_run0 := by decide +kernel

theorem box27686_31_gram634_run : box27686_31_gram633_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_31_gram634_run0 :=
  box27686_31_gram634_run0_eq

def box27686_31_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram634_run0 0 0 1 10 (158921593553352) false).map Grid.toRows)
def box27686_31_gram634_left : Option (Grid 12) := box27686_31_gram634_leftRows.map Grid.ofRows
theorem box27686_31_gram634_left_eq : splitChild? row27686Orientation.signs box27686_31_gram634_run0 0 0 1 10 (158921593553352) false = box27686_31_gram634_left := by decide +kernel

def box27686_31_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram634_run0 0 0 1 10 (158921593553352) true).map Grid.toRows)
def box27686_31_gram634_right : Option (Grid 12) := box27686_31_gram634_rightRows.map Grid.ofRows
theorem box27686_31_gram634_right_eq : splitChild? row27686Orientation.signs box27686_31_gram634_run0 0 0 1 10 (158921593553352) true = box27686_31_gram634_right := by decide +kernel

def box27686_31_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram634_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_31_gram635_run0 : Option (Grid 12) := box27686_31_gram635_run0Rows.map Grid.ofRows
theorem box27686_31_gram635_run0_eq : (box27686_31_gram634_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_31_gram635_run0 := by decide +kernel

theorem box27686_31_gram635_run : box27686_31_gram634_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_31_gram635_run0 :=
  box27686_31_gram635_run0_eq

def box27686_31_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram635_run0 0 0 1 7 (-84421490061709) false).map Grid.toRows)
def box27686_31_gram635_left : Option (Grid 12) := box27686_31_gram635_leftRows.map Grid.ofRows
theorem box27686_31_gram635_left_eq : splitChild? row27686Orientation.signs box27686_31_gram635_run0 0 0 1 7 (-84421490061709) false = box27686_31_gram635_left := by decide +kernel

def box27686_31_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram635_run0 0 0 1 7 (-84421490061709) true).map Grid.toRows)
def box27686_31_gram635_right : Option (Grid 12) := box27686_31_gram635_rightRows.map Grid.ofRows
theorem box27686_31_gram635_right_eq : splitChild? row27686Orientation.signs box27686_31_gram635_run0 0 0 1 7 (-84421490061709) true = box27686_31_gram635_right := by decide +kernel

def box27686_31_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram635_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471))).map Grid.toRows)
def box27686_31_gram636_run0 : Option (Grid 12) := box27686_31_gram636_run0Rows.map Grid.ofRows
theorem box27686_31_gram636_run0_eq : (box27686_31_gram635_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471)) = box27686_31_gram636_run0 := by decide +kernel

theorem box27686_31_gram636_run : box27686_31_gram635_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471) = box27686_31_gram636_run0 :=
  box27686_31_gram636_run0_eq

def box27686_31_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram636_run0 0 0 1 10 (139492037221033) false).map Grid.toRows)
def box27686_31_gram636_left : Option (Grid 12) := box27686_31_gram636_leftRows.map Grid.ofRows
theorem box27686_31_gram636_left_eq : splitChild? row27686Orientation.signs box27686_31_gram636_run0 0 0 1 10 (139492037221033) false = box27686_31_gram636_left := by decide +kernel

def box27686_31_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram636_run0 0 0 1 10 (139492037221033) true).map Grid.toRows)
def box27686_31_gram636_right : Option (Grid 12) := box27686_31_gram636_rightRows.map Grid.ofRows
theorem box27686_31_gram636_right_eq : splitChild? row27686Orientation.signs box27686_31_gram636_run0 0 0 1 10 (139492037221033) true = box27686_31_gram636_right := by decide +kernel

theorem box27686_31_gram637_run : box27686_31_gram636_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram636_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram636_left

def box27686_31_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram636_left 0 0 1 7 (-102241985475212) false).map Grid.toRows)
def box27686_31_gram637_left : Option (Grid 12) := box27686_31_gram637_leftRows.map Grid.ofRows
theorem box27686_31_gram637_left_eq : splitChild? row27686Orientation.signs box27686_31_gram636_left 0 0 1 7 (-102241985475212) false = box27686_31_gram637_left := by decide +kernel

def box27686_31_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram636_left 0 0 1 7 (-102241985475212) true).map Grid.toRows)
def box27686_31_gram637_right : Option (Grid 12) := box27686_31_gram637_rightRows.map Grid.ofRows
theorem box27686_31_gram637_right_eq : splitChild? row27686Orientation.signs box27686_31_gram636_left 0 0 1 7 (-102241985475212) true = box27686_31_gram637_right := by decide +kernel

theorem box27686_31_gram713_run : box27686_31_gram633_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram633_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram633_right

def box27686_31_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram633_right 0 0 1 7 (-75244292508353) false).map Grid.toRows)
def box27686_31_gram713_left : Option (Grid 12) := box27686_31_gram713_leftRows.map Grid.ofRows
theorem box27686_31_gram713_left_eq : splitChild? row27686Orientation.signs box27686_31_gram633_right 0 0 1 7 (-75244292508353) false = box27686_31_gram713_left := by decide +kernel

def box27686_31_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram633_right 0 0 1 7 (-75244292508353) true).map Grid.toRows)
def box27686_31_gram713_right : Option (Grid 12) := box27686_31_gram713_rightRows.map Grid.ofRows
theorem box27686_31_gram713_right_eq : splitChild? row27686Orientation.signs box27686_31_gram633_right 0 0 1 7 (-75244292508353) true = box27686_31_gram713_right := by decide +kernel

theorem box27686_31_gram714_run : box27686_31_gram713_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram713_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram713_left

def box27686_31_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram713_left 0 0 1 10 (162870352725844) false).map Grid.toRows)
def box27686_31_gram714_left : Option (Grid 12) := box27686_31_gram714_leftRows.map Grid.ofRows
theorem box27686_31_gram714_left_eq : splitChild? row27686Orientation.signs box27686_31_gram713_left 0 0 1 10 (162870352725844) false = box27686_31_gram714_left := by decide +kernel

def box27686_31_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram713_left 0 0 1 10 (162870352725844) true).map Grid.toRows)
def box27686_31_gram714_right : Option (Grid 12) := box27686_31_gram714_rightRows.map Grid.ofRows
theorem box27686_31_gram714_right_eq : splitChild? row27686Orientation.signs box27686_31_gram713_left 0 0 1 10 (162870352725844) true = box27686_31_gram714_right := by decide +kernel

def box27686_31_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram714_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_31_gram715_run0 : Option (Grid 12) := box27686_31_gram715_run0Rows.map Grid.ofRows
theorem box27686_31_gram715_run0_eq : (box27686_31_gram714_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram715_run0 := by decide +kernel

theorem box27686_31_gram715_run : box27686_31_gram714_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram715_run0 :=
  box27686_31_gram715_run0_eq

def box27686_31_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram715_run0 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram715_left : Option (Grid 12) := box27686_31_gram715_leftRows.map Grid.ofRows
theorem box27686_31_gram715_left_eq : splitChild? row27686Orientation.signs box27686_31_gram715_run0 0 0 3 7 (-1196154629920) false = box27686_31_gram715_left := by decide +kernel

def box27686_31_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram715_run0 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram715_right : Option (Grid 12) := box27686_31_gram715_rightRows.map Grid.ofRows
theorem box27686_31_gram715_right_eq : splitChild? row27686Orientation.signs box27686_31_gram715_run0 0 0 3 7 (-1196154629920) true = box27686_31_gram715_right := by decide +kernel

def box27686_31_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram715_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_31_gram716_run0 : Option (Grid 12) := box27686_31_gram716_run0Rows.map Grid.ofRows
theorem box27686_31_gram716_run0_eq : (box27686_31_gram715_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_31_gram716_run0 := by decide +kernel

theorem box27686_31_gram716_run : box27686_31_gram715_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_31_gram716_run0 :=
  box27686_31_gram716_run0_eq

def box27686_31_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram716_run0 0 0 1 7 (-97653386698534) false).map Grid.toRows)
def box27686_31_gram716_left : Option (Grid 12) := box27686_31_gram716_leftRows.map Grid.ofRows
theorem box27686_31_gram716_left_eq : splitChild? row27686Orientation.signs box27686_31_gram716_run0 0 0 1 7 (-97653386698534) false = box27686_31_gram716_left := by decide +kernel

def box27686_31_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram716_run0 0 0 1 7 (-97653386698534) true).map Grid.toRows)
def box27686_31_gram716_right : Option (Grid 12) := box27686_31_gram716_rightRows.map Grid.ofRows
theorem box27686_31_gram716_right_eq : splitChild? row27686Orientation.signs box27686_31_gram716_run0 0 0 1 7 (-97653386698534) true = box27686_31_gram716_right := by decide +kernel

def box27686_31_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram716_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471))).map Grid.toRows)
def box27686_31_gram717_run0 : Option (Grid 12) := box27686_31_gram717_run0Rows.map Grid.ofRows
theorem box27686_31_gram717_run0_eq : (box27686_31_gram716_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471)) = box27686_31_gram717_run0 := by decide +kernel

theorem box27686_31_gram717_run : box27686_31_gram716_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471) = box27686_31_gram717_run0 :=
  box27686_31_gram717_run0_eq

def box27686_31_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram717_run0 0 0 1 10 (141466416807279) false).map Grid.toRows)
def box27686_31_gram717_left : Option (Grid 12) := box27686_31_gram717_leftRows.map Grid.ofRows
theorem box27686_31_gram717_left_eq : splitChild? row27686Orientation.signs box27686_31_gram717_run0 0 0 1 10 (141466416807279) false = box27686_31_gram717_left := by decide +kernel

def box27686_31_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram717_run0 0 0 1 10 (141466416807279) true).map Grid.toRows)
def box27686_31_gram717_right : Option (Grid 12) := box27686_31_gram717_rightRows.map Grid.ofRows
theorem box27686_31_gram717_right_eq : splitChild? row27686Orientation.signs box27686_31_gram717_run0 0 0 1 10 (141466416807279) true = box27686_31_gram717_right := by decide +kernel

theorem box27686_31_gram718_run : box27686_31_gram717_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram717_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram717_left

def box27686_31_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram717_left 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram718_left : Option (Grid 12) := box27686_31_gram718_leftRows.map Grid.ofRows
theorem box27686_31_gram718_left_eq : splitChild? row27686Orientation.signs box27686_31_gram717_left 0 0 3 7 (-12912544200996) false = box27686_31_gram718_left := by decide +kernel

def box27686_31_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram717_left 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram718_right : Option (Grid 12) := box27686_31_gram718_rightRows.map Grid.ofRows
theorem box27686_31_gram718_right_eq : splitChild? row27686Orientation.signs box27686_31_gram717_left 0 0 3 7 (-12912544200996) true = box27686_31_gram718_right := by decide +kernel

def box27686_31_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram717_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_31_gram765_run0 : Option (Grid 12) := box27686_31_gram765_run0Rows.map Grid.ofRows
theorem box27686_31_gram765_run0_eq : (box27686_31_gram717_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_31_gram765_run0 := by decide +kernel

theorem box27686_31_gram765_run : box27686_31_gram717_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_31_gram765_run0 :=
  box27686_31_gram765_run0_eq

def box27686_31_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram765_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram765_left : Option (Grid 12) := box27686_31_gram765_leftRows.map Grid.ofRows
theorem box27686_31_gram765_left_eq : splitChild? row27686Orientation.signs box27686_31_gram765_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram765_left := by decide +kernel

def box27686_31_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram765_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram765_right : Option (Grid 12) := box27686_31_gram765_rightRows.map Grid.ofRows
theorem box27686_31_gram765_right_eq : splitChild? row27686Orientation.signs box27686_31_gram765_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram765_right := by decide +kernel

theorem box27686_31_gram783_run : box27686_31_gram765_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram765_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram765_right

def box27686_31_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram765_right 0 0 1 7 (-108857933793625) false).map Grid.toRows)
def box27686_31_gram783_left : Option (Grid 12) := box27686_31_gram783_leftRows.map Grid.ofRows
theorem box27686_31_gram783_left_eq : splitChild? row27686Orientation.signs box27686_31_gram765_right 0 0 1 7 (-108857933793625) false = box27686_31_gram783_left := by decide +kernel

def box27686_31_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram765_right 0 0 1 7 (-108857933793625) true).map Grid.toRows)
def box27686_31_gram783_right : Option (Grid 12) := box27686_31_gram783_rightRows.map Grid.ofRows
theorem box27686_31_gram783_right_eq : splitChild? row27686Orientation.signs box27686_31_gram765_right 0 0 1 7 (-108857933793625) true = box27686_31_gram783_right := by decide +kernel

def box27686_31_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram716_right.bind (run row27686Orientation.signs 7 0x9541a93192303270437575a15471))).map Grid.toRows)
def box27686_31_gram806_run0 : Option (Grid 12) := box27686_31_gram806_run0Rows.map Grid.ofRows
theorem box27686_31_gram806_run0_eq : (box27686_31_gram716_right.bind (run row27686Orientation.signs 7 0x9541a93192303270437575a15471)) = box27686_31_gram806_run0 := by decide +kernel

theorem box27686_31_gram806_run : box27686_31_gram716_right.bind (run row27686Orientation.signs 7 0x9541a93192303270437575a15471) = box27686_31_gram806_run0 :=
  box27686_31_gram806_run0_eq

def box27686_31_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram806_run0 0 0 1 10 (141466416807279) false).map Grid.toRows)
def box27686_31_gram806_left : Option (Grid 12) := box27686_31_gram806_leftRows.map Grid.ofRows
theorem box27686_31_gram806_left_eq : splitChild? row27686Orientation.signs box27686_31_gram806_run0 0 0 1 10 (141466416807279) false = box27686_31_gram806_left := by decide +kernel

def box27686_31_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram806_run0 0 0 1 10 (141466416807279) true).map Grid.toRows)
def box27686_31_gram806_right : Option (Grid 12) := box27686_31_gram806_rightRows.map Grid.ofRows
theorem box27686_31_gram806_right_eq : splitChild? row27686Orientation.signs box27686_31_gram806_run0 0 0 1 10 (141466416807279) true = box27686_31_gram806_right := by decide +kernel

theorem box27686_31_gram807_run : box27686_31_gram806_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram806_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram806_left

def box27686_31_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram806_left 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram807_left : Option (Grid 12) := box27686_31_gram807_leftRows.map Grid.ofRows
theorem box27686_31_gram807_left_eq : splitChild? row27686Orientation.signs box27686_31_gram806_left 0 0 3 7 (-12912544200996) false = box27686_31_gram807_left := by decide +kernel

def box27686_31_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram806_left 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram807_right : Option (Grid 12) := box27686_31_gram807_rightRows.map Grid.ofRows
theorem box27686_31_gram807_right_eq : splitChild? row27686Orientation.signs box27686_31_gram806_left 0 0 3 7 (-12912544200996) true = box27686_31_gram807_right := by decide +kernel

def box27686_31_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram807_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_31_gram808_run0 : Option (Grid 12) := box27686_31_gram808_run0Rows.map Grid.ofRows
theorem box27686_31_gram808_run0_eq : (box27686_31_gram807_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_31_gram808_run0 := by decide +kernel

theorem box27686_31_gram808_run : box27686_31_gram807_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_31_gram808_run0 :=
  box27686_31_gram808_run0_eq

def box27686_31_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram808_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
def box27686_31_gram808_left : Option (Grid 12) := box27686_31_gram808_leftRows.map Grid.ofRows
theorem box27686_31_gram808_left_eq : splitChild? row27686Orientation.signs box27686_31_gram808_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram808_left := by decide +kernel

def box27686_31_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram808_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
def box27686_31_gram808_right : Option (Grid 12) := box27686_31_gram808_rightRows.map Grid.ofRows
theorem box27686_31_gram808_right_eq : splitChild? row27686Orientation.signs box27686_31_gram808_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram808_right := by decide +kernel

theorem box27686_31_gram839_run : box27686_31_gram807_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram807_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram807_right

def box27686_31_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram807_right 0 0 1 7 (-86448839603444) false).map Grid.toRows)
def box27686_31_gram839_left : Option (Grid 12) := box27686_31_gram839_leftRows.map Grid.ofRows
theorem box27686_31_gram839_left_eq : splitChild? row27686Orientation.signs box27686_31_gram807_right 0 0 1 7 (-86448839603444) false = box27686_31_gram839_left := by decide +kernel

def box27686_31_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram807_right 0 0 1 7 (-86448839603444) true).map Grid.toRows)
def box27686_31_gram839_right : Option (Grid 12) := box27686_31_gram839_rightRows.map Grid.ofRows
theorem box27686_31_gram839_right_eq : splitChild? row27686Orientation.signs box27686_31_gram807_right 0 0 1 7 (-86448839603444) true = box27686_31_gram839_right := by decide +kernel

def box27686_31_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram806_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
def box27686_31_gram870_run0 : Option (Grid 12) := box27686_31_gram870_run0Rows.map Grid.ofRows
theorem box27686_31_gram870_run0_eq : (box27686_31_gram806_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_31_gram870_run0 := by decide +kernel

theorem box27686_31_gram870_run : box27686_31_gram806_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_31_gram870_run0 :=
  box27686_31_gram870_run0_eq

def box27686_31_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram870_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram870_left : Option (Grid 12) := box27686_31_gram870_leftRows.map Grid.ofRows
theorem box27686_31_gram870_left_eq : splitChild? row27686Orientation.signs box27686_31_gram870_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram870_left := by decide +kernel

def box27686_31_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram870_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram870_right : Option (Grid 12) := box27686_31_gram870_rightRows.map Grid.ofRows
theorem box27686_31_gram870_right_eq : splitChild? row27686Orientation.signs box27686_31_gram870_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram870_right := by decide +kernel

theorem box27686_31_gram893_run : box27686_31_gram715_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram715_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram715_right

def box27686_31_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram715_right 0 0 1 7 (-97653386698534) false).map Grid.toRows)
def box27686_31_gram893_left : Option (Grid 12) := box27686_31_gram893_leftRows.map Grid.ofRows
theorem box27686_31_gram893_left_eq : splitChild? row27686Orientation.signs box27686_31_gram715_right 0 0 1 7 (-97653386698534) false = box27686_31_gram893_left := by decide +kernel

def box27686_31_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram715_right 0 0 1 7 (-97653386698534) true).map Grid.toRows)
def box27686_31_gram893_right : Option (Grid 12) := box27686_31_gram893_rightRows.map Grid.ofRows
theorem box27686_31_gram893_right_eq : splitChild? row27686Orientation.signs box27686_31_gram715_right 0 0 1 7 (-97653386698534) true = box27686_31_gram893_right := by decide +kernel

def box27686_31_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram893_left.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27686_31_gram894_run0 : Option (Grid 12) := box27686_31_gram894_run0Rows.map Grid.ofRows
theorem box27686_31_gram894_run0_eq : (box27686_31_gram893_left.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_31_gram894_run0 := by decide +kernel

theorem box27686_31_gram894_run : box27686_31_gram893_left.bind (run row27686Orientation.signs 2 0x43755471) = box27686_31_gram894_run0 :=
  box27686_31_gram894_run0_eq

def box27686_31_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_run0 0 0 1 10 (141466416807279) false).map Grid.toRows)
def box27686_31_gram894_left : Option (Grid 12) := box27686_31_gram894_leftRows.map Grid.ofRows
theorem box27686_31_gram894_left_eq : splitChild? row27686Orientation.signs box27686_31_gram894_run0 0 0 1 10 (141466416807279) false = box27686_31_gram894_left := by decide +kernel

def box27686_31_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_run0 0 0 1 10 (141466416807279) true).map Grid.toRows)
def box27686_31_gram894_right : Option (Grid 12) := box27686_31_gram894_rightRows.map Grid.ofRows
theorem box27686_31_gram894_right_eq : splitChild? row27686Orientation.signs box27686_31_gram894_run0 0 0 1 10 (141466416807279) true = box27686_31_gram894_right := by decide +kernel

theorem box27686_31_gram922_run : box27686_31_gram894_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram894_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram894_right

def box27686_31_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_right 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram922_left : Option (Grid 12) := box27686_31_gram922_leftRows.map Grid.ofRows
theorem box27686_31_gram922_left_eq : splitChild? row27686Orientation.signs box27686_31_gram894_right 0 0 3 7 (10520234941155) false = box27686_31_gram922_left := by decide +kernel

def box27686_31_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_right 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram922_right : Option (Grid 12) := box27686_31_gram922_rightRows.map Grid.ofRows
theorem box27686_31_gram922_right_eq : splitChild? row27686Orientation.signs box27686_31_gram894_right 0 0 3 7 (10520234941155) true = box27686_31_gram922_right := by decide +kernel

def box27686_31_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram922_left.bind (run row27686Orientation.signs 5 0x95419230914343713270))).map Grid.toRows)
def box27686_31_gram923_run0 : Option (Grid 12) := box27686_31_gram923_run0Rows.map Grid.ofRows
theorem box27686_31_gram923_run0_eq : (box27686_31_gram922_left.bind (run row27686Orientation.signs 5 0x95419230914343713270)) = box27686_31_gram923_run0 := by decide +kernel

theorem box27686_31_gram923_run : box27686_31_gram922_left.bind (run row27686Orientation.signs 5 0x95419230914343713270) = box27686_31_gram923_run0 :=
  box27686_31_gram923_run0_eq

def box27686_31_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram923_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
def box27686_31_gram923_left : Option (Grid 12) := box27686_31_gram923_leftRows.map Grid.ofRows
theorem box27686_31_gram923_left_eq : splitChild? row27686Orientation.signs box27686_31_gram923_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram923_left := by decide +kernel

def box27686_31_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram923_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
def box27686_31_gram923_right : Option (Grid 12) := box27686_31_gram923_rightRows.map Grid.ofRows
theorem box27686_31_gram923_right_eq : splitChild? row27686Orientation.signs box27686_31_gram923_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram923_right := by decide +kernel

def box27686_31_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram893_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371))).map Grid.toRows)
def box27686_31_gram963_run0 : Option (Grid 12) := box27686_31_gram963_run0Rows.map Grid.ofRows
theorem box27686_31_gram963_run0_eq : (box27686_31_gram893_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371)) = box27686_31_gram963_run0 := by decide +kernel

theorem box27686_31_gram963_run : box27686_31_gram893_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371) = box27686_31_gram963_run0 :=
  box27686_31_gram963_run0_eq

def box27686_31_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram963_run0 0 0 1 10 (141466416807279) false).map Grid.toRows)
def box27686_31_gram963_left : Option (Grid 12) := box27686_31_gram963_leftRows.map Grid.ofRows
theorem box27686_31_gram963_left_eq : splitChild? row27686Orientation.signs box27686_31_gram963_run0 0 0 1 10 (141466416807279) false = box27686_31_gram963_left := by decide +kernel

def box27686_31_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram963_run0 0 0 1 10 (141466416807279) true).map Grid.toRows)
def box27686_31_gram963_right : Option (Grid 12) := box27686_31_gram963_rightRows.map Grid.ofRows
theorem box27686_31_gram963_right_eq : splitChild? row27686Orientation.signs box27686_31_gram963_run0 0 0 1 10 (141466416807279) true = box27686_31_gram963_right := by decide +kernel

def box27686_31_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram963_left.bind (run row27686Orientation.signs 3 0x95415471a941))).map Grid.toRows)
def box27686_31_gram964_run0 : Option (Grid 12) := box27686_31_gram964_run0Rows.map Grid.ofRows
theorem box27686_31_gram964_run0_eq : (box27686_31_gram963_left.bind (run row27686Orientation.signs 3 0x95415471a941)) = box27686_31_gram964_run0 := by decide +kernel

theorem box27686_31_gram964_run : box27686_31_gram963_left.bind (run row27686Orientation.signs 3 0x95415471a941) = box27686_31_gram964_run0 :=
  box27686_31_gram964_run0_eq

def box27686_31_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram964_left : Option (Grid 12) := box27686_31_gram964_leftRows.map Grid.ofRows
theorem box27686_31_gram964_left_eq : splitChild? row27686Orientation.signs box27686_31_gram964_run0 0 0 3 7 (10520234941155) false = box27686_31_gram964_left := by decide +kernel

def box27686_31_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram964_right : Option (Grid 12) := box27686_31_gram964_rightRows.map Grid.ofRows
theorem box27686_31_gram964_right_eq : splitChild? row27686Orientation.signs box27686_31_gram964_run0 0 0 3 7 (10520234941155) true = box27686_31_gram964_right := by decide +kernel

theorem box27686_31_gram965_run : box27686_31_gram964_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram964_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram964_left

def box27686_31_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_left 0 0 1 7 (-86448839603444) false).map Grid.toRows)
def box27686_31_gram965_left : Option (Grid 12) := box27686_31_gram965_leftRows.map Grid.ofRows
theorem box27686_31_gram965_left_eq : splitChild? row27686Orientation.signs box27686_31_gram964_left 0 0 1 7 (-86448839603444) false = box27686_31_gram965_left := by decide +kernel

def box27686_31_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_left 0 0 1 7 (-86448839603444) true).map Grid.toRows)
def box27686_31_gram965_right : Option (Grid 12) := box27686_31_gram965_rightRows.map Grid.ofRows
theorem box27686_31_gram965_right_eq : splitChild? row27686Orientation.signs box27686_31_gram964_left 0 0 1 7 (-86448839603444) true = box27686_31_gram965_right := by decide +kernel

theorem box27686_31_gram992_run : box27686_31_gram964_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram964_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram964_right

def box27686_31_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_right 0 0 1 7 (-86448839603444) false).map Grid.toRows)
def box27686_31_gram992_left : Option (Grid 12) := box27686_31_gram992_leftRows.map Grid.ofRows
theorem box27686_31_gram992_left_eq : splitChild? row27686Orientation.signs box27686_31_gram964_right 0 0 1 7 (-86448839603444) false = box27686_31_gram992_left := by decide +kernel

def box27686_31_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram964_right 0 0 1 7 (-86448839603444) true).map Grid.toRows)
def box27686_31_gram992_right : Option (Grid 12) := box27686_31_gram992_rightRows.map Grid.ofRows
theorem box27686_31_gram992_right_eq : splitChild? row27686Orientation.signs box27686_31_gram964_right 0 0 1 7 (-86448839603444) true = box27686_31_gram992_right := by decide +kernel

def box27686_31_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram963_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931))).map Grid.toRows)
def box27686_31_gram1015_run0 : Option (Grid 12) := box27686_31_gram1015_run0Rows.map Grid.ofRows
theorem box27686_31_gram1015_run0_eq : (box27686_31_gram963_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931)) = box27686_31_gram1015_run0 := by decide +kernel

theorem box27686_31_gram1015_run : box27686_31_gram963_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931) = box27686_31_gram1015_run0 :=
  box27686_31_gram1015_run0_eq

def box27686_31_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1015_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram1015_left : Option (Grid 12) := box27686_31_gram1015_leftRows.map Grid.ofRows
theorem box27686_31_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1015_run0 0 0 3 7 (10520234941155) false = box27686_31_gram1015_left := by decide +kernel

def box27686_31_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1015_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram1015_right : Option (Grid 12) := box27686_31_gram1015_rightRows.map Grid.ofRows
theorem box27686_31_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1015_run0 0 0 3 7 (10520234941155) true = box27686_31_gram1015_right := by decide +kernel

def box27686_31_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1015_right.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
def box27686_31_gram1035_run0 : Option (Grid 12) := box27686_31_gram1035_run0Rows.map Grid.ofRows
theorem box27686_31_gram1035_run0_eq : (box27686_31_gram1015_right.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_31_gram1035_run0 := by decide +kernel

theorem box27686_31_gram1035_run : box27686_31_gram1015_right.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_31_gram1035_run0 :=
  box27686_31_gram1035_run0_eq

def box27686_31_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1035_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
def box27686_31_gram1035_left : Option (Grid 12) := box27686_31_gram1035_leftRows.map Grid.ofRows
theorem box27686_31_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1035_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram1035_left := by decide +kernel

def box27686_31_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1035_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
def box27686_31_gram1035_right : Option (Grid 12) := box27686_31_gram1035_rightRows.map Grid.ofRows
theorem box27686_31_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1035_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram1035_right := by decide +kernel

theorem box27686_31_gram1059_run : box27686_31_gram713_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram713_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram713_right

def box27686_31_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram713_right 0 0 1 10 (147482099402508) false).map Grid.toRows)
def box27686_31_gram1059_left : Option (Grid 12) := box27686_31_gram1059_leftRows.map Grid.ofRows
theorem box27686_31_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_31_gram713_right 0 0 1 10 (147482099402508) false = box27686_31_gram1059_left := by decide +kernel

def box27686_31_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram713_right 0 0 1 10 (147482099402508) true).map Grid.toRows)
def box27686_31_gram1059_right : Option (Grid 12) := box27686_31_gram1059_rightRows.map Grid.ofRows
theorem box27686_31_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_31_gram713_right 0 0 1 10 (147482099402508) true = box27686_31_gram1059_right := by decide +kernel

theorem box27686_31_gram1060_run : box27686_31_gram1059_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1059_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1059_left

def box27686_31_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1059_left 0 0 3 7 (-1196154629920) false).map Grid.toRows)
def box27686_31_gram1060_left : Option (Grid 12) := box27686_31_gram1060_leftRows.map Grid.ofRows
theorem box27686_31_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1059_left 0 0 3 7 (-1196154629920) false = box27686_31_gram1060_left := by decide +kernel

def box27686_31_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1059_left 0 0 3 7 (-1196154629920) true).map Grid.toRows)
def box27686_31_gram1060_right : Option (Grid 12) := box27686_31_gram1060_rightRows.map Grid.ofRows
theorem box27686_31_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1059_left 0 0 3 7 (-1196154629920) true = box27686_31_gram1060_right := by decide +kernel

def box27686_31_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1060_left.bind (run row27686Orientation.signs 15 0x213032102173321021732130321021733270213075a37032a37170313270))).map Grid.toRows)
def box27686_31_gram1061_run0 : Option (Grid 12) := box27686_31_gram1061_run0Rows.map Grid.ofRows
theorem box27686_31_gram1061_run0_eq : (box27686_31_gram1060_left.bind (run row27686Orientation.signs 15 0x213032102173321021732130321021733270213075a37032a37170313270)) = box27686_31_gram1061_run0 := by decide +kernel

theorem box27686_31_gram1061_run : box27686_31_gram1060_left.bind (run row27686Orientation.signs 15 0x213032102173321021732130321021733270213075a37032a37170313270) = box27686_31_gram1061_run0 :=
  box27686_31_gram1061_run0_eq

def box27686_31_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1061_run0 0 0 1 7 (-52835198318172) false).map Grid.toRows)
def box27686_31_gram1061_left : Option (Grid 12) := box27686_31_gram1061_leftRows.map Grid.ofRows
theorem box27686_31_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1061_run0 0 0 1 7 (-52835198318172) false = box27686_31_gram1061_left := by decide +kernel

def box27686_31_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1061_run0 0 0 1 7 (-52835198318172) true).map Grid.toRows)
def box27686_31_gram1061_right : Option (Grid 12) := box27686_31_gram1061_rightRows.map Grid.ofRows
theorem box27686_31_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1061_run0 0 0 1 7 (-52835198318172) true = box27686_31_gram1061_right := by decide +kernel

def box27686_31_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1061_left.bind (run row27686Orientation.signs 17 0x6320213032102173605250313210527321735371437143a775a1a471923021303210))).map Grid.toRows)
def box27686_31_gram1062_run0 : Option (Grid 12) := box27686_31_gram1062_run0Rows.map Grid.ofRows
theorem box27686_31_gram1062_run0_eq : (box27686_31_gram1061_left.bind (run row27686Orientation.signs 17 0x6320213032102173605250313210527321735371437143a775a1a471923021303210)) = box27686_31_gram1062_run0 := by decide +kernel

theorem box27686_31_gram1062_run : box27686_31_gram1061_left.bind (run row27686Orientation.signs 17 0x6320213032102173605250313210527321735371437143a775a1a471923021303210) = box27686_31_gram1062_run0 :=
  box27686_31_gram1062_run0_eq

def box27686_31_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1062_run0 0 0 1 10 (133772290145611) false).map Grid.toRows)
def box27686_31_gram1062_left : Option (Grid 12) := box27686_31_gram1062_leftRows.map Grid.ofRows
theorem box27686_31_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1062_run0 0 0 1 10 (133772290145611) false = box27686_31_gram1062_left := by decide +kernel

def box27686_31_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1062_run0 0 0 1 10 (133772290145611) true).map Grid.toRows)
def box27686_31_gram1062_right : Option (Grid 12) := box27686_31_gram1062_rightRows.map Grid.ofRows
theorem box27686_31_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1062_run0 0 0 1 10 (133772290145611) true = box27686_31_gram1062_right := by decide +kernel

def box27686_31_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1062_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
def box27686_31_gram1063_run0 : Option (Grid 12) := box27686_31_gram1063_run0Rows.map Grid.ofRows
theorem box27686_31_gram1063_run0_eq : (box27686_31_gram1062_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_31_gram1063_run0 := by decide +kernel

theorem box27686_31_gram1063_run : box27686_31_gram1062_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_31_gram1063_run0 :=
  box27686_31_gram1063_run0_eq

def box27686_31_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1063_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
def box27686_31_gram1063_left : Option (Grid 12) := box27686_31_gram1063_leftRows.map Grid.ofRows
theorem box27686_31_gram1063_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1063_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram1063_left := by decide +kernel

def box27686_31_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1063_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
def box27686_31_gram1063_right : Option (Grid 12) := box27686_31_gram1063_rightRows.map Grid.ofRows
theorem box27686_31_gram1063_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1063_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram1063_right := by decide +kernel

def box27686_31_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1063_right.bind (run row27686Orientation.signs 6 0x217321303210957421739731))).map Grid.toRows)
def box27686_31_gram1077_run0 : Option (Grid 12) := box27686_31_gram1077_run0Rows.map Grid.ofRows
theorem box27686_31_gram1077_run0_eq : (box27686_31_gram1063_right.bind (run row27686Orientation.signs 6 0x217321303210957421739731)) = box27686_31_gram1077_run0 := by decide +kernel

theorem box27686_31_gram1077_run : box27686_31_gram1063_right.bind (run row27686Orientation.signs 6 0x217321303210957421739731) = box27686_31_gram1077_run0 :=
  box27686_31_gram1077_run0_eq

def box27686_31_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1077_run0 0 0 1 7 (-64039745413263) false).map Grid.toRows)
def box27686_31_gram1077_left : Option (Grid 12) := box27686_31_gram1077_leftRows.map Grid.ofRows
theorem box27686_31_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1077_run0 0 0 1 7 (-64039745413263) false = box27686_31_gram1077_left := by decide +kernel

def box27686_31_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1077_run0 0 0 1 7 (-64039745413263) true).map Grid.toRows)
def box27686_31_gram1077_right : Option (Grid 12) := box27686_31_gram1077_rightRows.map Grid.ofRows
theorem box27686_31_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1077_run0 0 0 1 7 (-64039745413263) true = box27686_31_gram1077_right := by decide +kernel

def box27686_31_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1060_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_31_gram1104_run0 : Option (Grid 12) := box27686_31_gram1104_run0Rows.map Grid.ofRows
theorem box27686_31_gram1104_run0_eq : (box27686_31_gram1060_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_31_gram1104_run0 := by decide +kernel

theorem box27686_31_gram1104_run : box27686_31_gram1060_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_31_gram1104_run0 :=
  box27686_31_gram1104_run0_eq

def box27686_31_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1104_run0 0 0 1 7 (-52835198318172) false).map Grid.toRows)
def box27686_31_gram1104_left : Option (Grid 12) := box27686_31_gram1104_leftRows.map Grid.ofRows
theorem box27686_31_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1104_run0 0 0 1 7 (-52835198318172) false = box27686_31_gram1104_left := by decide +kernel

def box27686_31_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1104_run0 0 0 1 7 (-52835198318172) true).map Grid.toRows)
def box27686_31_gram1104_right : Option (Grid 12) := box27686_31_gram1104_rightRows.map Grid.ofRows
theorem box27686_31_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1104_run0 0 0 1 7 (-52835198318172) true = box27686_31_gram1104_right := by decide +kernel

def box27686_31_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1104_left.bind (run row27686Orientation.signs 7 0x95415471923043a775a1a471a371))).map Grid.toRows)
def box27686_31_gram1105_run0 : Option (Grid 12) := box27686_31_gram1105_run0Rows.map Grid.ofRows
theorem box27686_31_gram1105_run0_eq : (box27686_31_gram1104_left.bind (run row27686Orientation.signs 7 0x95415471923043a775a1a471a371)) = box27686_31_gram1105_run0 := by decide +kernel

theorem box27686_31_gram1105_run : box27686_31_gram1104_left.bind (run row27686Orientation.signs 7 0x95415471923043a775a1a471a371) = box27686_31_gram1105_run0 :=
  box27686_31_gram1105_run0_eq

def box27686_31_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1105_run0 0 0 1 10 (133772290145611) false).map Grid.toRows)
def box27686_31_gram1105_left : Option (Grid 12) := box27686_31_gram1105_leftRows.map Grid.ofRows
theorem box27686_31_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1105_run0 0 0 1 10 (133772290145611) false = box27686_31_gram1105_left := by decide +kernel

def box27686_31_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1105_run0 0 0 1 10 (133772290145611) true).map Grid.toRows)
def box27686_31_gram1105_right : Option (Grid 12) := box27686_31_gram1105_rightRows.map Grid.ofRows
theorem box27686_31_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1105_run0 0 0 1 10 (133772290145611) true = box27686_31_gram1105_right := by decide +kernel

def box27686_31_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1105_left.bind (run row27686Orientation.signs 1 0xa953))).map Grid.toRows)
def box27686_31_gram1106_run0 : Option (Grid 12) := box27686_31_gram1106_run0Rows.map Grid.ofRows
theorem box27686_31_gram1106_run0_eq : (box27686_31_gram1105_left.bind (run row27686Orientation.signs 1 0xa953)) = box27686_31_gram1106_run0 := by decide +kernel

theorem box27686_31_gram1106_run : box27686_31_gram1105_left.bind (run row27686Orientation.signs 1 0xa953) = box27686_31_gram1106_run0 :=
  box27686_31_gram1106_run0_eq

def box27686_31_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1106_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram1106_left : Option (Grid 12) := box27686_31_gram1106_leftRows.map Grid.ofRows
theorem box27686_31_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1106_run0 0 0 3 7 (10520234941155) false = box27686_31_gram1106_left := by decide +kernel

def box27686_31_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1106_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram1106_right : Option (Grid 12) := box27686_31_gram1106_rightRows.map Grid.ofRows
theorem box27686_31_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1106_run0 0 0 3 7 (10520234941155) true = box27686_31_gram1106_right := by decide +kernel

def box27686_31_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1106_left.bind (run row27686Orientation.signs 13 0x2173213032102173213063203210217321303210217360727031))).map Grid.toRows)
def box27686_31_gram1107_run0 : Option (Grid 12) := box27686_31_gram1107_run0Rows.map Grid.ofRows
theorem box27686_31_gram1107_run0_eq : (box27686_31_gram1106_left.bind (run row27686Orientation.signs 13 0x2173213032102173213063203210217321303210217360727031)) = box27686_31_gram1107_run0 := by decide +kernel

theorem box27686_31_gram1107_run : box27686_31_gram1106_left.bind (run row27686Orientation.signs 13 0x2173213032102173213063203210217321303210217360727031) = box27686_31_gram1107_run0 :=
  box27686_31_gram1107_run0_eq

def box27686_31_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1107_run0 0 0 1 7 (-64039745413263) false).map Grid.toRows)
def box27686_31_gram1107_left : Option (Grid 12) := box27686_31_gram1107_leftRows.map Grid.ofRows
theorem box27686_31_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1107_run0 0 0 1 7 (-64039745413263) false = box27686_31_gram1107_left := by decide +kernel

def box27686_31_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1107_run0 0 0 1 7 (-64039745413263) true).map Grid.toRows)
def box27686_31_gram1107_right : Option (Grid 12) := box27686_31_gram1107_rightRows.map Grid.ofRows
theorem box27686_31_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1107_run0 0 0 1 7 (-64039745413263) true = box27686_31_gram1107_right := by decide +kernel

theorem box27686_31_gram1130_run : box27686_31_gram1106_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1106_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1106_right

def box27686_31_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1106_right 0 0 1 7 (-64039745413263) false).map Grid.toRows)
def box27686_31_gram1130_left : Option (Grid 12) := box27686_31_gram1130_leftRows.map Grid.ofRows
theorem box27686_31_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1106_right 0 0 1 7 (-64039745413263) false = box27686_31_gram1130_left := by decide +kernel

def box27686_31_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1106_right 0 0 1 7 (-64039745413263) true).map Grid.toRows)
def box27686_31_gram1130_right : Option (Grid 12) := box27686_31_gram1130_rightRows.map Grid.ofRows
theorem box27686_31_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1106_right 0 0 1 7 (-64039745413263) true = box27686_31_gram1130_right := by decide +kernel

def box27686_31_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1105_right.bind (run row27686Orientation.signs 3 0x87a1a9312130))).map Grid.toRows)
def box27686_31_gram1151_run0 : Option (Grid 12) := box27686_31_gram1151_run0Rows.map Grid.ofRows
theorem box27686_31_gram1151_run0_eq : (box27686_31_gram1105_right.bind (run row27686Orientation.signs 3 0x87a1a9312130)) = box27686_31_gram1151_run0 := by decide +kernel

theorem box27686_31_gram1151_run : box27686_31_gram1105_right.bind (run row27686Orientation.signs 3 0x87a1a9312130) = box27686_31_gram1151_run0 :=
  box27686_31_gram1151_run0_eq

def box27686_31_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1151_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram1151_left : Option (Grid 12) := box27686_31_gram1151_leftRows.map Grid.ofRows
theorem box27686_31_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1151_run0 0 0 3 7 (10520234941155) false = box27686_31_gram1151_left := by decide +kernel

def box27686_31_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1151_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram1151_right : Option (Grid 12) := box27686_31_gram1151_rightRows.map Grid.ofRows
theorem box27686_31_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1151_run0 0 0 3 7 (10520234941155) true = box27686_31_gram1151_right := by decide +kernel

def box27686_31_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1151_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
def box27686_31_gram1161_run0 : Option (Grid 12) := box27686_31_gram1161_run0Rows.map Grid.ofRows
theorem box27686_31_gram1161_run0_eq : (box27686_31_gram1151_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_31_gram1161_run0 := by decide +kernel

theorem box27686_31_gram1161_run : box27686_31_gram1151_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_31_gram1161_run0 :=
  box27686_31_gram1161_run0_eq

def box27686_31_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1161_run0 0 0 1 7 (-64039745413263) false).map Grid.toRows)
def box27686_31_gram1161_left : Option (Grid 12) := box27686_31_gram1161_leftRows.map Grid.ofRows
theorem box27686_31_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1161_run0 0 0 1 7 (-64039745413263) false = box27686_31_gram1161_left := by decide +kernel

def box27686_31_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1161_run0 0 0 1 7 (-64039745413263) true).map Grid.toRows)
def box27686_31_gram1161_right : Option (Grid 12) := box27686_31_gram1161_rightRows.map Grid.ofRows
theorem box27686_31_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1161_run0 0 0 1 7 (-64039745413263) true = box27686_31_gram1161_right := by decide +kernel

def box27686_31_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1104_right.bind (run row27686Orientation.signs 12 0x765361529230213032105273217353713210217375a12130))).map Grid.toRows)
def box27686_31_gram1180_run0 : Option (Grid 12) := box27686_31_gram1180_run0Rows.map Grid.ofRows
theorem box27686_31_gram1180_run0_eq : (box27686_31_gram1104_right.bind (run row27686Orientation.signs 12 0x765361529230213032105273217353713210217375a12130)) = box27686_31_gram1180_run0 := by decide +kernel

theorem box27686_31_gram1180_run : box27686_31_gram1104_right.bind (run row27686Orientation.signs 12 0x765361529230213032105273217353713210217375a12130) = box27686_31_gram1180_run0 :=
  box27686_31_gram1180_run0_eq

def box27686_31_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1180_run0 0 0 1 10 (133772290145611) false).map Grid.toRows)
def box27686_31_gram1180_left : Option (Grid 12) := box27686_31_gram1180_leftRows.map Grid.ofRows
theorem box27686_31_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1180_run0 0 0 1 10 (133772290145611) false = box27686_31_gram1180_left := by decide +kernel

def box27686_31_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1180_run0 0 0 1 10 (133772290145611) true).map Grid.toRows)
def box27686_31_gram1180_right : Option (Grid 12) := box27686_31_gram1180_rightRows.map Grid.ofRows
theorem box27686_31_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1180_run0 0 0 1 10 (133772290145611) true = box27686_31_gram1180_right := by decide +kernel

def box27686_31_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1180_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_31_gram1181_run0 : Option (Grid 12) := box27686_31_gram1181_run0Rows.map Grid.ofRows
theorem box27686_31_gram1181_run0_eq : (box27686_31_gram1180_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_31_gram1181_run0 := by decide +kernel

theorem box27686_31_gram1181_run : box27686_31_gram1180_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_31_gram1181_run0 :=
  box27686_31_gram1181_run0_eq

def box27686_31_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1181_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
def box27686_31_gram1181_left : Option (Grid 12) := box27686_31_gram1181_leftRows.map Grid.ofRows
theorem box27686_31_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1181_run0 0 0 3 7 (10520234941155) false = box27686_31_gram1181_left := by decide +kernel

def box27686_31_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1181_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
def box27686_31_gram1181_right : Option (Grid 12) := box27686_31_gram1181_rightRows.map Grid.ofRows
theorem box27686_31_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1181_run0 0 0 3 7 (10520234941155) true = box27686_31_gram1181_right := by decide +kernel

theorem box27686_31_gram1218_run : box27686_31_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram0_right

def box27686_31_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_right 0 0 3 7 (115967741080835) false).map Grid.toRows)
def box27686_31_gram1218_left : Option (Grid 12) := box27686_31_gram1218_leftRows.map Grid.ofRows
theorem box27686_31_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_31_gram0_right 0 0 3 7 (115967741080835) false = box27686_31_gram1218_left := by decide +kernel

def box27686_31_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram0_right 0 0 3 7 (115967741080835) true).map Grid.toRows)
def box27686_31_gram1218_right : Option (Grid 12) := box27686_31_gram1218_rightRows.map Grid.ofRows
theorem box27686_31_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_31_gram0_right 0 0 3 7 (115967741080835) true = box27686_31_gram1218_right := by decide +kernel

theorem box27686_31_gram1219_run : box27686_31_gram1218_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1218_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1218_left

def box27686_31_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1218_left 0 0 1 10 (120062480888714) false).map Grid.toRows)
def box27686_31_gram1219_left : Option (Grid 12) := box27686_31_gram1219_leftRows.map Grid.ofRows
theorem box27686_31_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1218_left 0 0 1 10 (120062480888714) false = box27686_31_gram1219_left := by decide +kernel

def box27686_31_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1218_left 0 0 1 10 (120062480888714) true).map Grid.toRows)
def box27686_31_gram1219_right : Option (Grid 12) := box27686_31_gram1219_rightRows.map Grid.ofRows
theorem box27686_31_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1218_left 0 0 1 10 (120062480888714) true = box27686_31_gram1219_right := by decide +kernel

theorem box27686_31_gram1220_run : box27686_31_gram1219_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1219_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1219_left

def box27686_31_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1219_left 0 0 1 7 (-117420491681559) false).map Grid.toRows)
def box27686_31_gram1220_left : Option (Grid 12) := box27686_31_gram1220_leftRows.map Grid.ofRows
theorem box27686_31_gram1220_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1219_left 0 0 1 7 (-117420491681559) false = box27686_31_gram1220_left := by decide +kernel

def box27686_31_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1219_left 0 0 1 7 (-117420491681559) true).map Grid.toRows)
def box27686_31_gram1220_right : Option (Grid 12) := box27686_31_gram1220_rightRows.map Grid.ofRows
theorem box27686_31_gram1220_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1219_left 0 0 1 7 (-117420491681559) true = box27686_31_gram1220_right := by decide +kernel

theorem box27686_31_gram1256_run : box27686_31_gram1220_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1220_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1220_right

def box27686_31_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1220_right 0 0 3 7 (69102182796533) false).map Grid.toRows)
def box27686_31_gram1256_left : Option (Grid 12) := box27686_31_gram1256_leftRows.map Grid.ofRows
theorem box27686_31_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1220_right 0 0 3 7 (69102182796533) false = box27686_31_gram1256_left := by decide +kernel

def box27686_31_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1220_right 0 0 3 7 (69102182796533) true).map Grid.toRows)
def box27686_31_gram1256_right : Option (Grid 12) := box27686_31_gram1256_rightRows.map Grid.ofRows
theorem box27686_31_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1220_right 0 0 3 7 (69102182796533) true = box27686_31_gram1256_right := by decide +kernel

theorem box27686_31_gram1257_run : box27686_31_gram1256_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1256_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1256_left

def box27686_31_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1256_left 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram1257_left : Option (Grid 12) := box27686_31_gram1257_leftRows.map Grid.ofRows
theorem box27686_31_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1256_left 0 0 1 10 (75244292508352) false = box27686_31_gram1257_left := by decide +kernel

def box27686_31_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1256_left 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram1257_right : Option (Grid 12) := box27686_31_gram1257_rightRows.map Grid.ofRows
theorem box27686_31_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1256_left 0 0 1 10 (75244292508352) true = box27686_31_gram1257_right := by decide +kernel

theorem box27686_31_gram1258_run : box27686_31_gram1257_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1257_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1257_left

def box27686_31_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1257_left 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram1258_left : Option (Grid 12) := box27686_31_gram1258_leftRows.map Grid.ofRows
theorem box27686_31_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1257_left 0 0 1 7 (-73923297904775) false = box27686_31_gram1258_left := by decide +kernel

def box27686_31_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1257_left 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram1258_right : Option (Grid 12) := box27686_31_gram1258_rightRows.map Grid.ofRows
theorem box27686_31_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1257_left 0 0 1 7 (-73923297904775) true = box27686_31_gram1258_right := by decide +kernel

theorem box27686_31_gram1296_run : box27686_31_gram1258_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1258_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1258_right

def box27686_31_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1258_right 0 0 3 7 (45669403654382) false).map Grid.toRows)
def box27686_31_gram1296_left : Option (Grid 12) := box27686_31_gram1296_leftRows.map Grid.ofRows
theorem box27686_31_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1258_right 0 0 3 7 (45669403654382) false = box27686_31_gram1296_left := by decide +kernel

def box27686_31_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1258_right 0 0 3 7 (45669403654382) true).map Grid.toRows)
def box27686_31_gram1296_right : Option (Grid 12) := box27686_31_gram1296_rightRows.map Grid.ofRows
theorem box27686_31_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1258_right 0 0 3 7 (45669403654382) true = box27686_31_gram1296_right := by decide +kernel

def box27686_31_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1296_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_31_gram1297_run0 : Option (Grid 12) := box27686_31_gram1297_run0Rows.map Grid.ofRows
theorem box27686_31_gram1297_run0_eq : (box27686_31_gram1296_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram1297_run0 := by decide +kernel

theorem box27686_31_gram1297_run : box27686_31_gram1296_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram1297_run0 :=
  box27686_31_gram1297_run0_eq

def box27686_31_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1297_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
def box27686_31_gram1297_left : Option (Grid 12) := box27686_31_gram1297_leftRows.map Grid.ofRows
theorem box27686_31_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1297_run0 0 0 1 10 (52835198318171) false = box27686_31_gram1297_left := by decide +kernel

def box27686_31_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1297_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
def box27686_31_gram1297_right : Option (Grid 12) := box27686_31_gram1297_rightRows.map Grid.ofRows
theorem box27686_31_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1297_run0 0 0 1 10 (52835198318171) true = box27686_31_gram1297_right := by decide +kernel

def box27686_31_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1297_left.bind (run row27686Orientation.signs 3 0x8173a07387a1))).map Grid.toRows)
def box27686_31_gram1298_run0 : Option (Grid 12) := box27686_31_gram1298_run0Rows.map Grid.ofRows
theorem box27686_31_gram1298_run0_eq : (box27686_31_gram1297_left.bind (run row27686Orientation.signs 3 0x8173a07387a1)) = box27686_31_gram1298_run0 := by decide +kernel

theorem box27686_31_gram1298_run : box27686_31_gram1297_left.bind (run row27686Orientation.signs 3 0x8173a07387a1) = box27686_31_gram1298_run0 :=
  box27686_31_gram1298_run0_eq

def box27686_31_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1298_run0 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1298_left : Option (Grid 12) := box27686_31_gram1298_leftRows.map Grid.ofRows
theorem box27686_31_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1298_run0 0 0 1 7 (-52174701016383) false = box27686_31_gram1298_left := by decide +kernel

def box27686_31_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1298_run0 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1298_right : Option (Grid 12) := box27686_31_gram1298_rightRows.map Grid.ofRows
theorem box27686_31_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1298_run0 0 0 1 7 (-52174701016383) true = box27686_31_gram1298_right := by decide +kernel

def box27686_31_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1297_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1))).map Grid.toRows)
def box27686_31_gram1313_run0 : Option (Grid 12) := box27686_31_gram1313_run0Rows.map Grid.ofRows
theorem box27686_31_gram1313_run0_eq : (box27686_31_gram1297_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1)) = box27686_31_gram1313_run0 := by decide +kernel

theorem box27686_31_gram1313_run : box27686_31_gram1297_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1) = box27686_31_gram1313_run0 :=
  box27686_31_gram1313_run0_eq

def box27686_31_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1313_run0 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1313_left : Option (Grid 12) := box27686_31_gram1313_leftRows.map Grid.ofRows
theorem box27686_31_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1313_run0 0 0 1 7 (-52174701016383) false = box27686_31_gram1313_left := by decide +kernel

def box27686_31_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1313_run0 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1313_right : Option (Grid 12) := box27686_31_gram1313_rightRows.map Grid.ofRows
theorem box27686_31_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1313_run0 0 0 1 7 (-52174701016383) true = box27686_31_gram1313_right := by decide +kernel

theorem box27686_31_gram1332_run : box27686_31_gram1296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1296_right

def box27686_31_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1296_right 0 0 1 10 (52835198318171) false).map Grid.toRows)
def box27686_31_gram1332_left : Option (Grid 12) := box27686_31_gram1332_leftRows.map Grid.ofRows
theorem box27686_31_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1296_right 0 0 1 10 (52835198318171) false = box27686_31_gram1332_left := by decide +kernel

def box27686_31_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1296_right 0 0 1 10 (52835198318171) true).map Grid.toRows)
def box27686_31_gram1332_right : Option (Grid 12) := box27686_31_gram1332_rightRows.map Grid.ofRows
theorem box27686_31_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1296_right 0 0 1 10 (52835198318171) true = box27686_31_gram1332_right := by decide +kernel

theorem box27686_31_gram1352_run : box27686_31_gram1332_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1332_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1332_right

def box27686_31_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1332_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1352_left : Option (Grid 12) := box27686_31_gram1352_leftRows.map Grid.ofRows
theorem box27686_31_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1332_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1352_left := by decide +kernel

def box27686_31_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1332_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1352_right : Option (Grid 12) := box27686_31_gram1352_rightRows.map Grid.ofRows
theorem box27686_31_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1332_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1352_right := by decide +kernel

def box27686_31_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1352_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram1356_run0 : Option (Grid 12) := box27686_31_gram1356_run0Rows.map Grid.ofRows
theorem box27686_31_gram1356_run0_eq : (box27686_31_gram1352_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram1356_run0 := by decide +kernel

theorem box27686_31_gram1356_run : box27686_31_gram1352_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram1356_run0 :=
  box27686_31_gram1356_run0_eq

def box27686_31_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1356_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram1356_left : Option (Grid 12) := box27686_31_gram1356_leftRows.map Grid.ofRows
theorem box27686_31_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1356_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1356_left := by decide +kernel

def box27686_31_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1356_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram1356_right : Option (Grid 12) := box27686_31_gram1356_rightRows.map Grid.ofRows
theorem box27686_31_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1356_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1356_right := by decide +kernel

def box27686_31_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1356_right.bind (run row27686Orientation.signs 3 0x637270313270))).map Grid.toRows)
def box27686_31_gram1364_run0 : Option (Grid 12) := box27686_31_gram1364_run0Rows.map Grid.ofRows
theorem box27686_31_gram1364_run0_eq : (box27686_31_gram1356_right.bind (run row27686Orientation.signs 3 0x637270313270)) = box27686_31_gram1364_run0 := by decide +kernel

theorem box27686_31_gram1364_run : box27686_31_gram1356_right.bind (run row27686Orientation.signs 3 0x637270313270) = box27686_31_gram1364_run0 :=
  box27686_31_gram1364_run0_eq

def box27686_31_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1364_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
def box27686_31_gram1364_left : Option (Grid 12) := box27686_31_gram1364_leftRows.map Grid.ofRows
theorem box27686_31_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1364_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1364_left := by decide +kernel

def box27686_31_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1364_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
def box27686_31_gram1364_right : Option (Grid 12) := box27686_31_gram1364_rightRows.map Grid.ofRows
theorem box27686_31_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1364_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1364_right := by decide +kernel

theorem box27686_31_gram1377_run : box27686_31_gram1257_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1257_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1257_right

def box27686_31_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1257_right 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram1377_left : Option (Grid 12) := box27686_31_gram1377_leftRows.map Grid.ofRows
theorem box27686_31_gram1377_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1257_right 0 0 1 7 (-73923297904775) false = box27686_31_gram1377_left := by decide +kernel

def box27686_31_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1257_right 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram1377_right : Option (Grid 12) := box27686_31_gram1377_rightRows.map Grid.ofRows
theorem box27686_31_gram1377_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1257_right 0 0 1 7 (-73923297904775) true = box27686_31_gram1377_right := by decide +kernel

theorem box27686_31_gram1378_run : box27686_31_gram1377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1377_left

def box27686_31_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1377_left 0 0 3 7 (45669403654382) false).map Grid.toRows)
def box27686_31_gram1378_left : Option (Grid 12) := box27686_31_gram1378_leftRows.map Grid.ofRows
theorem box27686_31_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1377_left 0 0 3 7 (45669403654382) false = box27686_31_gram1378_left := by decide +kernel

def box27686_31_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1377_left 0 0 3 7 (45669403654382) true).map Grid.toRows)
def box27686_31_gram1378_right : Option (Grid 12) := box27686_31_gram1378_rightRows.map Grid.ofRows
theorem box27686_31_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1377_left 0 0 3 7 (45669403654382) true = box27686_31_gram1378_right := by decide +kernel

theorem box27686_31_gram1441_run : box27686_31_gram1377_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1377_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1377_right

def box27686_31_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1377_right 0 0 3 7 (45669403654382) false).map Grid.toRows)
def box27686_31_gram1441_left : Option (Grid 12) := box27686_31_gram1441_leftRows.map Grid.ofRows
theorem box27686_31_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1377_right 0 0 3 7 (45669403654382) false = box27686_31_gram1441_left := by decide +kernel

def box27686_31_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1377_right 0 0 3 7 (45669403654382) true).map Grid.toRows)
def box27686_31_gram1441_right : Option (Grid 12) := box27686_31_gram1441_rightRows.map Grid.ofRows
theorem box27686_31_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1377_right 0 0 3 7 (45669403654382) true = box27686_31_gram1441_right := by decide +kernel

def box27686_31_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1441_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_31_gram1442_run0 : Option (Grid 12) := box27686_31_gram1442_run0Rows.map Grid.ofRows
theorem box27686_31_gram1442_run0_eq : (box27686_31_gram1441_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram1442_run0 := by decide +kernel

theorem box27686_31_gram1442_run : box27686_31_gram1441_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram1442_run0 :=
  box27686_31_gram1442_run0_eq

def box27686_31_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram1442_left : Option (Grid 12) := box27686_31_gram1442_leftRows.map Grid.ofRows
theorem box27686_31_gram1442_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_run0 0 0 1 10 (97653386698533) false = box27686_31_gram1442_left := by decide +kernel

def box27686_31_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram1442_right : Option (Grid 12) := box27686_31_gram1442_rightRows.map Grid.ofRows
theorem box27686_31_gram1442_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_run0 0 0 1 10 (97653386698533) true = box27686_31_gram1442_right := by decide +kernel

theorem box27686_31_gram1443_run : box27686_31_gram1442_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1442_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1442_left

def box27686_31_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1443_left : Option (Grid 12) := box27686_31_gram1443_leftRows.map Grid.ofRows
theorem box27686_31_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_left 0 0 1 7 (-52174701016383) false = box27686_31_gram1443_left := by decide +kernel

def box27686_31_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1443_right : Option (Grid 12) := box27686_31_gram1443_rightRows.map Grid.ofRows
theorem box27686_31_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_left 0 0 1 7 (-52174701016383) true = box27686_31_gram1443_right := by decide +kernel

theorem box27686_31_gram1457_run : box27686_31_gram1443_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1443_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1443_right

def box27686_31_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1443_right 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram1457_left : Option (Grid 12) := box27686_31_gram1457_leftRows.map Grid.ofRows
theorem box27686_31_gram1457_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1443_right 0 0 3 7 (33953014083306) false = box27686_31_gram1457_left := by decide +kernel

def box27686_31_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1443_right 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram1457_right : Option (Grid 12) := box27686_31_gram1457_rightRows.map Grid.ofRows
theorem box27686_31_gram1457_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1443_right 0 0 3 7 (33953014083306) true = box27686_31_gram1457_right := by decide +kernel

theorem box27686_31_gram1476_run : box27686_31_gram1442_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1442_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1442_right

def box27686_31_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1476_left : Option (Grid 12) := box27686_31_gram1476_leftRows.map Grid.ofRows
theorem box27686_31_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1476_left := by decide +kernel

def box27686_31_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1442_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1476_right : Option (Grid 12) := box27686_31_gram1476_rightRows.map Grid.ofRows
theorem box27686_31_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1442_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1476_right := by decide +kernel

def box27686_31_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1476_left.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371))).map Grid.toRows)
def box27686_31_gram1477_run0 : Option (Grid 12) := box27686_31_gram1477_run0Rows.map Grid.ofRows
theorem box27686_31_gram1477_run0_eq : (box27686_31_gram1476_left.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371)) = box27686_31_gram1477_run0 := by decide +kernel

theorem box27686_31_gram1477_run : box27686_31_gram1476_left.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371) = box27686_31_gram1477_run0 :=
  box27686_31_gram1477_run0_eq

def box27686_31_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1477_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram1477_left : Option (Grid 12) := box27686_31_gram1477_leftRows.map Grid.ofRows
theorem box27686_31_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1477_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1477_left := by decide +kernel

def box27686_31_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1477_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram1477_right : Option (Grid 12) := box27686_31_gram1477_rightRows.map Grid.ofRows
theorem box27686_31_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1477_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1477_right := by decide +kernel

def box27686_31_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1476_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173))).map Grid.toRows)
def box27686_31_gram1504_run0 : Option (Grid 12) := box27686_31_gram1504_run0Rows.map Grid.ofRows
theorem box27686_31_gram1504_run0_eq : (box27686_31_gram1476_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173)) = box27686_31_gram1504_run0 := by decide +kernel

theorem box27686_31_gram1504_run : box27686_31_gram1476_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173) = box27686_31_gram1504_run0 :=
  box27686_31_gram1504_run0_eq

def box27686_31_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1504_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram1504_left : Option (Grid 12) := box27686_31_gram1504_leftRows.map Grid.ofRows
theorem box27686_31_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1504_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1504_left := by decide +kernel

def box27686_31_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1504_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram1504_right : Option (Grid 12) := box27686_31_gram1504_rightRows.map Grid.ofRows
theorem box27686_31_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1504_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1504_right := by decide +kernel

def box27686_31_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1504_right.bind (run row27686Orientation.signs 4 0x87a36372a3713210))).map Grid.toRows)
def box27686_31_gram1518_run0 : Option (Grid 12) := box27686_31_gram1518_run0Rows.map Grid.ofRows
theorem box27686_31_gram1518_run0_eq : (box27686_31_gram1504_right.bind (run row27686Orientation.signs 4 0x87a36372a3713210)) = box27686_31_gram1518_run0 := by decide +kernel

theorem box27686_31_gram1518_run : box27686_31_gram1504_right.bind (run row27686Orientation.signs 4 0x87a36372a3713210) = box27686_31_gram1518_run0 :=
  box27686_31_gram1518_run0_eq

def box27686_31_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1518_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram1518_left : Option (Grid 12) := box27686_31_gram1518_leftRows.map Grid.ofRows
theorem box27686_31_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1518_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1518_left := by decide +kernel

def box27686_31_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1518_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram1518_right : Option (Grid 12) := box27686_31_gram1518_rightRows.map Grid.ofRows
theorem box27686_31_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1518_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1518_right := by decide +kernel

theorem box27686_31_gram1537_run : box27686_31_gram1441_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1441_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1441_right

def box27686_31_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1441_right 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram1537_left : Option (Grid 12) := box27686_31_gram1537_leftRows.map Grid.ofRows
theorem box27686_31_gram1537_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1441_right 0 0 1 10 (97653386698533) false = box27686_31_gram1537_left := by decide +kernel

def box27686_31_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1441_right 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram1537_right : Option (Grid 12) := box27686_31_gram1537_rightRows.map Grid.ofRows
theorem box27686_31_gram1537_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1441_right 0 0 1 10 (97653386698533) true = box27686_31_gram1537_right := by decide +kernel

theorem box27686_31_gram1538_run : box27686_31_gram1537_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1537_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1537_left

def box27686_31_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1537_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1538_left : Option (Grid 12) := box27686_31_gram1538_leftRows.map Grid.ofRows
theorem box27686_31_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1537_left 0 0 1 7 (-52174701016383) false = box27686_31_gram1538_left := by decide +kernel

def box27686_31_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1537_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1538_right : Option (Grid 12) := box27686_31_gram1538_rightRows.map Grid.ofRows
theorem box27686_31_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1537_left 0 0 1 7 (-52174701016383) true = box27686_31_gram1538_right := by decide +kernel

def box27686_31_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1538_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram1550_run0 : Option (Grid 12) := box27686_31_gram1550_run0Rows.map Grid.ofRows
theorem box27686_31_gram1550_run0_eq : (box27686_31_gram1538_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram1550_run0 := by decide +kernel

theorem box27686_31_gram1550_run : box27686_31_gram1538_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram1550_run0 :=
  box27686_31_gram1550_run0_eq

def box27686_31_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1550_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram1550_left : Option (Grid 12) := box27686_31_gram1550_leftRows.map Grid.ofRows
theorem box27686_31_gram1550_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1550_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1550_left := by decide +kernel

def box27686_31_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1550_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram1550_right : Option (Grid 12) := box27686_31_gram1550_rightRows.map Grid.ofRows
theorem box27686_31_gram1550_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1550_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1550_right := by decide +kernel

def box27686_31_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1550_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_31_gram1551_run0 : Option (Grid 12) := box27686_31_gram1551_run0Rows.map Grid.ofRows
theorem box27686_31_gram1551_run0_eq : (box27686_31_gram1550_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_31_gram1551_run0 := by decide +kernel

theorem box27686_31_gram1551_run : box27686_31_gram1550_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_31_gram1551_run0 :=
  box27686_31_gram1551_run0_eq

def box27686_31_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1551_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram1551_left : Option (Grid 12) := box27686_31_gram1551_leftRows.map Grid.ofRows
theorem box27686_31_gram1551_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1551_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1551_left := by decide +kernel

def box27686_31_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1551_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram1551_right : Option (Grid 12) := box27686_31_gram1551_rightRows.map Grid.ofRows
theorem box27686_31_gram1551_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1551_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1551_right := by decide +kernel

def box27686_31_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1550_right.bind (run row27686Orientation.signs 2 0x63723270))).map Grid.toRows)
def box27686_31_gram1570_run0 : Option (Grid 12) := box27686_31_gram1570_run0Rows.map Grid.ofRows
theorem box27686_31_gram1570_run0_eq : (box27686_31_gram1550_right.bind (run row27686Orientation.signs 2 0x63723270)) = box27686_31_gram1570_run0 := by decide +kernel

theorem box27686_31_gram1570_run : box27686_31_gram1550_right.bind (run row27686Orientation.signs 2 0x63723270) = box27686_31_gram1570_run0 :=
  box27686_31_gram1570_run0_eq

def box27686_31_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1570_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram1570_left : Option (Grid 12) := box27686_31_gram1570_leftRows.map Grid.ofRows
theorem box27686_31_gram1570_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1570_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1570_left := by decide +kernel

def box27686_31_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1570_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram1570_right : Option (Grid 12) := box27686_31_gram1570_rightRows.map Grid.ofRows
theorem box27686_31_gram1570_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1570_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1570_right := by decide +kernel

theorem box27686_31_gram1582_run : box27686_31_gram1570_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1570_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1570_right

def box27686_31_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1570_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram1582_left : Option (Grid 12) := box27686_31_gram1582_leftRows.map Grid.ofRows
theorem box27686_31_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1570_right 0 0 1 7 (-41300402572187) false = box27686_31_gram1582_left := by decide +kernel

def box27686_31_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1570_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram1582_right : Option (Grid 12) := box27686_31_gram1582_rightRows.map Grid.ofRows
theorem box27686_31_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1570_right 0 0 1 7 (-41300402572187) true = box27686_31_gram1582_right := by decide +kernel

theorem box27686_31_gram1601_run : box27686_31_gram1537_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1537_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1537_right

def box27686_31_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1537_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1601_left : Option (Grid 12) := box27686_31_gram1601_leftRows.map Grid.ofRows
theorem box27686_31_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1537_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1601_left := by decide +kernel

def box27686_31_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1537_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1601_right : Option (Grid 12) := box27686_31_gram1601_rightRows.map Grid.ofRows
theorem box27686_31_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1537_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1601_right := by decide +kernel

def box27686_31_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1601_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_31_gram1602_run0 : Option (Grid 12) := box27686_31_gram1602_run0Rows.map Grid.ofRows
theorem box27686_31_gram1602_run0_eq : (box27686_31_gram1601_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram1602_run0 := by decide +kernel

theorem box27686_31_gram1602_run : box27686_31_gram1601_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram1602_run0 :=
  box27686_31_gram1602_run0_eq

def box27686_31_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1602_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram1602_left : Option (Grid 12) := box27686_31_gram1602_leftRows.map Grid.ofRows
theorem box27686_31_gram1602_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1602_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1602_left := by decide +kernel

def box27686_31_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1602_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram1602_right : Option (Grid 12) := box27686_31_gram1602_rightRows.map Grid.ofRows
theorem box27686_31_gram1602_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1602_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1602_right := by decide +kernel

def box27686_31_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1601_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram1633_run0 : Option (Grid 12) := box27686_31_gram1633_run0Rows.map Grid.ofRows
theorem box27686_31_gram1633_run0_eq : (box27686_31_gram1601_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram1633_run0 := by decide +kernel

theorem box27686_31_gram1633_run : box27686_31_gram1601_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram1633_run0 :=
  box27686_31_gram1633_run0_eq

def box27686_31_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1633_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram1633_left : Option (Grid 12) := box27686_31_gram1633_leftRows.map Grid.ofRows
theorem box27686_31_gram1633_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1633_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1633_left := by decide +kernel

def box27686_31_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1633_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram1633_right : Option (Grid 12) := box27686_31_gram1633_rightRows.map Grid.ofRows
theorem box27686_31_gram1633_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1633_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1633_right := by decide +kernel

def box27686_31_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1633_left.bind (run row27686Orientation.signs 4 0x923087a3a3713270))).map Grid.toRows)
def box27686_31_gram1634_run0 : Option (Grid 12) := box27686_31_gram1634_run0Rows.map Grid.ofRows
theorem box27686_31_gram1634_run0_eq : (box27686_31_gram1633_left.bind (run row27686Orientation.signs 4 0x923087a3a3713270)) = box27686_31_gram1634_run0 := by decide +kernel

theorem box27686_31_gram1634_run : box27686_31_gram1633_left.bind (run row27686Orientation.signs 4 0x923087a3a3713270) = box27686_31_gram1634_run0 :=
  box27686_31_gram1634_run0_eq

def box27686_31_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1634_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram1634_left : Option (Grid 12) := box27686_31_gram1634_leftRows.map Grid.ofRows
theorem box27686_31_gram1634_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1634_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1634_left := by decide +kernel

def box27686_31_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1634_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram1634_right : Option (Grid 12) := box27686_31_gram1634_rightRows.map Grid.ofRows
theorem box27686_31_gram1634_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1634_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1634_right := by decide +kernel

def box27686_31_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1633_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270))).map Grid.toRows)
def box27686_31_gram1657_run0 : Option (Grid 12) := box27686_31_gram1657_run0Rows.map Grid.ofRows
theorem box27686_31_gram1657_run0_eq : (box27686_31_gram1633_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270)) = box27686_31_gram1657_run0 := by decide +kernel

theorem box27686_31_gram1657_run : box27686_31_gram1633_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270) = box27686_31_gram1657_run0 :=
  box27686_31_gram1657_run0_eq

def box27686_31_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1657_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram1657_left : Option (Grid 12) := box27686_31_gram1657_leftRows.map Grid.ofRows
theorem box27686_31_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1657_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1657_left := by decide +kernel

def box27686_31_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1657_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram1657_right : Option (Grid 12) := box27686_31_gram1657_rightRows.map Grid.ofRows
theorem box27686_31_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1657_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1657_right := by decide +kernel

def box27686_31_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1657_left.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1))).map Grid.toRows)
def box27686_31_gram1658_run0 : Option (Grid 12) := box27686_31_gram1658_run0Rows.map Grid.ofRows
theorem box27686_31_gram1658_run0_eq : (box27686_31_gram1657_left.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1)) = box27686_31_gram1658_run0 := by decide +kernel

theorem box27686_31_gram1658_run : box27686_31_gram1657_left.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1) = box27686_31_gram1658_run0 :=
  box27686_31_gram1658_run0_eq

def box27686_31_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1658_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram1658_left : Option (Grid 12) := box27686_31_gram1658_leftRows.map Grid.ofRows
theorem box27686_31_gram1658_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1658_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1658_left := by decide +kernel

def box27686_31_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1658_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram1658_right : Option (Grid 12) := box27686_31_gram1658_rightRows.map Grid.ofRows
theorem box27686_31_gram1658_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1658_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1658_right := by decide +kernel

theorem box27686_31_gram1686_run : box27686_31_gram1256_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1256_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1256_right

def box27686_31_gram1686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1256_right 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram1686_left : Option (Grid 12) := box27686_31_gram1686_leftRows.map Grid.ofRows
theorem box27686_31_gram1686_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1256_right 0 0 1 10 (75244292508352) false = box27686_31_gram1686_left := by decide +kernel

def box27686_31_gram1686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1256_right 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram1686_right : Option (Grid 12) := box27686_31_gram1686_rightRows.map Grid.ofRows
theorem box27686_31_gram1686_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1256_right 0 0 1 10 (75244292508352) true = box27686_31_gram1686_right := by decide +kernel

theorem box27686_31_gram1687_run : box27686_31_gram1686_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1686_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1686_left

def box27686_31_gram1687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1686_left 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram1687_left : Option (Grid 12) := box27686_31_gram1687_leftRows.map Grid.ofRows
theorem box27686_31_gram1687_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1686_left 0 0 1 7 (-73923297904775) false = box27686_31_gram1687_left := by decide +kernel

def box27686_31_gram1687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1686_left 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram1687_right : Option (Grid 12) := box27686_31_gram1687_rightRows.map Grid.ofRows
theorem box27686_31_gram1687_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1686_left 0 0 1 7 (-73923297904775) true = box27686_31_gram1687_right := by decide +kernel

def box27686_31_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1687_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_31_gram1701_run0 : Option (Grid 12) := box27686_31_gram1701_run0Rows.map Grid.ofRows
theorem box27686_31_gram1701_run0_eq : (box27686_31_gram1687_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_31_gram1701_run0 := by decide +kernel

theorem box27686_31_gram1701_run : box27686_31_gram1687_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_31_gram1701_run0 :=
  box27686_31_gram1701_run0_eq

def box27686_31_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1701_run0 0 0 3 7 (92534961938684) false).map Grid.toRows)
def box27686_31_gram1701_left : Option (Grid 12) := box27686_31_gram1701_leftRows.map Grid.ofRows
theorem box27686_31_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1701_run0 0 0 3 7 (92534961938684) false = box27686_31_gram1701_left := by decide +kernel

def box27686_31_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1701_run0 0 0 3 7 (92534961938684) true).map Grid.toRows)
def box27686_31_gram1701_right : Option (Grid 12) := box27686_31_gram1701_rightRows.map Grid.ofRows
theorem box27686_31_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1701_run0 0 0 3 7 (92534961938684) true = box27686_31_gram1701_right := by decide +kernel

def box27686_31_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1701_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram1702_run0 : Option (Grid 12) := box27686_31_gram1702_run0Rows.map Grid.ofRows
theorem box27686_31_gram1702_run0_eq : (box27686_31_gram1701_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram1702_run0 := by decide +kernel

theorem box27686_31_gram1702_run : box27686_31_gram1701_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram1702_run0 :=
  box27686_31_gram1702_run0_eq

def box27686_31_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1702_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
def box27686_31_gram1702_left : Option (Grid 12) := box27686_31_gram1702_leftRows.map Grid.ofRows
theorem box27686_31_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1702_run0 0 0 1 10 (52835198318171) false = box27686_31_gram1702_left := by decide +kernel

def box27686_31_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1702_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
def box27686_31_gram1702_right : Option (Grid 12) := box27686_31_gram1702_rightRows.map Grid.ofRows
theorem box27686_31_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1702_run0 0 0 1 10 (52835198318171) true = box27686_31_gram1702_right := by decide +kernel

def box27686_31_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1702_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1))).map Grid.toRows)
def box27686_31_gram1703_run0 : Option (Grid 12) := box27686_31_gram1703_run0Rows.map Grid.ofRows
theorem box27686_31_gram1703_run0_eq : (box27686_31_gram1702_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1)) = box27686_31_gram1703_run0 := by decide +kernel

theorem box27686_31_gram1703_run : box27686_31_gram1702_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1) = box27686_31_gram1703_run0 :=
  box27686_31_gram1703_run0_eq

def box27686_31_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1703_run0 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1703_left : Option (Grid 12) := box27686_31_gram1703_leftRows.map Grid.ofRows
theorem box27686_31_gram1703_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1703_run0 0 0 1 7 (-52174701016383) false = box27686_31_gram1703_left := by decide +kernel

def box27686_31_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1703_run0 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1703_right : Option (Grid 12) := box27686_31_gram1703_rightRows.map Grid.ofRows
theorem box27686_31_gram1703_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1703_run0 0 0 1 7 (-52174701016383) true = box27686_31_gram1703_right := by decide +kernel

theorem box27686_31_gram1705_run : box27686_31_gram1703_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1703_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1703_right

def box27686_31_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1703_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram1705_left : Option (Grid 12) := box27686_31_gram1705_leftRows.map Grid.ofRows
theorem box27686_31_gram1705_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1703_right 0 0 3 7 (80818572367608) false = box27686_31_gram1705_left := by decide +kernel

def box27686_31_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1703_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram1705_right : Option (Grid 12) := box27686_31_gram1705_rightRows.map Grid.ofRows
theorem box27686_31_gram1705_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1703_right 0 0 3 7 (80818572367608) true = box27686_31_gram1705_right := by decide +kernel

theorem box27686_31_gram1732_run : box27686_31_gram1702_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1702_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1702_right

def box27686_31_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1702_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1732_left : Option (Grid 12) := box27686_31_gram1732_leftRows.map Grid.ofRows
theorem box27686_31_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1702_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1732_left := by decide +kernel

def box27686_31_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1702_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1732_right : Option (Grid 12) := box27686_31_gram1732_rightRows.map Grid.ofRows
theorem box27686_31_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1702_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1732_right := by decide +kernel

theorem box27686_31_gram1734_run : box27686_31_gram1732_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1732_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1732_right

def box27686_31_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1732_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram1734_left : Option (Grid 12) := box27686_31_gram1734_leftRows.map Grid.ofRows
theorem box27686_31_gram1734_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1732_right 0 0 3 7 (80818572367608) false = box27686_31_gram1734_left := by decide +kernel

def box27686_31_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1732_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram1734_right : Option (Grid 12) := box27686_31_gram1734_rightRows.map Grid.ofRows
theorem box27686_31_gram1734_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1732_right 0 0 3 7 (80818572367608) true = box27686_31_gram1734_right := by decide +kernel

def box27686_31_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1734_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram1735_run0 : Option (Grid 12) := box27686_31_gram1735_run0Rows.map Grid.ofRows
theorem box27686_31_gram1735_run0_eq : (box27686_31_gram1734_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram1735_run0 := by decide +kernel

theorem box27686_31_gram1735_run : box27686_31_gram1734_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram1735_run0 :=
  box27686_31_gram1735_run0_eq

def box27686_31_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1735_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
def box27686_31_gram1735_left : Option (Grid 12) := box27686_31_gram1735_leftRows.map Grid.ofRows
theorem box27686_31_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1735_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1735_left := by decide +kernel

def box27686_31_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1735_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
def box27686_31_gram1735_right : Option (Grid 12) := box27686_31_gram1735_rightRows.map Grid.ofRows
theorem box27686_31_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1735_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1735_right := by decide +kernel

def box27686_31_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1734_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram1756_run0 : Option (Grid 12) := box27686_31_gram1756_run0Rows.map Grid.ofRows
theorem box27686_31_gram1756_run0_eq : (box27686_31_gram1734_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram1756_run0 := by decide +kernel

theorem box27686_31_gram1756_run : box27686_31_gram1734_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram1756_run0 :=
  box27686_31_gram1756_run0_eq

def box27686_31_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1756_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
def box27686_31_gram1756_left : Option (Grid 12) := box27686_31_gram1756_leftRows.map Grid.ofRows
theorem box27686_31_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1756_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1756_left := by decide +kernel

def box27686_31_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1756_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
def box27686_31_gram1756_right : Option (Grid 12) := box27686_31_gram1756_rightRows.map Grid.ofRows
theorem box27686_31_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1756_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1756_right := by decide +kernel

theorem box27686_31_gram1787_run : box27686_31_gram1701_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1701_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1701_right

def box27686_31_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1701_right 0 0 1 10 (52835198318171) false).map Grid.toRows)
def box27686_31_gram1787_left : Option (Grid 12) := box27686_31_gram1787_leftRows.map Grid.ofRows
theorem box27686_31_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1701_right 0 0 1 10 (52835198318171) false = box27686_31_gram1787_left := by decide +kernel

def box27686_31_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1701_right 0 0 1 10 (52835198318171) true).map Grid.toRows)
def box27686_31_gram1787_right : Option (Grid 12) := box27686_31_gram1787_rightRows.map Grid.ofRows
theorem box27686_31_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1701_right 0 0 1 10 (52835198318171) true = box27686_31_gram1787_right := by decide +kernel

theorem box27686_31_gram1805_run : box27686_31_gram1787_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1787_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1787_right

def box27686_31_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1787_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1805_left : Option (Grid 12) := box27686_31_gram1805_leftRows.map Grid.ofRows
theorem box27686_31_gram1805_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1787_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1805_left := by decide +kernel

def box27686_31_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1787_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1805_right : Option (Grid 12) := box27686_31_gram1805_rightRows.map Grid.ofRows
theorem box27686_31_gram1805_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1787_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1805_right := by decide +kernel

theorem box27686_31_gram1807_run : box27686_31_gram1805_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1805_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1805_right

def box27686_31_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1805_right 0 0 3 7 (104251351509759) false).map Grid.toRows)
def box27686_31_gram1807_left : Option (Grid 12) := box27686_31_gram1807_leftRows.map Grid.ofRows
theorem box27686_31_gram1807_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1805_right 0 0 3 7 (104251351509759) false = box27686_31_gram1807_left := by decide +kernel

def box27686_31_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1805_right 0 0 3 7 (104251351509759) true).map Grid.toRows)
def box27686_31_gram1807_right : Option (Grid 12) := box27686_31_gram1807_rightRows.map Grid.ofRows
theorem box27686_31_gram1807_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1805_right 0 0 3 7 (104251351509759) true = box27686_31_gram1807_right := by decide +kernel

def box27686_31_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1807_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031))).map Grid.toRows)
def box27686_31_gram1808_run0 : Option (Grid 12) := box27686_31_gram1808_run0Rows.map Grid.ofRows
theorem box27686_31_gram1808_run0_eq : (box27686_31_gram1807_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031)) = box27686_31_gram1808_run0 := by decide +kernel

theorem box27686_31_gram1808_run : box27686_31_gram1807_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031) = box27686_31_gram1808_run0 :=
  box27686_31_gram1808_run0_eq

def box27686_31_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1808_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
def box27686_31_gram1808_left : Option (Grid 12) := box27686_31_gram1808_leftRows.map Grid.ofRows
theorem box27686_31_gram1808_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1808_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1808_left := by decide +kernel

def box27686_31_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1808_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
def box27686_31_gram1808_right : Option (Grid 12) := box27686_31_gram1808_rightRows.map Grid.ofRows
theorem box27686_31_gram1808_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1808_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1808_right := by decide +kernel

theorem box27686_31_gram1852_run : box27686_31_gram1686_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1686_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1686_right

def box27686_31_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1686_right 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram1852_left : Option (Grid 12) := box27686_31_gram1852_leftRows.map Grid.ofRows
theorem box27686_31_gram1852_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1686_right 0 0 1 7 (-73923297904775) false = box27686_31_gram1852_left := by decide +kernel

def box27686_31_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1686_right 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram1852_right : Option (Grid 12) := box27686_31_gram1852_rightRows.map Grid.ofRows
theorem box27686_31_gram1852_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1686_right 0 0 1 7 (-73923297904775) true = box27686_31_gram1852_right := by decide +kernel

theorem box27686_31_gram1896_run : box27686_31_gram1852_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1852_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1852_right

def box27686_31_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1852_right 0 0 3 7 (92534961938684) false).map Grid.toRows)
def box27686_31_gram1896_left : Option (Grid 12) := box27686_31_gram1896_leftRows.map Grid.ofRows
theorem box27686_31_gram1896_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1852_right 0 0 3 7 (92534961938684) false = box27686_31_gram1896_left := by decide +kernel

def box27686_31_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1852_right 0 0 3 7 (92534961938684) true).map Grid.toRows)
def box27686_31_gram1896_right : Option (Grid 12) := box27686_31_gram1896_rightRows.map Grid.ofRows
theorem box27686_31_gram1896_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1852_right 0 0 3 7 (92534961938684) true = box27686_31_gram1896_right := by decide +kernel

theorem box27686_31_gram1897_run : box27686_31_gram1896_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1896_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1896_left

def box27686_31_gram1897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1896_left 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram1897_left : Option (Grid 12) := box27686_31_gram1897_leftRows.map Grid.ofRows
theorem box27686_31_gram1897_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1896_left 0 0 1 10 (97653386698533) false = box27686_31_gram1897_left := by decide +kernel

def box27686_31_gram1897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1896_left 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram1897_right : Option (Grid 12) := box27686_31_gram1897_rightRows.map Grid.ofRows
theorem box27686_31_gram1897_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1896_left 0 0 1 10 (97653386698533) true = box27686_31_gram1897_right := by decide +kernel

theorem box27686_31_gram1898_run : box27686_31_gram1897_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1897_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1897_left

def box27686_31_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1897_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1898_left : Option (Grid 12) := box27686_31_gram1898_leftRows.map Grid.ofRows
theorem box27686_31_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1897_left 0 0 1 7 (-52174701016383) false = box27686_31_gram1898_left := by decide +kernel

def box27686_31_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1897_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1898_right : Option (Grid 12) := box27686_31_gram1898_rightRows.map Grid.ofRows
theorem box27686_31_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1897_left 0 0 1 7 (-52174701016383) true = box27686_31_gram1898_right := by decide +kernel

theorem box27686_31_gram1902_run : box27686_31_gram1898_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1898_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1898_right

def box27686_31_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1898_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram1902_left : Option (Grid 12) := box27686_31_gram1902_leftRows.map Grid.ofRows
theorem box27686_31_gram1902_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1898_right 0 0 3 7 (80818572367608) false = box27686_31_gram1902_left := by decide +kernel

def box27686_31_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1898_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram1902_right : Option (Grid 12) := box27686_31_gram1902_rightRows.map Grid.ofRows
theorem box27686_31_gram1902_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1898_right 0 0 3 7 (80818572367608) true = box27686_31_gram1902_right := by decide +kernel

def box27686_31_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1902_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram1903_run0 : Option (Grid 12) := box27686_31_gram1903_run0Rows.map Grid.ofRows
theorem box27686_31_gram1903_run0_eq : (box27686_31_gram1902_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram1903_run0 := by decide +kernel

theorem box27686_31_gram1903_run : box27686_31_gram1902_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram1903_run0 :=
  box27686_31_gram1903_run0_eq

def box27686_31_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1903_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram1903_left : Option (Grid 12) := box27686_31_gram1903_leftRows.map Grid.ofRows
theorem box27686_31_gram1903_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1903_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1903_left := by decide +kernel

def box27686_31_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1903_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram1903_right : Option (Grid 12) := box27686_31_gram1903_rightRows.map Grid.ofRows
theorem box27686_31_gram1903_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1903_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1903_right := by decide +kernel

def box27686_31_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1902_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram1946_run0 : Option (Grid 12) := box27686_31_gram1946_run0Rows.map Grid.ofRows
theorem box27686_31_gram1946_run0_eq : (box27686_31_gram1902_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram1946_run0 := by decide +kernel

theorem box27686_31_gram1946_run : box27686_31_gram1902_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram1946_run0 :=
  box27686_31_gram1946_run0_eq

def box27686_31_gram1946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1946_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram1946_left : Option (Grid 12) := box27686_31_gram1946_leftRows.map Grid.ofRows
theorem box27686_31_gram1946_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1946_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1946_left := by decide +kernel

def box27686_31_gram1946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1946_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram1946_right : Option (Grid 12) := box27686_31_gram1946_rightRows.map Grid.ofRows
theorem box27686_31_gram1946_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1946_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1946_right := by decide +kernel

theorem box27686_31_gram1966_run : box27686_31_gram1946_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1946_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1946_right

def box27686_31_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1946_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram1966_left : Option (Grid 12) := box27686_31_gram1966_leftRows.map Grid.ofRows
theorem box27686_31_gram1966_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1946_right 0 0 1 7 (-41300402572187) false = box27686_31_gram1966_left := by decide +kernel

def box27686_31_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1946_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram1966_right : Option (Grid 12) := box27686_31_gram1966_rightRows.map Grid.ofRows
theorem box27686_31_gram1966_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1946_right 0 0 1 7 (-41300402572187) true = box27686_31_gram1966_right := by decide +kernel

theorem box27686_31_gram1991_run : box27686_31_gram1897_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1897_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1897_right

def box27686_31_gram1991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1897_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram1991_left : Option (Grid 12) := box27686_31_gram1991_leftRows.map Grid.ofRows
theorem box27686_31_gram1991_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1897_right 0 0 1 7 (-52174701016383) false = box27686_31_gram1991_left := by decide +kernel

def box27686_31_gram1991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1897_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram1991_right : Option (Grid 12) := box27686_31_gram1991_rightRows.map Grid.ofRows
theorem box27686_31_gram1991_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1897_right 0 0 1 7 (-52174701016383) true = box27686_31_gram1991_right := by decide +kernel

def box27686_31_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1991_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_31_gram1992_run0 : Option (Grid 12) := box27686_31_gram1992_run0Rows.map Grid.ofRows
theorem box27686_31_gram1992_run0_eq : (box27686_31_gram1991_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram1992_run0 := by decide +kernel

theorem box27686_31_gram1992_run : box27686_31_gram1991_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram1992_run0 :=
  box27686_31_gram1992_run0_eq

def box27686_31_gram1992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1992_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram1992_left : Option (Grid 12) := box27686_31_gram1992_leftRows.map Grid.ofRows
theorem box27686_31_gram1992_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1992_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1992_left := by decide +kernel

def box27686_31_gram1992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1992_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram1992_right : Option (Grid 12) := box27686_31_gram1992_rightRows.map Grid.ofRows
theorem box27686_31_gram1992_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1992_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1992_right := by decide +kernel

theorem box27686_31_gram2033_run : box27686_31_gram1991_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1991_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1991_right

def box27686_31_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1991_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram2033_left : Option (Grid 12) := box27686_31_gram2033_leftRows.map Grid.ofRows
theorem box27686_31_gram2033_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1991_right 0 0 3 7 (80818572367608) false = box27686_31_gram2033_left := by decide +kernel

def box27686_31_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1991_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram2033_right : Option (Grid 12) := box27686_31_gram2033_rightRows.map Grid.ofRows
theorem box27686_31_gram2033_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1991_right 0 0 3 7 (80818572367608) true = box27686_31_gram2033_right := by decide +kernel

theorem box27686_31_gram2034_run : box27686_31_gram2033_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2033_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2033_left

def box27686_31_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2033_left 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram2034_left : Option (Grid 12) := box27686_31_gram2034_leftRows.map Grid.ofRows
theorem box27686_31_gram2034_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2033_left 0 0 1 10 (108857933793623) false = box27686_31_gram2034_left := by decide +kernel

def box27686_31_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2033_left 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram2034_right : Option (Grid 12) := box27686_31_gram2034_rightRows.map Grid.ofRows
theorem box27686_31_gram2034_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2033_left 0 0 1 10 (108857933793623) true = box27686_31_gram2034_right := by decide +kernel

theorem box27686_31_gram2071_run : box27686_31_gram2033_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2033_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2033_right

def box27686_31_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2033_right 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram2071_left : Option (Grid 12) := box27686_31_gram2071_leftRows.map Grid.ofRows
theorem box27686_31_gram2071_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2033_right 0 0 1 10 (108857933793623) false = box27686_31_gram2071_left := by decide +kernel

def box27686_31_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2033_right 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram2071_right : Option (Grid 12) := box27686_31_gram2071_rightRows.map Grid.ofRows
theorem box27686_31_gram2071_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2033_right 0 0 1 10 (108857933793623) true = box27686_31_gram2071_right := by decide +kernel

theorem box27686_31_gram2104_run : box27686_31_gram1896_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1896_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1896_right

def box27686_31_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1896_right 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram2104_left : Option (Grid 12) := box27686_31_gram2104_leftRows.map Grid.ofRows
theorem box27686_31_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1896_right 0 0 1 10 (97653386698533) false = box27686_31_gram2104_left := by decide +kernel

def box27686_31_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1896_right 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram2104_right : Option (Grid 12) := box27686_31_gram2104_rightRows.map Grid.ofRows
theorem box27686_31_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1896_right 0 0 1 10 (97653386698533) true = box27686_31_gram2104_right := by decide +kernel

theorem box27686_31_gram2105_run : box27686_31_gram2104_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2104_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2104_left

def box27686_31_gram2105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2104_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2105_left : Option (Grid 12) := box27686_31_gram2105_leftRows.map Grid.ofRows
theorem box27686_31_gram2105_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2104_left 0 0 1 7 (-52174701016383) false = box27686_31_gram2105_left := by decide +kernel

def box27686_31_gram2105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2104_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2105_right : Option (Grid 12) := box27686_31_gram2105_rightRows.map Grid.ofRows
theorem box27686_31_gram2105_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2104_left 0 0 1 7 (-52174701016383) true = box27686_31_gram2105_right := by decide +kernel

theorem box27686_31_gram2113_run : box27686_31_gram2105_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2105_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2105_right

def box27686_31_gram2113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2105_right 0 0 3 7 (104251351509759) false).map Grid.toRows)
def box27686_31_gram2113_left : Option (Grid 12) := box27686_31_gram2113_leftRows.map Grid.ofRows
theorem box27686_31_gram2113_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2105_right 0 0 3 7 (104251351509759) false = box27686_31_gram2113_left := by decide +kernel

def box27686_31_gram2113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2105_right 0 0 3 7 (104251351509759) true).map Grid.toRows)
def box27686_31_gram2113_right : Option (Grid 12) := box27686_31_gram2113_rightRows.map Grid.ofRows
theorem box27686_31_gram2113_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2105_right 0 0 3 7 (104251351509759) true = box27686_31_gram2113_right := by decide +kernel

theorem box27686_31_gram2114_run : box27686_31_gram2113_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2113_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2113_left

def box27686_31_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2113_left 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram2114_left : Option (Grid 12) := box27686_31_gram2114_leftRows.map Grid.ofRows
theorem box27686_31_gram2114_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2113_left 0 0 1 10 (86448839603442) false = box27686_31_gram2114_left := by decide +kernel

def box27686_31_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2113_left 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram2114_right : Option (Grid 12) := box27686_31_gram2114_rightRows.map Grid.ofRows
theorem box27686_31_gram2114_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2113_left 0 0 1 10 (86448839603442) true = box27686_31_gram2114_right := by decide +kernel

theorem box27686_31_gram2115_run : box27686_31_gram2114_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2114_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2114_left

def box27686_31_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2114_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram2115_left : Option (Grid 12) := box27686_31_gram2115_leftRows.map Grid.ofRows
theorem box27686_31_gram2115_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2114_left 0 0 1 7 (-41300402572187) false = box27686_31_gram2115_left := by decide +kernel

def box27686_31_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2114_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram2115_right : Option (Grid 12) := box27686_31_gram2115_rightRows.map Grid.ofRows
theorem box27686_31_gram2115_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2114_left 0 0 1 7 (-41300402572187) true = box27686_31_gram2115_right := by decide +kernel

theorem box27686_31_gram2134_run : box27686_31_gram2114_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2114_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2114_right

def box27686_31_gram2134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2114_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram2134_left : Option (Grid 12) := box27686_31_gram2134_leftRows.map Grid.ofRows
theorem box27686_31_gram2134_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2114_right 0 0 1 7 (-41300402572187) false = box27686_31_gram2134_left := by decide +kernel

def box27686_31_gram2134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2114_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram2134_right : Option (Grid 12) := box27686_31_gram2134_rightRows.map Grid.ofRows
theorem box27686_31_gram2134_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2114_right 0 0 1 7 (-41300402572187) true = box27686_31_gram2134_right := by decide +kernel

def box27686_31_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2113_right.bind (run row27686Orientation.signs 4 0x4031437132717031))).map Grid.toRows)
def box27686_31_gram2163_run0 : Option (Grid 12) := box27686_31_gram2163_run0Rows.map Grid.ofRows
theorem box27686_31_gram2163_run0_eq : (box27686_31_gram2113_right.bind (run row27686Orientation.signs 4 0x4031437132717031)) = box27686_31_gram2163_run0 := by decide +kernel

theorem box27686_31_gram2163_run : box27686_31_gram2113_right.bind (run row27686Orientation.signs 4 0x4031437132717031) = box27686_31_gram2163_run0 :=
  box27686_31_gram2163_run0_eq

def box27686_31_gram2163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2163_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
def box27686_31_gram2163_left : Option (Grid 12) := box27686_31_gram2163_leftRows.map Grid.ofRows
theorem box27686_31_gram2163_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2163_run0 0 0 1 10 (86448839603442) false = box27686_31_gram2163_left := by decide +kernel

def box27686_31_gram2163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2163_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
def box27686_31_gram2163_right : Option (Grid 12) := box27686_31_gram2163_rightRows.map Grid.ofRows
theorem box27686_31_gram2163_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2163_run0 0 0 1 10 (86448839603442) true = box27686_31_gram2163_right := by decide +kernel

def box27686_31_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2163_right.bind (run row27686Orientation.signs 3 0x9273a273a371))).map Grid.toRows)
def box27686_31_gram2177_run0 : Option (Grid 12) := box27686_31_gram2177_run0Rows.map Grid.ofRows
theorem box27686_31_gram2177_run0_eq : (box27686_31_gram2163_right.bind (run row27686Orientation.signs 3 0x9273a273a371)) = box27686_31_gram2177_run0 := by decide +kernel

theorem box27686_31_gram2177_run : box27686_31_gram2163_right.bind (run row27686Orientation.signs 3 0x9273a273a371) = box27686_31_gram2177_run0 :=
  box27686_31_gram2177_run0_eq

def box27686_31_gram2177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2177_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram2177_left : Option (Grid 12) := box27686_31_gram2177_leftRows.map Grid.ofRows
theorem box27686_31_gram2177_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2177_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2177_left := by decide +kernel

def box27686_31_gram2177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2177_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram2177_right : Option (Grid 12) := box27686_31_gram2177_rightRows.map Grid.ofRows
theorem box27686_31_gram2177_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2177_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2177_right := by decide +kernel

theorem box27686_31_gram2202_run : box27686_31_gram2104_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2104_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2104_right

def box27686_31_gram2202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2104_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2202_left : Option (Grid 12) := box27686_31_gram2202_leftRows.map Grid.ofRows
theorem box27686_31_gram2202_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2104_right 0 0 1 7 (-52174701016383) false = box27686_31_gram2202_left := by decide +kernel

def box27686_31_gram2202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2104_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2202_right : Option (Grid 12) := box27686_31_gram2202_rightRows.map Grid.ofRows
theorem box27686_31_gram2202_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2104_right 0 0 1 7 (-52174701016383) true = box27686_31_gram2202_right := by decide +kernel

def box27686_31_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2202_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031))).map Grid.toRows)
def box27686_31_gram2203_run0 : Option (Grid 12) := box27686_31_gram2203_run0Rows.map Grid.ofRows
theorem box27686_31_gram2203_run0_eq : (box27686_31_gram2202_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031)) = box27686_31_gram2203_run0 := by decide +kernel

theorem box27686_31_gram2203_run : box27686_31_gram2202_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031) = box27686_31_gram2203_run0 :=
  box27686_31_gram2203_run0_eq

def box27686_31_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2203_run0 0 0 3 7 (104251351509759) false).map Grid.toRows)
def box27686_31_gram2203_left : Option (Grid 12) := box27686_31_gram2203_leftRows.map Grid.ofRows
theorem box27686_31_gram2203_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2203_run0 0 0 3 7 (104251351509759) false = box27686_31_gram2203_left := by decide +kernel

def box27686_31_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2203_run0 0 0 3 7 (104251351509759) true).map Grid.toRows)
def box27686_31_gram2203_right : Option (Grid 12) := box27686_31_gram2203_rightRows.map Grid.ofRows
theorem box27686_31_gram2203_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2203_run0 0 0 3 7 (104251351509759) true = box27686_31_gram2203_right := by decide +kernel

theorem box27686_31_gram2236_run : box27686_31_gram2202_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2202_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2202_right

def box27686_31_gram2236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2202_right 0 0 3 7 (104251351509759) false).map Grid.toRows)
def box27686_31_gram2236_left : Option (Grid 12) := box27686_31_gram2236_leftRows.map Grid.ofRows
theorem box27686_31_gram2236_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2202_right 0 0 3 7 (104251351509759) false = box27686_31_gram2236_left := by decide +kernel

def box27686_31_gram2236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2202_right 0 0 3 7 (104251351509759) true).map Grid.toRows)
def box27686_31_gram2236_right : Option (Grid 12) := box27686_31_gram2236_rightRows.map Grid.ofRows
theorem box27686_31_gram2236_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2202_right 0 0 3 7 (104251351509759) true = box27686_31_gram2236_right := by decide +kernel

theorem box27686_31_gram2237_run : box27686_31_gram2236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2236_left

def box27686_31_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2236_left 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram2237_left : Option (Grid 12) := box27686_31_gram2237_leftRows.map Grid.ofRows
theorem box27686_31_gram2237_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2236_left 0 0 1 10 (108857933793623) false = box27686_31_gram2237_left := by decide +kernel

def box27686_31_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2236_left 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram2237_right : Option (Grid 12) := box27686_31_gram2237_rightRows.map Grid.ofRows
theorem box27686_31_gram2237_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2236_left 0 0 1 10 (108857933793623) true = box27686_31_gram2237_right := by decide +kernel

def box27686_31_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2236_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_31_gram2282_run0 : Option (Grid 12) := box27686_31_gram2282_run0Rows.map Grid.ofRows
theorem box27686_31_gram2282_run0_eq : (box27686_31_gram2236_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_31_gram2282_run0 := by decide +kernel

theorem box27686_31_gram2282_run : box27686_31_gram2236_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_31_gram2282_run0 :=
  box27686_31_gram2282_run0_eq

def box27686_31_gram2282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2282_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
def box27686_31_gram2282_left : Option (Grid 12) := box27686_31_gram2282_leftRows.map Grid.ofRows
theorem box27686_31_gram2282_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2282_run0 0 0 1 10 (108857933793623) false = box27686_31_gram2282_left := by decide +kernel

def box27686_31_gram2282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2282_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
def box27686_31_gram2282_right : Option (Grid 12) := box27686_31_gram2282_rightRows.map Grid.ofRows
theorem box27686_31_gram2282_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2282_run0 0 0 1 10 (108857933793623) true = box27686_31_gram2282_right := by decide +kernel

theorem box27686_31_gram2315_run : box27686_31_gram1219_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1219_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1219_right

def box27686_31_gram2315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1219_right 0 0 1 7 (-117420491681559) false).map Grid.toRows)
def box27686_31_gram2315_left : Option (Grid 12) := box27686_31_gram2315_leftRows.map Grid.ofRows
theorem box27686_31_gram2315_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1219_right 0 0 1 7 (-117420491681559) false = box27686_31_gram2315_left := by decide +kernel

def box27686_31_gram2315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1219_right 0 0 1 7 (-117420491681559) true).map Grid.toRows)
def box27686_31_gram2315_right : Option (Grid 12) := box27686_31_gram2315_rightRows.map Grid.ofRows
theorem box27686_31_gram2315_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1219_right 0 0 1 7 (-117420491681559) true = box27686_31_gram2315_right := by decide +kernel

theorem box27686_31_gram2341_run : box27686_31_gram2315_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2315_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2315_right

def box27686_31_gram2341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2315_right 0 0 3 7 (69102182796533) false).map Grid.toRows)
def box27686_31_gram2341_left : Option (Grid 12) := box27686_31_gram2341_leftRows.map Grid.ofRows
theorem box27686_31_gram2341_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2315_right 0 0 3 7 (69102182796533) false = box27686_31_gram2341_left := by decide +kernel

def box27686_31_gram2341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2315_right 0 0 3 7 (69102182796533) true).map Grid.toRows)
def box27686_31_gram2341_right : Option (Grid 12) := box27686_31_gram2341_rightRows.map Grid.ofRows
theorem box27686_31_gram2341_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2315_right 0 0 3 7 (69102182796533) true = box27686_31_gram2341_right := by decide +kernel

theorem box27686_31_gram2342_run : box27686_31_gram2341_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2341_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2341_left

def box27686_31_gram2342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2341_left 0 0 1 10 (164880669269076) false).map Grid.toRows)
def box27686_31_gram2342_left : Option (Grid 12) := box27686_31_gram2342_leftRows.map Grid.ofRows
theorem box27686_31_gram2342_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2341_left 0 0 1 10 (164880669269076) false = box27686_31_gram2342_left := by decide +kernel

def box27686_31_gram2342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2341_left 0 0 1 10 (164880669269076) true).map Grid.toRows)
def box27686_31_gram2342_right : Option (Grid 12) := box27686_31_gram2342_rightRows.map Grid.ofRows
theorem box27686_31_gram2342_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2341_left 0 0 1 10 (164880669269076) true = box27686_31_gram2342_right := by decide +kernel

theorem box27686_31_gram2343_run : box27686_31_gram2342_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2342_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2342_left

def box27686_31_gram2343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2342_left 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram2343_left : Option (Grid 12) := box27686_31_gram2343_leftRows.map Grid.ofRows
theorem box27686_31_gram2343_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2342_left 0 0 1 7 (-73923297904775) false = box27686_31_gram2343_left := by decide +kernel

def box27686_31_gram2343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2342_left 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram2343_right : Option (Grid 12) := box27686_31_gram2343_rightRows.map Grid.ofRows
theorem box27686_31_gram2343_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2342_left 0 0 1 7 (-73923297904775) true = box27686_31_gram2343_right := by decide +kernel

theorem box27686_31_gram2344_run : box27686_31_gram2343_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2343_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2343_left

def box27686_31_gram2344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2343_left 0 0 3 7 (45669403654382) false).map Grid.toRows)
def box27686_31_gram2344_left : Option (Grid 12) := box27686_31_gram2344_leftRows.map Grid.ofRows
theorem box27686_31_gram2344_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2343_left 0 0 3 7 (45669403654382) false = box27686_31_gram2344_left := by decide +kernel

def box27686_31_gram2344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2343_left 0 0 3 7 (45669403654382) true).map Grid.toRows)
def box27686_31_gram2344_right : Option (Grid 12) := box27686_31_gram2344_rightRows.map Grid.ofRows
theorem box27686_31_gram2344_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2343_left 0 0 3 7 (45669403654382) true = box27686_31_gram2344_right := by decide +kernel

theorem box27686_31_gram2345_run : box27686_31_gram2344_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2344_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2344_left

def box27686_31_gram2345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2344_left 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram2345_left : Option (Grid 12) := box27686_31_gram2345_leftRows.map Grid.ofRows
theorem box27686_31_gram2345_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2344_left 0 0 1 10 (142471575078895) false = box27686_31_gram2345_left := by decide +kernel

def box27686_31_gram2345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2344_left 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram2345_right : Option (Grid 12) := box27686_31_gram2345_rightRows.map Grid.ofRows
theorem box27686_31_gram2345_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2344_left 0 0 1 10 (142471575078895) true = box27686_31_gram2345_right := by decide +kernel

def box27686_31_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2345_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_31_gram2346_run0 : Option (Grid 12) := box27686_31_gram2346_run0Rows.map Grid.ofRows
theorem box27686_31_gram2346_run0_eq : (box27686_31_gram2345_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_31_gram2346_run0 := by decide +kernel

theorem box27686_31_gram2346_run : box27686_31_gram2345_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_31_gram2346_run0 :=
  box27686_31_gram2346_run0_eq

def box27686_31_gram2346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2346_run0 0 0 1 7 (-95671894793167) false).map Grid.toRows)
def box27686_31_gram2346_left : Option (Grid 12) := box27686_31_gram2346_leftRows.map Grid.ofRows
theorem box27686_31_gram2346_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2346_run0 0 0 1 7 (-95671894793167) false = box27686_31_gram2346_left := by decide +kernel

def box27686_31_gram2346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2346_run0 0 0 1 7 (-95671894793167) true).map Grid.toRows)
def box27686_31_gram2346_right : Option (Grid 12) := box27686_31_gram2346_rightRows.map Grid.ofRows
theorem box27686_31_gram2346_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2346_run0 0 0 1 7 (-95671894793167) true = box27686_31_gram2346_right := by decide +kernel

def box27686_31_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2346_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
def box27686_31_gram2364_run0 : Option (Grid 12) := box27686_31_gram2364_run0Rows.map Grid.ofRows
theorem box27686_31_gram2364_run0_eq : (box27686_31_gram2346_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_31_gram2364_run0 := by decide +kernel

theorem box27686_31_gram2364_run : box27686_31_gram2346_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_31_gram2364_run0 :=
  box27686_31_gram2364_run0_eq

def box27686_31_gram2364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2364_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2364_left : Option (Grid 12) := box27686_31_gram2364_leftRows.map Grid.ofRows
theorem box27686_31_gram2364_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2364_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2364_left := by decide +kernel

def box27686_31_gram2364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2364_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2364_right : Option (Grid 12) := box27686_31_gram2364_rightRows.map Grid.ofRows
theorem box27686_31_gram2364_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2364_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2364_right := by decide +kernel

def box27686_31_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2364_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_31_gram2365_run0 : Option (Grid 12) := box27686_31_gram2365_run0Rows.map Grid.ofRows
theorem box27686_31_gram2365_run0_eq : (box27686_31_gram2364_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram2365_run0 := by decide +kernel

theorem box27686_31_gram2365_run : box27686_31_gram2364_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram2365_run0 :=
  box27686_31_gram2365_run0_eq

def box27686_31_gram2365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2365_left : Option (Grid 12) := box27686_31_gram2365_leftRows.map Grid.ofRows
theorem box27686_31_gram2365_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2365_left := by decide +kernel

def box27686_31_gram2365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2365_right : Option (Grid 12) := box27686_31_gram2365_rightRows.map Grid.ofRows
theorem box27686_31_gram2365_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2365_right := by decide +kernel

def box27686_31_gram2388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2364_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_31_gram2388_run0 : Option (Grid 12) := box27686_31_gram2388_run0Rows.map Grid.ofRows
theorem box27686_31_gram2388_run0_eq : (box27686_31_gram2364_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram2388_run0 := by decide +kernel

theorem box27686_31_gram2388_run : box27686_31_gram2364_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram2388_run0 :=
  box27686_31_gram2388_run0_eq

def box27686_31_gram2388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2388_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2388_left : Option (Grid 12) := box27686_31_gram2388_leftRows.map Grid.ofRows
theorem box27686_31_gram2388_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2388_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2388_left := by decide +kernel

def box27686_31_gram2388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2388_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2388_right : Option (Grid 12) := box27686_31_gram2388_rightRows.map Grid.ofRows
theorem box27686_31_gram2388_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2388_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2388_right := by decide +kernel

def box27686_31_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2345_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931))).map Grid.toRows)
def box27686_31_gram2411_run0 : Option (Grid 12) := box27686_31_gram2411_run0Rows.map Grid.ofRows
theorem box27686_31_gram2411_run0_eq : (box27686_31_gram2345_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931)) = box27686_31_gram2411_run0 := by decide +kernel

theorem box27686_31_gram2411_run : box27686_31_gram2345_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931) = box27686_31_gram2411_run0 :=
  box27686_31_gram2411_run0_eq

def box27686_31_gram2411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2411_run0 0 0 1 7 (-95671894793167) false).map Grid.toRows)
def box27686_31_gram2411_left : Option (Grid 12) := box27686_31_gram2411_leftRows.map Grid.ofRows
theorem box27686_31_gram2411_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2411_run0 0 0 1 7 (-95671894793167) false = box27686_31_gram2411_left := by decide +kernel

def box27686_31_gram2411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2411_run0 0 0 1 7 (-95671894793167) true).map Grid.toRows)
def box27686_31_gram2411_right : Option (Grid 12) := box27686_31_gram2411_rightRows.map Grid.ofRows
theorem box27686_31_gram2411_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2411_run0 0 0 1 7 (-95671894793167) true = box27686_31_gram2411_right := by decide +kernel

def box27686_31_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2411_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031))).map Grid.toRows)
def box27686_31_gram2412_run0 : Option (Grid 12) := box27686_31_gram2412_run0Rows.map Grid.ofRows
theorem box27686_31_gram2412_run0_eq : (box27686_31_gram2411_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031)) = box27686_31_gram2412_run0 := by decide +kernel

theorem box27686_31_gram2412_run : box27686_31_gram2411_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031) = box27686_31_gram2412_run0 :=
  box27686_31_gram2412_run0_eq

def box27686_31_gram2412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2412_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2412_left : Option (Grid 12) := box27686_31_gram2412_leftRows.map Grid.ofRows
theorem box27686_31_gram2412_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2412_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2412_left := by decide +kernel

def box27686_31_gram2412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2412_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2412_right : Option (Grid 12) := box27686_31_gram2412_rightRows.map Grid.ofRows
theorem box27686_31_gram2412_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2412_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2412_right := by decide +kernel

def box27686_31_gram2449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2411_right.bind (run row27686Orientation.signs 5 0x92309541327054a17031))).map Grid.toRows)
def box27686_31_gram2449_run0 : Option (Grid 12) := box27686_31_gram2449_run0Rows.map Grid.ofRows
theorem box27686_31_gram2449_run0_eq : (box27686_31_gram2411_right.bind (run row27686Orientation.signs 5 0x92309541327054a17031)) = box27686_31_gram2449_run0 := by decide +kernel

theorem box27686_31_gram2449_run : box27686_31_gram2411_right.bind (run row27686Orientation.signs 5 0x92309541327054a17031) = box27686_31_gram2449_run0 :=
  box27686_31_gram2449_run0_eq

def box27686_31_gram2449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2449_left : Option (Grid 12) := box27686_31_gram2449_leftRows.map Grid.ofRows
theorem box27686_31_gram2449_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2449_left := by decide +kernel

def box27686_31_gram2449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2449_right : Option (Grid 12) := box27686_31_gram2449_rightRows.map Grid.ofRows
theorem box27686_31_gram2449_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2449_right := by decide +kernel

theorem box27686_31_gram2450_run : box27686_31_gram2449_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2449_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2449_left

def box27686_31_gram2450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_left 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2450_left : Option (Grid 12) := box27686_31_gram2450_leftRows.map Grid.ofRows
theorem box27686_31_gram2450_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_left 0 0 1 10 (153676122173985) false = box27686_31_gram2450_left := by decide +kernel

def box27686_31_gram2450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_left 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2450_right : Option (Grid 12) := box27686_31_gram2450_rightRows.map Grid.ofRows
theorem box27686_31_gram2450_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_left 0 0 1 10 (153676122173985) true = box27686_31_gram2450_right := by decide +kernel

theorem box27686_31_gram2467_run : box27686_31_gram2449_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2449_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2449_right

def box27686_31_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_right 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2467_left : Option (Grid 12) := box27686_31_gram2467_leftRows.map Grid.ofRows
theorem box27686_31_gram2467_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_right 0 0 1 10 (153676122173985) false = box27686_31_gram2467_left := by decide +kernel

def box27686_31_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2449_right 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2467_right : Option (Grid 12) := box27686_31_gram2467_rightRows.map Grid.ofRows
theorem box27686_31_gram2467_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2449_right 0 0 1 10 (153676122173985) true = box27686_31_gram2467_right := by decide +kernel

theorem box27686_31_gram2490_run : box27686_31_gram2344_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2344_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2344_right

def box27686_31_gram2490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2344_right 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram2490_left : Option (Grid 12) := box27686_31_gram2490_leftRows.map Grid.ofRows
theorem box27686_31_gram2490_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2344_right 0 0 1 10 (142471575078895) false = box27686_31_gram2490_left := by decide +kernel

def box27686_31_gram2490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2344_right 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram2490_right : Option (Grid 12) := box27686_31_gram2490_rightRows.map Grid.ofRows
theorem box27686_31_gram2490_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2344_right 0 0 1 10 (142471575078895) true = box27686_31_gram2490_right := by decide +kernel

def box27686_31_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2490_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_31_gram2491_run0 : Option (Grid 12) := box27686_31_gram2491_run0Rows.map Grid.ofRows
theorem box27686_31_gram2491_run0_eq : (box27686_31_gram2490_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_31_gram2491_run0 := by decide +kernel

theorem box27686_31_gram2491_run : box27686_31_gram2490_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_31_gram2491_run0 :=
  box27686_31_gram2491_run0_eq

def box27686_31_gram2491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2491_run0 0 0 1 7 (-95671894793167) false).map Grid.toRows)
def box27686_31_gram2491_left : Option (Grid 12) := box27686_31_gram2491_leftRows.map Grid.ofRows
theorem box27686_31_gram2491_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2491_run0 0 0 1 7 (-95671894793167) false = box27686_31_gram2491_left := by decide +kernel

def box27686_31_gram2491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2491_run0 0 0 1 7 (-95671894793167) true).map Grid.toRows)
def box27686_31_gram2491_right : Option (Grid 12) := box27686_31_gram2491_rightRows.map Grid.ofRows
theorem box27686_31_gram2491_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2491_run0 0 0 1 7 (-95671894793167) true = box27686_31_gram2491_right := by decide +kernel

def box27686_31_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2491_right.bind (run row27686Orientation.signs 2 0x954175a1))).map Grid.toRows)
def box27686_31_gram2509_run0 : Option (Grid 12) := box27686_31_gram2509_run0Rows.map Grid.ofRows
theorem box27686_31_gram2509_run0_eq : (box27686_31_gram2491_right.bind (run row27686Orientation.signs 2 0x954175a1)) = box27686_31_gram2509_run0 := by decide +kernel

theorem box27686_31_gram2509_run : box27686_31_gram2491_right.bind (run row27686Orientation.signs 2 0x954175a1) = box27686_31_gram2509_run0 :=
  box27686_31_gram2509_run0_eq

def box27686_31_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2509_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram2509_left : Option (Grid 12) := box27686_31_gram2509_leftRows.map Grid.ofRows
theorem box27686_31_gram2509_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2509_run0 0 0 3 7 (57385793225457) false = box27686_31_gram2509_left := by decide +kernel

def box27686_31_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2509_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram2509_right : Option (Grid 12) := box27686_31_gram2509_rightRows.map Grid.ofRows
theorem box27686_31_gram2509_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2509_run0 0 0 3 7 (57385793225457) true = box27686_31_gram2509_right := by decide +kernel

def box27686_31_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2509_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram2510_run0 : Option (Grid 12) := box27686_31_gram2510_run0Rows.map Grid.ofRows
theorem box27686_31_gram2510_run0_eq : (box27686_31_gram2509_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram2510_run0 := by decide +kernel

theorem box27686_31_gram2510_run : box27686_31_gram2509_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram2510_run0 :=
  box27686_31_gram2510_run0_eq

def box27686_31_gram2510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2510_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2510_left : Option (Grid 12) := box27686_31_gram2510_leftRows.map Grid.ofRows
theorem box27686_31_gram2510_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2510_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2510_left := by decide +kernel

def box27686_31_gram2510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2510_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2510_right : Option (Grid 12) := box27686_31_gram2510_rightRows.map Grid.ofRows
theorem box27686_31_gram2510_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2510_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2510_right := by decide +kernel

def box27686_31_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2509_right.bind (run row27686Orientation.signs 3 0x507397317031))).map Grid.toRows)
def box27686_31_gram2533_run0 : Option (Grid 12) := box27686_31_gram2533_run0Rows.map Grid.ofRows
theorem box27686_31_gram2533_run0_eq : (box27686_31_gram2509_right.bind (run row27686Orientation.signs 3 0x507397317031)) = box27686_31_gram2533_run0 := by decide +kernel

theorem box27686_31_gram2533_run : box27686_31_gram2509_right.bind (run row27686Orientation.signs 3 0x507397317031) = box27686_31_gram2533_run0 :=
  box27686_31_gram2533_run0_eq

def box27686_31_gram2533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2533_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2533_left : Option (Grid 12) := box27686_31_gram2533_leftRows.map Grid.ofRows
theorem box27686_31_gram2533_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2533_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2533_left := by decide +kernel

def box27686_31_gram2533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2533_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2533_right : Option (Grid 12) := box27686_31_gram2533_rightRows.map Grid.ofRows
theorem box27686_31_gram2533_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2533_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2533_right := by decide +kernel

theorem box27686_31_gram2554_run : box27686_31_gram2490_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2490_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2490_right

def box27686_31_gram2554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2490_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
def box27686_31_gram2554_left : Option (Grid 12) := box27686_31_gram2554_leftRows.map Grid.ofRows
theorem box27686_31_gram2554_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2490_right 0 0 1 7 (-95671894793167) false = box27686_31_gram2554_left := by decide +kernel

def box27686_31_gram2554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2490_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
def box27686_31_gram2554_right : Option (Grid 12) := box27686_31_gram2554_rightRows.map Grid.ofRows
theorem box27686_31_gram2554_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2490_right 0 0 1 7 (-95671894793167) true = box27686_31_gram2554_right := by decide +kernel

def box27686_31_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2554_right.bind (run row27686Orientation.signs 2 0x954154a1))).map Grid.toRows)
def box27686_31_gram2566_run0 : Option (Grid 12) := box27686_31_gram2566_run0Rows.map Grid.ofRows
theorem box27686_31_gram2566_run0_eq : (box27686_31_gram2554_right.bind (run row27686Orientation.signs 2 0x954154a1)) = box27686_31_gram2566_run0 := by decide +kernel

theorem box27686_31_gram2566_run : box27686_31_gram2554_right.bind (run row27686Orientation.signs 2 0x954154a1) = box27686_31_gram2566_run0 :=
  box27686_31_gram2566_run0_eq

def box27686_31_gram2566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2566_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram2566_left : Option (Grid 12) := box27686_31_gram2566_leftRows.map Grid.ofRows
theorem box27686_31_gram2566_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2566_run0 0 0 3 7 (57385793225457) false = box27686_31_gram2566_left := by decide +kernel

def box27686_31_gram2566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2566_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram2566_right : Option (Grid 12) := box27686_31_gram2566_rightRows.map Grid.ofRows
theorem box27686_31_gram2566_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2566_run0 0 0 3 7 (57385793225457) true = box27686_31_gram2566_right := by decide +kernel

def box27686_31_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2566_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram2567_run0 : Option (Grid 12) := box27686_31_gram2567_run0Rows.map Grid.ofRows
theorem box27686_31_gram2567_run0_eq : (box27686_31_gram2566_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram2567_run0 := by decide +kernel

theorem box27686_31_gram2567_run : box27686_31_gram2566_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram2567_run0 :=
  box27686_31_gram2567_run0_eq

def box27686_31_gram2567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2567_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2567_left : Option (Grid 12) := box27686_31_gram2567_leftRows.map Grid.ofRows
theorem box27686_31_gram2567_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2567_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2567_left := by decide +kernel

def box27686_31_gram2567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2567_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2567_right : Option (Grid 12) := box27686_31_gram2567_rightRows.map Grid.ofRows
theorem box27686_31_gram2567_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2567_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2567_right := by decide +kernel

theorem box27686_31_gram2613_run : box27686_31_gram2343_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2343_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2343_right

def box27686_31_gram2613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2343_right 0 0 3 7 (45669403654382) false).map Grid.toRows)
def box27686_31_gram2613_left : Option (Grid 12) := box27686_31_gram2613_leftRows.map Grid.ofRows
theorem box27686_31_gram2613_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2343_right 0 0 3 7 (45669403654382) false = box27686_31_gram2613_left := by decide +kernel

def box27686_31_gram2613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2343_right 0 0 3 7 (45669403654382) true).map Grid.toRows)
def box27686_31_gram2613_right : Option (Grid 12) := box27686_31_gram2613_rightRows.map Grid.ofRows
theorem box27686_31_gram2613_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2343_right 0 0 3 7 (45669403654382) true = box27686_31_gram2613_right := by decide +kernel

def box27686_31_gram2614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2613_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_31_gram2614_run0 : Option (Grid 12) := box27686_31_gram2614_run0Rows.map Grid.ofRows
theorem box27686_31_gram2614_run0_eq : (box27686_31_gram2613_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram2614_run0 := by decide +kernel

theorem box27686_31_gram2614_run : box27686_31_gram2613_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram2614_run0 :=
  box27686_31_gram2614_run0_eq

def box27686_31_gram2614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram2614_left : Option (Grid 12) := box27686_31_gram2614_leftRows.map Grid.ofRows
theorem box27686_31_gram2614_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_run0 0 0 1 10 (142471575078895) false = box27686_31_gram2614_left := by decide +kernel

def box27686_31_gram2614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram2614_right : Option (Grid 12) := box27686_31_gram2614_rightRows.map Grid.ofRows
theorem box27686_31_gram2614_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_run0 0 0 1 10 (142471575078895) true = box27686_31_gram2614_right := by decide +kernel

theorem box27686_31_gram2615_run : box27686_31_gram2614_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2614_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2614_left

def box27686_31_gram2615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2615_left : Option (Grid 12) := box27686_31_gram2615_leftRows.map Grid.ofRows
theorem box27686_31_gram2615_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_left 0 0 1 7 (-52174701016383) false = box27686_31_gram2615_left := by decide +kernel

def box27686_31_gram2615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2615_right : Option (Grid 12) := box27686_31_gram2615_rightRows.map Grid.ofRows
theorem box27686_31_gram2615_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_left 0 0 1 7 (-52174701016383) true = box27686_31_gram2615_right := by decide +kernel

def box27686_31_gram2616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2615_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371))).map Grid.toRows)
def box27686_31_gram2616_run0 : Option (Grid 12) := box27686_31_gram2616_run0Rows.map Grid.ofRows
theorem box27686_31_gram2616_run0_eq : (box27686_31_gram2615_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371)) = box27686_31_gram2616_run0 := by decide +kernel

theorem box27686_31_gram2616_run : box27686_31_gram2615_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371) = box27686_31_gram2616_run0 :=
  box27686_31_gram2616_run0_eq

def box27686_31_gram2616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2616_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2616_left : Option (Grid 12) := box27686_31_gram2616_leftRows.map Grid.ofRows
theorem box27686_31_gram2616_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2616_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2616_left := by decide +kernel

def box27686_31_gram2616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2616_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2616_right : Option (Grid 12) := box27686_31_gram2616_rightRows.map Grid.ofRows
theorem box27686_31_gram2616_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2616_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2616_right := by decide +kernel

def box27686_31_gram2617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2616_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_31_gram2617_run0 : Option (Grid 12) := box27686_31_gram2617_run0Rows.map Grid.ofRows
theorem box27686_31_gram2617_run0_eq : (box27686_31_gram2616_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_31_gram2617_run0 := by decide +kernel

theorem box27686_31_gram2617_run : box27686_31_gram2616_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_31_gram2617_run0 :=
  box27686_31_gram2617_run0_eq

def box27686_31_gram2617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2617_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2617_left : Option (Grid 12) := box27686_31_gram2617_leftRows.map Grid.ofRows
theorem box27686_31_gram2617_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2617_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2617_left := by decide +kernel

def box27686_31_gram2617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2617_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2617_right : Option (Grid 12) := box27686_31_gram2617_rightRows.map Grid.ofRows
theorem box27686_31_gram2617_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2617_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2617_right := by decide +kernel

def box27686_31_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2617_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_31_gram2629_run0 : Option (Grid 12) := box27686_31_gram2629_run0Rows.map Grid.ofRows
theorem box27686_31_gram2629_run0_eq : (box27686_31_gram2617_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram2629_run0 := by decide +kernel

theorem box27686_31_gram2629_run : box27686_31_gram2617_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram2629_run0 :=
  box27686_31_gram2629_run0_eq

def box27686_31_gram2629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2629_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
def box27686_31_gram2629_left : Option (Grid 12) := box27686_31_gram2629_leftRows.map Grid.ofRows
theorem box27686_31_gram2629_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2629_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram2629_left := by decide +kernel

def box27686_31_gram2629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2629_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
def box27686_31_gram2629_right : Option (Grid 12) := box27686_31_gram2629_rightRows.map Grid.ofRows
theorem box27686_31_gram2629_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2629_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram2629_right := by decide +kernel

def box27686_31_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2616_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_31_gram2648_run0 : Option (Grid 12) := box27686_31_gram2648_run0Rows.map Grid.ofRows
theorem box27686_31_gram2648_run0_eq : (box27686_31_gram2616_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_31_gram2648_run0 := by decide +kernel

theorem box27686_31_gram2648_run : box27686_31_gram2616_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_31_gram2648_run0 :=
  box27686_31_gram2648_run0_eq

def box27686_31_gram2648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2648_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2648_left : Option (Grid 12) := box27686_31_gram2648_leftRows.map Grid.ofRows
theorem box27686_31_gram2648_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2648_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2648_left := by decide +kernel

def box27686_31_gram2648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2648_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2648_right : Option (Grid 12) := box27686_31_gram2648_rightRows.map Grid.ofRows
theorem box27686_31_gram2648_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2648_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2648_right := by decide +kernel

theorem box27686_31_gram2656_run : box27686_31_gram2648_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2648_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2648_right

def box27686_31_gram2656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2648_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
def box27686_31_gram2656_left : Option (Grid 12) := box27686_31_gram2656_leftRows.map Grid.ofRows
theorem box27686_31_gram2656_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2648_right 0 0 1 7 (-63048999460579) false = box27686_31_gram2656_left := by decide +kernel

def box27686_31_gram2656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2648_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
def box27686_31_gram2656_right : Option (Grid 12) := box27686_31_gram2656_rightRows.map Grid.ofRows
theorem box27686_31_gram2656_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2648_right 0 0 1 7 (-63048999460579) true = box27686_31_gram2656_right := by decide +kernel

def box27686_31_gram2673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2615_right.bind (run row27686Orientation.signs 5 0x21733210923021302173))).map Grid.toRows)
def box27686_31_gram2673_run0 : Option (Grid 12) := box27686_31_gram2673_run0Rows.map Grid.ofRows
theorem box27686_31_gram2673_run0_eq : (box27686_31_gram2615_right.bind (run row27686Orientation.signs 5 0x21733210923021302173)) = box27686_31_gram2673_run0 := by decide +kernel

theorem box27686_31_gram2673_run : box27686_31_gram2615_right.bind (run row27686Orientation.signs 5 0x21733210923021302173) = box27686_31_gram2673_run0 :=
  box27686_31_gram2673_run0_eq

def box27686_31_gram2673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2673_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2673_left : Option (Grid 12) := box27686_31_gram2673_leftRows.map Grid.ofRows
theorem box27686_31_gram2673_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2673_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2673_left := by decide +kernel

def box27686_31_gram2673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2673_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2673_right : Option (Grid 12) := box27686_31_gram2673_rightRows.map Grid.ofRows
theorem box27686_31_gram2673_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2673_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2673_right := by decide +kernel

def box27686_31_gram2674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2673_left.bind (run row27686Orientation.signs 16 0xa6536352527375a353716320321075a32173765363726072a371703121303210))).map Grid.toRows)
def box27686_31_gram2674_run0 : Option (Grid 12) := box27686_31_gram2674_run0Rows.map Grid.ofRows
theorem box27686_31_gram2674_run0_eq : (box27686_31_gram2673_left.bind (run row27686Orientation.signs 16 0xa6536352527375a353716320321075a32173765363726072a371703121303210)) = box27686_31_gram2674_run0 := by decide +kernel

theorem box27686_31_gram2674_run : box27686_31_gram2673_left.bind (run row27686Orientation.signs 16 0xa6536352527375a353716320321075a32173765363726072a371703121303210) = box27686_31_gram2674_run0 :=
  box27686_31_gram2674_run0_eq

def box27686_31_gram2674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2674_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2674_left : Option (Grid 12) := box27686_31_gram2674_leftRows.map Grid.ofRows
theorem box27686_31_gram2674_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2674_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2674_left := by decide +kernel

def box27686_31_gram2674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2674_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2674_right : Option (Grid 12) := box27686_31_gram2674_rightRows.map Grid.ofRows
theorem box27686_31_gram2674_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2674_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2674_right := by decide +kernel

def box27686_31_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2673_right.bind (run row27686Orientation.signs 8 0x32102173213032102173637221303210))).map Grid.toRows)
def box27686_31_gram2709_run0 : Option (Grid 12) := box27686_31_gram2709_run0Rows.map Grid.ofRows
theorem box27686_31_gram2709_run0_eq : (box27686_31_gram2673_right.bind (run row27686Orientation.signs 8 0x32102173213032102173637221303210)) = box27686_31_gram2709_run0 := by decide +kernel

theorem box27686_31_gram2709_run : box27686_31_gram2673_right.bind (run row27686Orientation.signs 8 0x32102173213032102173637221303210) = box27686_31_gram2709_run0 :=
  box27686_31_gram2709_run0_eq

def box27686_31_gram2709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2709_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2709_left : Option (Grid 12) := box27686_31_gram2709_leftRows.map Grid.ofRows
theorem box27686_31_gram2709_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2709_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2709_left := by decide +kernel

def box27686_31_gram2709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2709_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2709_right : Option (Grid 12) := box27686_31_gram2709_rightRows.map Grid.ofRows
theorem box27686_31_gram2709_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2709_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2709_right := by decide +kernel

def box27686_31_gram2729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2709_right.bind (run row27686Orientation.signs 7 0x61a5a653635252737653537175a1))).map Grid.toRows)
def box27686_31_gram2729_run0 : Option (Grid 12) := box27686_31_gram2729_run0Rows.map Grid.ofRows
theorem box27686_31_gram2729_run0_eq : (box27686_31_gram2709_right.bind (run row27686Orientation.signs 7 0x61a5a653635252737653537175a1)) = box27686_31_gram2729_run0 := by decide +kernel

theorem box27686_31_gram2729_run : box27686_31_gram2709_right.bind (run row27686Orientation.signs 7 0x61a5a653635252737653537175a1) = box27686_31_gram2729_run0 :=
  box27686_31_gram2729_run0_eq

def box27686_31_gram2729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2729_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram2729_left : Option (Grid 12) := box27686_31_gram2729_leftRows.map Grid.ofRows
theorem box27686_31_gram2729_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2729_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2729_left := by decide +kernel

def box27686_31_gram2729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2729_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram2729_right : Option (Grid 12) := box27686_31_gram2729_rightRows.map Grid.ofRows
theorem box27686_31_gram2729_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2729_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2729_right := by decide +kernel

theorem box27686_31_gram2756_run : box27686_31_gram2614_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2614_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2614_right

def box27686_31_gram2756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2756_left : Option (Grid 12) := box27686_31_gram2756_leftRows.map Grid.ofRows
theorem box27686_31_gram2756_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_right 0 0 1 7 (-52174701016383) false = box27686_31_gram2756_left := by decide +kernel

def box27686_31_gram2756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2614_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2756_right : Option (Grid 12) := box27686_31_gram2756_rightRows.map Grid.ofRows
theorem box27686_31_gram2756_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2614_right 0 0 1 7 (-52174701016383) true = box27686_31_gram2756_right := by decide +kernel

def box27686_31_gram2757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2756_left.bind (run row27686Orientation.signs 4 0x92309541a4715471))).map Grid.toRows)
def box27686_31_gram2757_run0 : Option (Grid 12) := box27686_31_gram2757_run0Rows.map Grid.ofRows
theorem box27686_31_gram2757_run0_eq : (box27686_31_gram2756_left.bind (run row27686Orientation.signs 4 0x92309541a4715471)) = box27686_31_gram2757_run0 := by decide +kernel

theorem box27686_31_gram2757_run : box27686_31_gram2756_left.bind (run row27686Orientation.signs 4 0x92309541a4715471) = box27686_31_gram2757_run0 :=
  box27686_31_gram2757_run0_eq

def box27686_31_gram2757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2757_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
def box27686_31_gram2757_left : Option (Grid 12) := box27686_31_gram2757_leftRows.map Grid.ofRows
theorem box27686_31_gram2757_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2757_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2757_left := by decide +kernel

def box27686_31_gram2757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2757_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
def box27686_31_gram2757_right : Option (Grid 12) := box27686_31_gram2757_rightRows.map Grid.ofRows
theorem box27686_31_gram2757_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2757_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2757_right := by decide +kernel

def box27686_31_gram2767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2757_right.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
def box27686_31_gram2767_run0 : Option (Grid 12) := box27686_31_gram2767_run0Rows.map Grid.ofRows
theorem box27686_31_gram2767_run0_eq : (box27686_31_gram2757_right.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_31_gram2767_run0 := by decide +kernel

theorem box27686_31_gram2767_run : box27686_31_gram2757_right.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_31_gram2767_run0 :=
  box27686_31_gram2767_run0_eq

def box27686_31_gram2767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2767_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2767_left : Option (Grid 12) := box27686_31_gram2767_leftRows.map Grid.ofRows
theorem box27686_31_gram2767_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2767_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2767_left := by decide +kernel

def box27686_31_gram2767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2767_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2767_right : Option (Grid 12) := box27686_31_gram2767_rightRows.map Grid.ofRows
theorem box27686_31_gram2767_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2767_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2767_right := by decide +kernel

theorem box27686_31_gram2799_run : box27686_31_gram2613_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2613_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2613_right

def box27686_31_gram2799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2613_right 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram2799_left : Option (Grid 12) := box27686_31_gram2799_leftRows.map Grid.ofRows
theorem box27686_31_gram2799_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2613_right 0 0 1 10 (142471575078895) false = box27686_31_gram2799_left := by decide +kernel

def box27686_31_gram2799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2613_right 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram2799_right : Option (Grid 12) := box27686_31_gram2799_rightRows.map Grid.ofRows
theorem box27686_31_gram2799_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2613_right 0 0 1 10 (142471575078895) true = box27686_31_gram2799_right := by decide +kernel

theorem box27686_31_gram2800_run : box27686_31_gram2799_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2799_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2799_left

def box27686_31_gram2800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2799_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2800_left : Option (Grid 12) := box27686_31_gram2800_leftRows.map Grid.ofRows
theorem box27686_31_gram2800_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2799_left 0 0 1 7 (-52174701016383) false = box27686_31_gram2800_left := by decide +kernel

def box27686_31_gram2800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2799_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2800_right : Option (Grid 12) := box27686_31_gram2800_rightRows.map Grid.ofRows
theorem box27686_31_gram2800_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2799_left 0 0 1 7 (-52174701016383) true = box27686_31_gram2800_right := by decide +kernel

theorem box27686_31_gram2801_run : box27686_31_gram2800_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2800_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2800_left

def box27686_31_gram2801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2800_left 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram2801_left : Option (Grid 12) := box27686_31_gram2801_leftRows.map Grid.ofRows
theorem box27686_31_gram2801_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2800_left 0 0 3 7 (57385793225457) false = box27686_31_gram2801_left := by decide +kernel

def box27686_31_gram2801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2800_left 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram2801_right : Option (Grid 12) := box27686_31_gram2801_rightRows.map Grid.ofRows
theorem box27686_31_gram2801_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2800_left 0 0 3 7 (57385793225457) true = box27686_31_gram2801_right := by decide +kernel

theorem box27686_31_gram2802_run : box27686_31_gram2801_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2801_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2801_left

def box27686_31_gram2802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2801_left 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2802_left : Option (Grid 12) := box27686_31_gram2802_leftRows.map Grid.ofRows
theorem box27686_31_gram2802_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2801_left 0 0 1 10 (131267027983804) false = box27686_31_gram2802_left := by decide +kernel

def box27686_31_gram2802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2801_left 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2802_right : Option (Grid 12) := box27686_31_gram2802_rightRows.map Grid.ofRows
theorem box27686_31_gram2802_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2801_left 0 0 1 10 (131267027983804) true = box27686_31_gram2802_right := by decide +kernel

def box27686_31_gram2831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2801_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram2831_run0 : Option (Grid 12) := box27686_31_gram2831_run0Rows.map Grid.ofRows
theorem box27686_31_gram2831_run0_eq : (box27686_31_gram2801_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram2831_run0 := by decide +kernel

theorem box27686_31_gram2831_run : box27686_31_gram2801_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram2831_run0 :=
  box27686_31_gram2831_run0_eq

def box27686_31_gram2831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2831_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2831_left : Option (Grid 12) := box27686_31_gram2831_leftRows.map Grid.ofRows
theorem box27686_31_gram2831_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2831_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2831_left := by decide +kernel

def box27686_31_gram2831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2831_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2831_right : Option (Grid 12) := box27686_31_gram2831_rightRows.map Grid.ofRows
theorem box27686_31_gram2831_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2831_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2831_right := by decide +kernel

def box27686_31_gram2862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2800_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram2862_run0 : Option (Grid 12) := box27686_31_gram2862_run0Rows.map Grid.ofRows
theorem box27686_31_gram2862_run0_eq : (box27686_31_gram2800_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram2862_run0 := by decide +kernel

theorem box27686_31_gram2862_run : box27686_31_gram2800_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram2862_run0 :=
  box27686_31_gram2862_run0_eq

def box27686_31_gram2862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2862_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram2862_left : Option (Grid 12) := box27686_31_gram2862_leftRows.map Grid.ofRows
theorem box27686_31_gram2862_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2862_run0 0 0 3 7 (57385793225457) false = box27686_31_gram2862_left := by decide +kernel

def box27686_31_gram2862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2862_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram2862_right : Option (Grid 12) := box27686_31_gram2862_rightRows.map Grid.ofRows
theorem box27686_31_gram2862_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2862_run0 0 0 3 7 (57385793225457) true = box27686_31_gram2862_right := by decide +kernel

def box27686_31_gram2863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2862_left.bind (run row27686Orientation.signs 5 0x92302130321021733270))).map Grid.toRows)
def box27686_31_gram2863_run0 : Option (Grid 12) := box27686_31_gram2863_run0Rows.map Grid.ofRows
theorem box27686_31_gram2863_run0_eq : (box27686_31_gram2862_left.bind (run row27686Orientation.signs 5 0x92302130321021733270)) = box27686_31_gram2863_run0 := by decide +kernel

theorem box27686_31_gram2863_run : box27686_31_gram2862_left.bind (run row27686Orientation.signs 5 0x92302130321021733270) = box27686_31_gram2863_run0 :=
  box27686_31_gram2863_run0_eq

def box27686_31_gram2863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2863_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2863_left : Option (Grid 12) := box27686_31_gram2863_leftRows.map Grid.ofRows
theorem box27686_31_gram2863_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2863_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2863_left := by decide +kernel

def box27686_31_gram2863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2863_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2863_right : Option (Grid 12) := box27686_31_gram2863_rightRows.map Grid.ofRows
theorem box27686_31_gram2863_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2863_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2863_right := by decide +kernel

def box27686_31_gram2883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2863_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102173637275a121303210))).map Grid.toRows)
def box27686_31_gram2883_run0 : Option (Grid 12) := box27686_31_gram2883_run0Rows.map Grid.ofRows
theorem box27686_31_gram2883_run0_eq : (box27686_31_gram2863_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102173637275a121303210)) = box27686_31_gram2883_run0 := by decide +kernel

theorem box27686_31_gram2883_run : box27686_31_gram2863_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102173637275a121303210) = box27686_31_gram2883_run0 :=
  box27686_31_gram2883_run0_eq

def box27686_31_gram2883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2883_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
def box27686_31_gram2883_left : Option (Grid 12) := box27686_31_gram2883_leftRows.map Grid.ofRows
theorem box27686_31_gram2883_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2883_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2883_left := by decide +kernel

def box27686_31_gram2883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2883_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
def box27686_31_gram2883_right : Option (Grid 12) := box27686_31_gram2883_rightRows.map Grid.ofRows
theorem box27686_31_gram2883_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2883_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2883_right := by decide +kernel

def box27686_31_gram2912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2862_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_31_gram2912_run0 : Option (Grid 12) := box27686_31_gram2912_run0Rows.map Grid.ofRows
theorem box27686_31_gram2912_run0_eq : (box27686_31_gram2862_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_31_gram2912_run0 := by decide +kernel

theorem box27686_31_gram2912_run : box27686_31_gram2862_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_31_gram2912_run0 :=
  box27686_31_gram2912_run0_eq

def box27686_31_gram2912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2912_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram2912_left : Option (Grid 12) := box27686_31_gram2912_leftRows.map Grid.ofRows
theorem box27686_31_gram2912_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2912_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2912_left := by decide +kernel

def box27686_31_gram2912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2912_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram2912_right : Option (Grid 12) := box27686_31_gram2912_rightRows.map Grid.ofRows
theorem box27686_31_gram2912_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2912_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2912_right := by decide +kernel

theorem box27686_31_gram2953_run : box27686_31_gram2799_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2799_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2799_right

def box27686_31_gram2953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2799_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram2953_left : Option (Grid 12) := box27686_31_gram2953_leftRows.map Grid.ofRows
theorem box27686_31_gram2953_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2799_right 0 0 1 7 (-52174701016383) false = box27686_31_gram2953_left := by decide +kernel

def box27686_31_gram2953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2799_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram2953_right : Option (Grid 12) := box27686_31_gram2953_rightRows.map Grid.ofRows
theorem box27686_31_gram2953_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2799_right 0 0 1 7 (-52174701016383) true = box27686_31_gram2953_right := by decide +kernel

def box27686_31_gram2954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2953_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_31_gram2954_run0 : Option (Grid 12) := box27686_31_gram2954_run0Rows.map Grid.ofRows
theorem box27686_31_gram2954_run0_eq : (box27686_31_gram2953_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram2954_run0 := by decide +kernel

theorem box27686_31_gram2954_run : box27686_31_gram2953_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram2954_run0 :=
  box27686_31_gram2954_run0_eq

def box27686_31_gram2954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2954_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram2954_left : Option (Grid 12) := box27686_31_gram2954_leftRows.map Grid.ofRows
theorem box27686_31_gram2954_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2954_run0 0 0 3 7 (57385793225457) false = box27686_31_gram2954_left := by decide +kernel

def box27686_31_gram2954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2954_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram2954_right : Option (Grid 12) := box27686_31_gram2954_rightRows.map Grid.ofRows
theorem box27686_31_gram2954_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2954_run0 0 0 3 7 (57385793225457) true = box27686_31_gram2954_right := by decide +kernel

def box27686_31_gram2955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2954_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_31_gram2955_run0 : Option (Grid 12) := box27686_31_gram2955_run0Rows.map Grid.ofRows
theorem box27686_31_gram2955_run0_eq : (box27686_31_gram2954_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram2955_run0 := by decide +kernel

theorem box27686_31_gram2955_run : box27686_31_gram2954_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram2955_run0 :=
  box27686_31_gram2955_run0_eq

def box27686_31_gram2955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2955_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2955_left : Option (Grid 12) := box27686_31_gram2955_leftRows.map Grid.ofRows
theorem box27686_31_gram2955_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2955_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2955_left := by decide +kernel

def box27686_31_gram2955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2955_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2955_right : Option (Grid 12) := box27686_31_gram2955_rightRows.map Grid.ofRows
theorem box27686_31_gram2955_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2955_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2955_right := by decide +kernel

theorem box27686_31_gram2956_run : box27686_31_gram2955_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2955_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2955_left

def box27686_31_gram2956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2955_left 0 0 1 7 (-63048999460579) false).map Grid.toRows)
def box27686_31_gram2956_left : Option (Grid 12) := box27686_31_gram2956_leftRows.map Grid.ofRows
theorem box27686_31_gram2956_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2955_left 0 0 1 7 (-63048999460579) false = box27686_31_gram2956_left := by decide +kernel

def box27686_31_gram2956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2955_left 0 0 1 7 (-63048999460579) true).map Grid.toRows)
def box27686_31_gram2956_right : Option (Grid 12) := box27686_31_gram2956_rightRows.map Grid.ofRows
theorem box27686_31_gram2956_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2955_left 0 0 1 7 (-63048999460579) true = box27686_31_gram2956_right := by decide +kernel

def box27686_31_gram2980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2954_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_31_gram2980_run0 : Option (Grid 12) := box27686_31_gram2980_run0Rows.map Grid.ofRows
theorem box27686_31_gram2980_run0_eq : (box27686_31_gram2954_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram2980_run0 := by decide +kernel

theorem box27686_31_gram2980_run : box27686_31_gram2954_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram2980_run0 :=
  box27686_31_gram2980_run0_eq

def box27686_31_gram2980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram2980_left : Option (Grid 12) := box27686_31_gram2980_leftRows.map Grid.ofRows
theorem box27686_31_gram2980_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2980_left := by decide +kernel

def box27686_31_gram2980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram2980_right : Option (Grid 12) := box27686_31_gram2980_rightRows.map Grid.ofRows
theorem box27686_31_gram2980_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2980_right := by decide +kernel

theorem box27686_31_gram2981_run : box27686_31_gram2980_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2980_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2980_left

def box27686_31_gram2981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_left 0 0 1 7 (-63048999460579) false).map Grid.toRows)
def box27686_31_gram2981_left : Option (Grid 12) := box27686_31_gram2981_leftRows.map Grid.ofRows
theorem box27686_31_gram2981_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_left 0 0 1 7 (-63048999460579) false = box27686_31_gram2981_left := by decide +kernel

def box27686_31_gram2981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2980_left 0 0 1 7 (-63048999460579) true).map Grid.toRows)
def box27686_31_gram2981_right : Option (Grid 12) := box27686_31_gram2981_rightRows.map Grid.ofRows
theorem box27686_31_gram2981_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2980_left 0 0 1 7 (-63048999460579) true = box27686_31_gram2981_right := by decide +kernel

def box27686_31_gram3011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2953_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram3011_run0 : Option (Grid 12) := box27686_31_gram3011_run0Rows.map Grid.ofRows
theorem box27686_31_gram3011_run0_eq : (box27686_31_gram2953_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram3011_run0 := by decide +kernel

theorem box27686_31_gram3011_run : box27686_31_gram2953_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram3011_run0 :=
  box27686_31_gram3011_run0_eq

def box27686_31_gram3011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3011_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
def box27686_31_gram3011_left : Option (Grid 12) := box27686_31_gram3011_leftRows.map Grid.ofRows
theorem box27686_31_gram3011_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3011_run0 0 0 3 7 (57385793225457) false = box27686_31_gram3011_left := by decide +kernel

def box27686_31_gram3011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3011_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
def box27686_31_gram3011_right : Option (Grid 12) := box27686_31_gram3011_rightRows.map Grid.ofRows
theorem box27686_31_gram3011_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3011_run0 0 0 3 7 (57385793225457) true = box27686_31_gram3011_right := by decide +kernel

theorem box27686_31_gram3045_run : box27686_31_gram2341_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2341_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2341_right

def box27686_31_gram3045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2341_right 0 0 1 10 (164880669269076) false).map Grid.toRows)
def box27686_31_gram3045_left : Option (Grid 12) := box27686_31_gram3045_leftRows.map Grid.ofRows
theorem box27686_31_gram3045_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2341_right 0 0 1 10 (164880669269076) false = box27686_31_gram3045_left := by decide +kernel

def box27686_31_gram3045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2341_right 0 0 1 10 (164880669269076) true).map Grid.toRows)
def box27686_31_gram3045_right : Option (Grid 12) := box27686_31_gram3045_rightRows.map Grid.ofRows
theorem box27686_31_gram3045_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2341_right 0 0 1 10 (164880669269076) true = box27686_31_gram3045_right := by decide +kernel

theorem box27686_31_gram3046_run : box27686_31_gram3045_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3045_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3045_left

def box27686_31_gram3046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3045_left 0 0 1 7 (-73923297904775) false).map Grid.toRows)
def box27686_31_gram3046_left : Option (Grid 12) := box27686_31_gram3046_leftRows.map Grid.ofRows
theorem box27686_31_gram3046_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3045_left 0 0 1 7 (-73923297904775) false = box27686_31_gram3046_left := by decide +kernel

def box27686_31_gram3046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3045_left 0 0 1 7 (-73923297904775) true).map Grid.toRows)
def box27686_31_gram3046_right : Option (Grid 12) := box27686_31_gram3046_rightRows.map Grid.ofRows
theorem box27686_31_gram3046_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3045_left 0 0 1 7 (-73923297904775) true = box27686_31_gram3046_right := by decide +kernel

def box27686_31_gram3047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3046_left.bind (run row27686Orientation.signs 2 0x92303271))).map Grid.toRows)
def box27686_31_gram3047_run0 : Option (Grid 12) := box27686_31_gram3047_run0Rows.map Grid.ofRows
theorem box27686_31_gram3047_run0_eq : (box27686_31_gram3046_left.bind (run row27686Orientation.signs 2 0x92303271)) = box27686_31_gram3047_run0 := by decide +kernel

theorem box27686_31_gram3047_run : box27686_31_gram3046_left.bind (run row27686Orientation.signs 2 0x92303271) = box27686_31_gram3047_run0 :=
  box27686_31_gram3047_run0_eq

def box27686_31_gram3047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3047_run0 0 0 3 7 (92534961938684) false).map Grid.toRows)
def box27686_31_gram3047_left : Option (Grid 12) := box27686_31_gram3047_leftRows.map Grid.ofRows
theorem box27686_31_gram3047_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3047_run0 0 0 3 7 (92534961938684) false = box27686_31_gram3047_left := by decide +kernel

def box27686_31_gram3047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3047_run0 0 0 3 7 (92534961938684) true).map Grid.toRows)
def box27686_31_gram3047_right : Option (Grid 12) := box27686_31_gram3047_rightRows.map Grid.ofRows
theorem box27686_31_gram3047_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3047_run0 0 0 3 7 (92534961938684) true = box27686_31_gram3047_right := by decide +kernel

theorem box27686_31_gram3048_run : box27686_31_gram3047_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3047_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3047_left

def box27686_31_gram3048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3047_left 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram3048_left : Option (Grid 12) := box27686_31_gram3048_leftRows.map Grid.ofRows
theorem box27686_31_gram3048_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3047_left 0 0 1 10 (142471575078895) false = box27686_31_gram3048_left := by decide +kernel

def box27686_31_gram3048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3047_left 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram3048_right : Option (Grid 12) := box27686_31_gram3048_rightRows.map Grid.ofRows
theorem box27686_31_gram3048_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3047_left 0 0 1 10 (142471575078895) true = box27686_31_gram3048_right := by decide +kernel

theorem box27686_31_gram3049_run : box27686_31_gram3048_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3048_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3048_left

def box27686_31_gram3049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3048_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
def box27686_31_gram3049_left : Option (Grid 12) := box27686_31_gram3049_leftRows.map Grid.ofRows
theorem box27686_31_gram3049_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3048_left 0 0 1 7 (-95671894793167) false = box27686_31_gram3049_left := by decide +kernel

def box27686_31_gram3049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3048_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
def box27686_31_gram3049_right : Option (Grid 12) := box27686_31_gram3049_rightRows.map Grid.ofRows
theorem box27686_31_gram3049_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3048_left 0 0 1 7 (-95671894793167) true = box27686_31_gram3049_right := by decide +kernel

def box27686_31_gram3051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3049_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_31_gram3051_run0 : Option (Grid 12) := box27686_31_gram3051_run0Rows.map Grid.ofRows
theorem box27686_31_gram3051_run0_eq : (box27686_31_gram3049_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram3051_run0 := by decide +kernel

theorem box27686_31_gram3051_run : box27686_31_gram3049_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram3051_run0 :=
  box27686_31_gram3051_run0_eq

def box27686_31_gram3051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3051_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram3051_left : Option (Grid 12) := box27686_31_gram3051_leftRows.map Grid.ofRows
theorem box27686_31_gram3051_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3051_run0 0 0 3 7 (80818572367608) false = box27686_31_gram3051_left := by decide +kernel

def box27686_31_gram3051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3051_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram3051_right : Option (Grid 12) := box27686_31_gram3051_rightRows.map Grid.ofRows
theorem box27686_31_gram3051_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3051_run0 0 0 3 7 (80818572367608) true = box27686_31_gram3051_right := by decide +kernel

theorem box27686_31_gram3098_run : box27686_31_gram3046_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3046_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3046_right

def box27686_31_gram3098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3046_right 0 0 3 7 (92534961938684) false).map Grid.toRows)
def box27686_31_gram3098_left : Option (Grid 12) := box27686_31_gram3098_leftRows.map Grid.ofRows
theorem box27686_31_gram3098_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3046_right 0 0 3 7 (92534961938684) false = box27686_31_gram3098_left := by decide +kernel

def box27686_31_gram3098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3046_right 0 0 3 7 (92534961938684) true).map Grid.toRows)
def box27686_31_gram3098_right : Option (Grid 12) := box27686_31_gram3098_rightRows.map Grid.ofRows
theorem box27686_31_gram3098_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3046_right 0 0 3 7 (92534961938684) true = box27686_31_gram3098_right := by decide +kernel

theorem box27686_31_gram3099_run : box27686_31_gram3098_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3098_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3098_left

def box27686_31_gram3099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3098_left 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram3099_left : Option (Grid 12) := box27686_31_gram3099_leftRows.map Grid.ofRows
theorem box27686_31_gram3099_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3098_left 0 0 1 10 (142471575078895) false = box27686_31_gram3099_left := by decide +kernel

def box27686_31_gram3099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3098_left 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram3099_right : Option (Grid 12) := box27686_31_gram3099_rightRows.map Grid.ofRows
theorem box27686_31_gram3099_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3098_left 0 0 1 10 (142471575078895) true = box27686_31_gram3099_right := by decide +kernel

theorem box27686_31_gram3100_run : box27686_31_gram3099_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3099_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3099_left

def box27686_31_gram3100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3099_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram3100_left : Option (Grid 12) := box27686_31_gram3100_leftRows.map Grid.ofRows
theorem box27686_31_gram3100_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3099_left 0 0 1 7 (-52174701016383) false = box27686_31_gram3100_left := by decide +kernel

def box27686_31_gram3100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3099_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram3100_right : Option (Grid 12) := box27686_31_gram3100_rightRows.map Grid.ofRows
theorem box27686_31_gram3100_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3099_left 0 0 1 7 (-52174701016383) true = box27686_31_gram3100_right := by decide +kernel

theorem box27686_31_gram3101_run : box27686_31_gram3100_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3100_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3100_left

def box27686_31_gram3101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3100_left 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram3101_left : Option (Grid 12) := box27686_31_gram3101_leftRows.map Grid.ofRows
theorem box27686_31_gram3101_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3100_left 0 0 3 7 (80818572367608) false = box27686_31_gram3101_left := by decide +kernel

def box27686_31_gram3101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3100_left 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram3101_right : Option (Grid 12) := box27686_31_gram3101_rightRows.map Grid.ofRows
theorem box27686_31_gram3101_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3100_left 0 0 3 7 (80818572367608) true = box27686_31_gram3101_right := by decide +kernel

theorem box27686_31_gram3102_run : box27686_31_gram3101_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3101_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3101_left

def box27686_31_gram3102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3101_left 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram3102_left : Option (Grid 12) := box27686_31_gram3102_leftRows.map Grid.ofRows
theorem box27686_31_gram3102_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3101_left 0 0 1 10 (131267027983804) false = box27686_31_gram3102_left := by decide +kernel

def box27686_31_gram3102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3101_left 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram3102_right : Option (Grid 12) := box27686_31_gram3102_rightRows.map Grid.ofRows
theorem box27686_31_gram3102_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3101_left 0 0 1 10 (131267027983804) true = box27686_31_gram3102_right := by decide +kernel

theorem box27686_31_gram3133_run : box27686_31_gram3101_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3101_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3101_right

def box27686_31_gram3133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3101_right 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram3133_left : Option (Grid 12) := box27686_31_gram3133_leftRows.map Grid.ofRows
theorem box27686_31_gram3133_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3101_right 0 0 1 10 (131267027983804) false = box27686_31_gram3133_left := by decide +kernel

def box27686_31_gram3133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3101_right 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram3133_right : Option (Grid 12) := box27686_31_gram3133_rightRows.map Grid.ofRows
theorem box27686_31_gram3133_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3101_right 0 0 1 10 (131267027983804) true = box27686_31_gram3133_right := by decide +kernel

theorem box27686_31_gram3164_run : box27686_31_gram3100_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3100_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3100_right

def box27686_31_gram3164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3100_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram3164_left : Option (Grid 12) := box27686_31_gram3164_leftRows.map Grid.ofRows
theorem box27686_31_gram3164_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3100_right 0 0 3 7 (80818572367608) false = box27686_31_gram3164_left := by decide +kernel

def box27686_31_gram3164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3100_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram3164_right : Option (Grid 12) := box27686_31_gram3164_rightRows.map Grid.ofRows
theorem box27686_31_gram3164_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3100_right 0 0 3 7 (80818572367608) true = box27686_31_gram3164_right := by decide +kernel

theorem box27686_31_gram3165_run : box27686_31_gram3164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3164_left

def box27686_31_gram3165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3164_left 0 0 1 10 (131267027983804) false).map Grid.toRows)
def box27686_31_gram3165_left : Option (Grid 12) := box27686_31_gram3165_leftRows.map Grid.ofRows
theorem box27686_31_gram3165_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3164_left 0 0 1 10 (131267027983804) false = box27686_31_gram3165_left := by decide +kernel

def box27686_31_gram3165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3164_left 0 0 1 10 (131267027983804) true).map Grid.toRows)
def box27686_31_gram3165_right : Option (Grid 12) := box27686_31_gram3165_rightRows.map Grid.ofRows
theorem box27686_31_gram3165_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3164_left 0 0 1 10 (131267027983804) true = box27686_31_gram3165_right := by decide +kernel

theorem box27686_31_gram3215_run : box27686_31_gram3099_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3099_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3099_right

def box27686_31_gram3215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3099_right 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram3215_left : Option (Grid 12) := box27686_31_gram3215_leftRows.map Grid.ofRows
theorem box27686_31_gram3215_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3099_right 0 0 1 7 (-52174701016383) false = box27686_31_gram3215_left := by decide +kernel

def box27686_31_gram3215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3099_right 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram3215_right : Option (Grid 12) := box27686_31_gram3215_rightRows.map Grid.ofRows
theorem box27686_31_gram3215_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3099_right 0 0 1 7 (-52174701016383) true = box27686_31_gram3215_right := by decide +kernel

theorem box27686_31_gram3216_run : box27686_31_gram3215_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3215_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3215_left

def box27686_31_gram3216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3215_left 0 0 3 7 (80818572367608) false).map Grid.toRows)
def box27686_31_gram3216_left : Option (Grid 12) := box27686_31_gram3216_leftRows.map Grid.ofRows
theorem box27686_31_gram3216_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3215_left 0 0 3 7 (80818572367608) false = box27686_31_gram3216_left := by decide +kernel

def box27686_31_gram3216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3215_left 0 0 3 7 (80818572367608) true).map Grid.toRows)
def box27686_31_gram3216_right : Option (Grid 12) := box27686_31_gram3216_rightRows.map Grid.ofRows
theorem box27686_31_gram3216_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3215_left 0 0 3 7 (80818572367608) true = box27686_31_gram3216_right := by decide +kernel

def box27686_31_gram3217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3216_left.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_31_gram3217_run0 : Option (Grid 12) := box27686_31_gram3217_run0Rows.map Grid.ofRows
theorem box27686_31_gram3217_run0_eq : (box27686_31_gram3216_left.bind (run row27686Orientation.signs 1 0xa371)) = box27686_31_gram3217_run0 := by decide +kernel

theorem box27686_31_gram3217_run : box27686_31_gram3216_left.bind (run row27686Orientation.signs 1 0xa371) = box27686_31_gram3217_run0 :=
  box27686_31_gram3217_run0_eq

def box27686_31_gram3217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3217_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram3217_left : Option (Grid 12) := box27686_31_gram3217_leftRows.map Grid.ofRows
theorem box27686_31_gram3217_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3217_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3217_left := by decide +kernel

def box27686_31_gram3217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3217_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram3217_right : Option (Grid 12) := box27686_31_gram3217_rightRows.map Grid.ofRows
theorem box27686_31_gram3217_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3217_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3217_right := by decide +kernel

def box27686_31_gram3218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3217_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
def box27686_31_gram3218_run0 : Option (Grid 12) := box27686_31_gram3218_run0Rows.map Grid.ofRows
theorem box27686_31_gram3218_run0_eq : (box27686_31_gram3217_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_31_gram3218_run0 := by decide +kernel

theorem box27686_31_gram3218_run : box27686_31_gram3217_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_31_gram3218_run0 :=
  box27686_31_gram3218_run0_eq

def box27686_31_gram3218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3218_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
def box27686_31_gram3218_left : Option (Grid 12) := box27686_31_gram3218_leftRows.map Grid.ofRows
theorem box27686_31_gram3218_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3218_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3218_left := by decide +kernel

def box27686_31_gram3218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3218_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
def box27686_31_gram3218_right : Option (Grid 12) := box27686_31_gram3218_rightRows.map Grid.ofRows
theorem box27686_31_gram3218_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3218_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3218_right := by decide +kernel

def box27686_31_gram3242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3216_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_31_gram3242_run0 : Option (Grid 12) := box27686_31_gram3242_run0Rows.map Grid.ofRows
theorem box27686_31_gram3242_run0_eq : (box27686_31_gram3216_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_31_gram3242_run0 := by decide +kernel

theorem box27686_31_gram3242_run : box27686_31_gram3216_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_31_gram3242_run0 :=
  box27686_31_gram3242_run0_eq

def box27686_31_gram3242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3242_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
def box27686_31_gram3242_left : Option (Grid 12) := box27686_31_gram3242_leftRows.map Grid.ofRows
theorem box27686_31_gram3242_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3242_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3242_left := by decide +kernel

def box27686_31_gram3242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3242_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
def box27686_31_gram3242_right : Option (Grid 12) := box27686_31_gram3242_rightRows.map Grid.ofRows
theorem box27686_31_gram3242_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3242_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3242_right := by decide +kernel

theorem box27686_31_gram3274_run : box27686_31_gram3098_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3098_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3098_right

def box27686_31_gram3274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3098_right 0 0 1 10 (142471575078895) false).map Grid.toRows)
def box27686_31_gram3274_left : Option (Grid 12) := box27686_31_gram3274_leftRows.map Grid.ofRows
theorem box27686_31_gram3274_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3098_right 0 0 1 10 (142471575078895) false = box27686_31_gram3274_left := by decide +kernel

def box27686_31_gram3274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3098_right 0 0 1 10 (142471575078895) true).map Grid.toRows)
def box27686_31_gram3274_right : Option (Grid 12) := box27686_31_gram3274_rightRows.map Grid.ofRows
theorem box27686_31_gram3274_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3098_right 0 0 1 10 (142471575078895) true = box27686_31_gram3274_right := by decide +kernel

theorem box27686_31_gram3275_run : box27686_31_gram3274_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3274_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3274_left

def box27686_31_gram3275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3274_left 0 0 1 7 (-52174701016383) false).map Grid.toRows)
def box27686_31_gram3275_left : Option (Grid 12) := box27686_31_gram3275_leftRows.map Grid.ofRows
theorem box27686_31_gram3275_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3274_left 0 0 1 7 (-52174701016383) false = box27686_31_gram3275_left := by decide +kernel

def box27686_31_gram3275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3274_left 0 0 1 7 (-52174701016383) true).map Grid.toRows)
def box27686_31_gram3275_right : Option (Grid 12) := box27686_31_gram3275_rightRows.map Grid.ofRows
theorem box27686_31_gram3275_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3274_left 0 0 1 7 (-52174701016383) true = box27686_31_gram3275_right := by decide +kernel

def box27686_31_gram3276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3275_left.bind (run row27686Orientation.signs 4 0xa27375a1a3713271))).map Grid.toRows)
def box27686_31_gram3276_run0 : Option (Grid 12) := box27686_31_gram3276_run0Rows.map Grid.ofRows
theorem box27686_31_gram3276_run0_eq : (box27686_31_gram3275_left.bind (run row27686Orientation.signs 4 0xa27375a1a3713271)) = box27686_31_gram3276_run0 := by decide +kernel

theorem box27686_31_gram3276_run : box27686_31_gram3275_left.bind (run row27686Orientation.signs 4 0xa27375a1a3713271) = box27686_31_gram3276_run0 :=
  box27686_31_gram3276_run0_eq

def box27686_31_gram3276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3276_run0 0 0 3 7 (104251351509759) false).map Grid.toRows)
def box27686_31_gram3276_left : Option (Grid 12) := box27686_31_gram3276_leftRows.map Grid.ofRows
theorem box27686_31_gram3276_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3276_run0 0 0 3 7 (104251351509759) false = box27686_31_gram3276_left := by decide +kernel

def box27686_31_gram3276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3276_run0 0 0 3 7 (104251351509759) true).map Grid.toRows)
def box27686_31_gram3276_right : Option (Grid 12) := box27686_31_gram3276_rightRows.map Grid.ofRows
theorem box27686_31_gram3276_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3276_run0 0 0 3 7 (104251351509759) true = box27686_31_gram3276_right := by decide +kernel

def box27686_31_gram3350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1218_right.bind (run row27686Orientation.signs 12 0x321021303210213032107132923021303210213070933271))).map Grid.toRows)
def box27686_31_gram3350_run0 : Option (Grid 12) := box27686_31_gram3350_run0Rows.map Grid.ofRows
theorem box27686_31_gram3350_run0_eq : (box27686_31_gram1218_right.bind (run row27686Orientation.signs 12 0x321021303210213032107132923021303210213070933271)) = box27686_31_gram3350_run0 := by decide +kernel

theorem box27686_31_gram3350_run : box27686_31_gram1218_right.bind (run row27686Orientation.signs 12 0x321021303210213032107132923021303210213070933271) = box27686_31_gram3350_run0 :=
  box27686_31_gram3350_run0_eq

def box27686_31_gram3350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3350_run0 0 0 1 10 (120062480888714) false).map Grid.toRows)
def box27686_31_gram3350_left : Option (Grid 12) := box27686_31_gram3350_leftRows.map Grid.ofRows
theorem box27686_31_gram3350_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3350_run0 0 0 1 10 (120062480888714) false = box27686_31_gram3350_left := by decide +kernel

def box27686_31_gram3350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3350_run0 0 0 1 10 (120062480888714) true).map Grid.toRows)
def box27686_31_gram3350_right : Option (Grid 12) := box27686_31_gram3350_rightRows.map Grid.ofRows
theorem box27686_31_gram3350_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3350_run0 0 0 1 10 (120062480888714) true = box27686_31_gram3350_right := by decide +kernel

theorem box27686_31_gram3351_run : box27686_31_gram3350_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3350_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3350_left

def box27686_31_gram3351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3350_left 0 0 3 7 (162641926135654) false).map Grid.toRows)
def box27686_31_gram3351_left : Option (Grid 12) := box27686_31_gram3351_leftRows.map Grid.ofRows
theorem box27686_31_gram3351_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3350_left 0 0 3 7 (162641926135654) false = box27686_31_gram3351_left := by decide +kernel

def box27686_31_gram3351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3350_left 0 0 3 7 (162641926135654) true).map Grid.toRows)
def box27686_31_gram3351_right : Option (Grid 12) := box27686_31_gram3351_rightRows.map Grid.ofRows
theorem box27686_31_gram3351_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3350_left 0 0 3 7 (162641926135654) true = box27686_31_gram3351_right := by decide +kernel

theorem box27686_31_gram3352_run : box27686_31_gram3351_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3351_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3351_left

def box27686_31_gram3352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3351_left 0 0 1 10 (75244292508352) false).map Grid.toRows)
def box27686_31_gram3352_left : Option (Grid 12) := box27686_31_gram3352_leftRows.map Grid.ofRows
theorem box27686_31_gram3352_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3351_left 0 0 1 10 (75244292508352) false = box27686_31_gram3352_left := by decide +kernel

def box27686_31_gram3352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3351_left 0 0 1 10 (75244292508352) true).map Grid.toRows)
def box27686_31_gram3352_right : Option (Grid 12) := box27686_31_gram3352_rightRows.map Grid.ofRows
theorem box27686_31_gram3352_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3351_left 0 0 1 10 (75244292508352) true = box27686_31_gram3352_right := by decide +kernel

theorem box27686_31_gram3364_run : box27686_31_gram3352_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3352_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3352_right

def box27686_31_gram3364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3352_right 0 0 1 7 (-71808159619818) false).map Grid.toRows)
def box27686_31_gram3364_left : Option (Grid 12) := box27686_31_gram3364_leftRows.map Grid.ofRows
theorem box27686_31_gram3364_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3352_right 0 0 1 7 (-71808159619818) false = box27686_31_gram3364_left := by decide +kernel

def box27686_31_gram3364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3352_right 0 0 1 7 (-71808159619818) true).map Grid.toRows)
def box27686_31_gram3364_right : Option (Grid 12) := box27686_31_gram3364_rightRows.map Grid.ofRows
theorem box27686_31_gram3364_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3352_right 0 0 1 7 (-71808159619818) true = box27686_31_gram3364_right := by decide +kernel

theorem box27686_31_gram3366_run : box27686_31_gram3364_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3364_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3364_right

def box27686_31_gram3366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3364_right 0 0 3 7 (139304833608244) false).map Grid.toRows)
def box27686_31_gram3366_left : Option (Grid 12) := box27686_31_gram3366_leftRows.map Grid.ofRows
theorem box27686_31_gram3366_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3364_right 0 0 3 7 (139304833608244) false = box27686_31_gram3366_left := by decide +kernel

def box27686_31_gram3366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3364_right 0 0 3 7 (139304833608244) true).map Grid.toRows)
def box27686_31_gram3366_right : Option (Grid 12) := box27686_31_gram3366_rightRows.map Grid.ofRows
theorem box27686_31_gram3366_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3364_right 0 0 3 7 (139304833608244) true = box27686_31_gram3366_right := by decide +kernel

def box27686_31_gram3367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3366_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
def box27686_31_gram3367_run0 : Option (Grid 12) := box27686_31_gram3367_run0Rows.map Grid.ofRows
theorem box27686_31_gram3367_run0_eq : (box27686_31_gram3366_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_31_gram3367_run0 := by decide +kernel

theorem box27686_31_gram3367_run : box27686_31_gram3366_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_31_gram3367_run0 :=
  box27686_31_gram3367_run0_eq

def box27686_31_gram3367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3367_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
def box27686_31_gram3367_left : Option (Grid 12) := box27686_31_gram3367_leftRows.map Grid.ofRows
theorem box27686_31_gram3367_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3367_run0 0 0 1 10 (97653386698533) false = box27686_31_gram3367_left := by decide +kernel

def box27686_31_gram3367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3367_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
def box27686_31_gram3367_right : Option (Grid 12) := box27686_31_gram3367_rightRows.map Grid.ofRows
theorem box27686_31_gram3367_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3367_run0 0 0 1 10 (97653386698533) true = box27686_31_gram3367_right := by decide +kernel

theorem box27686_31_gram3368_run : box27686_31_gram3367_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3367_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3367_left

def box27686_31_gram3368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3367_left 0 0 1 7 (-51117131873904) false).map Grid.toRows)
def box27686_31_gram3368_left : Option (Grid 12) := box27686_31_gram3368_leftRows.map Grid.ofRows
theorem box27686_31_gram3368_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3367_left 0 0 1 7 (-51117131873904) false = box27686_31_gram3368_left := by decide +kernel

def box27686_31_gram3368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3367_left 0 0 1 7 (-51117131873904) true).map Grid.toRows)
def box27686_31_gram3368_right : Option (Grid 12) := box27686_31_gram3368_rightRows.map Grid.ofRows
theorem box27686_31_gram3368_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3367_left 0 0 1 7 (-51117131873904) true = box27686_31_gram3368_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
