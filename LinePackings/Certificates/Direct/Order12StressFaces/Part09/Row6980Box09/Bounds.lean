module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box6980_9_start : Option (Grid 12) := box6980_9_startRows.map Grid.ofRows
theorem box6980_9_start_eq : (some (angleStart row6980Pattern row6980Cuts (207112806300908, 207482242207841))) = box6980_9_start := by decide +kernel

def box6980_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_start.bind (run row6980Orientation.signs 3 0x958632612130))).map Grid.toRows)
def box6980_9_gram0_run0 : Option (Grid 12) := box6980_9_gram0_run0Rows.map Grid.ofRows
theorem box6980_9_gram0_run0_eq : (box6980_9_start.bind (run row6980Orientation.signs 3 0x958632612130)) = box6980_9_gram0_run0 := by decide +kernel

theorem box6980_9_gram0_run : box6980_9_start.bind (run row6980Orientation.signs 3 0x958632612130) = box6980_9_gram0_run0 :=
  box6980_9_gram0_run0_eq

def box6980_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram0_run0 0 0 1 5 (-35981703775347) false).map Grid.toRows)
def box6980_9_gram0_left : Option (Grid 12) := box6980_9_gram0_leftRows.map Grid.ofRows
theorem box6980_9_gram0_left_eq : splitChild? row6980Orientation.signs box6980_9_gram0_run0 0 0 1 5 (-35981703775347) false = box6980_9_gram0_left := by decide +kernel

def box6980_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram0_run0 0 0 1 5 (-35981703775347) true).map Grid.toRows)
def box6980_9_gram0_right : Option (Grid 12) := box6980_9_gram0_rightRows.map Grid.ofRows
theorem box6980_9_gram0_right_eq : splitChild? row6980Orientation.signs box6980_9_gram0_run0 0 0 1 5 (-35981703775347) true = box6980_9_gram0_right := by decide +kernel

def box6980_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram0_right.bind (run row6980Orientation.signs 8 0x2130321021303210726132617621213032103261213032103261213032105471326121303210))).map Grid.toRows)
def box6980_9_gram10_run0 : Option (Grid 12) := box6980_9_gram10_run0Rows.map Grid.ofRows
theorem box6980_9_gram10_run0_eq : (box6980_9_gram0_right.bind (run row6980Orientation.signs 8 0x2130321021303210726132617621213032103261213032103261213032105471326121303210)) = box6980_9_gram10_run0 := by decide +kernel

def box6980_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram10_run0.bind (run row6980Orientation.signs 8 0x21303210213032107261326176212130321032612130))).map Grid.toRows)
def box6980_9_gram10_run8 : Option (Grid 12) := box6980_9_gram10_run8Rows.map Grid.ofRows
theorem box6980_9_gram10_run8_eq : (box6980_9_gram10_run0.bind (run row6980Orientation.signs 8 0x21303210213032107261326176212130321032612130)) = box6980_9_gram10_run8 := by decide +kernel

def box6980_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram10_run8.bind (run row6980Orientation.signs 3 0x213032102130))).map Grid.toRows)
def box6980_9_gram10_run16 : Option (Grid 12) := box6980_9_gram10_run16Rows.map Grid.ofRows
theorem box6980_9_gram10_run16_eq : (box6980_9_gram10_run8.bind (run row6980Orientation.signs 3 0x213032102130)) = box6980_9_gram10_run16 := by decide +kernel

theorem box6980_9_gram10_run : box6980_9_gram0_right.bind (run row6980Orientation.signs 19 0x2130321021303210726132617621213032103261213032103261213032105471326121303210) = box6980_9_gram10_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x2130321021303210726132617621213032103261213032103261213032105471326121303210 box6980_9_gram10_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x21303210213032107261326176212130321032612130 box6980_9_gram10_run8_eq (box6980_9_gram10_run16_eq))

def box6980_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram10_run16 0 0 3 4 (113589029769133) false).map Grid.toRows)
def box6980_9_gram10_left : Option (Grid 12) := box6980_9_gram10_leftRows.map Grid.ofRows
theorem box6980_9_gram10_left_eq : splitChild? row6980Orientation.signs box6980_9_gram10_run16 0 0 3 4 (113589029769133) false = box6980_9_gram10_left := by decide +kernel

def box6980_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram10_run16 0 0 3 4 (113589029769133) true).map Grid.toRows)
def box6980_9_gram10_right : Option (Grid 12) := box6980_9_gram10_rightRows.map Grid.ofRows
theorem box6980_9_gram10_right_eq : splitChild? row6980Orientation.signs box6980_9_gram10_run16 0 0 3 4 (113589029769133) true = box6980_9_gram10_right := by decide +kernel

theorem box6980_9_gram11_run : box6980_9_gram10_left.bind (run row6980Orientation.signs 0 0x0) = box6980_9_gram10_left :=
  run_from_zero row6980Orientation.signs 0 box6980_9_gram10_left

def box6980_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram10_left 0 0 1 5 (25868531381382) false).map Grid.toRows)
def box6980_9_gram11_left : Option (Grid 12) := box6980_9_gram11_leftRows.map Grid.ofRows
theorem box6980_9_gram11_left_eq : splitChild? row6980Orientation.signs box6980_9_gram10_left 0 0 1 5 (25868531381382) false = box6980_9_gram11_left := by decide +kernel

def box6980_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram10_left 0 0 1 5 (25868531381382) true).map Grid.toRows)
def box6980_9_gram11_right : Option (Grid 12) := box6980_9_gram11_rightRows.map Grid.ofRows
theorem box6980_9_gram11_right_eq : splitChild? row6980Orientation.signs box6980_9_gram10_left 0 0 1 5 (25868531381382) true = box6980_9_gram11_right := by decide +kernel

theorem box6980_9_gram12_run : box6980_9_gram11_left.bind (run row6980Orientation.signs 0 0x0) = box6980_9_gram11_left :=
  run_from_zero row6980Orientation.signs 0 box6980_9_gram11_left

def box6980_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram11_left 0 0 3 5 (-77854110044614) false).map Grid.toRows)
def box6980_9_gram12_left : Option (Grid 12) := box6980_9_gram12_leftRows.map Grid.ofRows
theorem box6980_9_gram12_left_eq : splitChild? row6980Orientation.signs box6980_9_gram11_left 0 0 3 5 (-77854110044614) false = box6980_9_gram12_left := by decide +kernel

def box6980_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram11_left 0 0 3 5 (-77854110044614) true).map Grid.toRows)
def box6980_9_gram12_right : Option (Grid 12) := box6980_9_gram12_rightRows.map Grid.ofRows
theorem box6980_9_gram12_right_eq : splitChild? row6980Orientation.signs box6980_9_gram11_left 0 0 3 5 (-77854110044614) true = box6980_9_gram12_right := by decide +kernel

def box6980_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram12_left.bind (run row6980Orientation.signs 8 0x2170b286725182702170867370635072765172515163))).map Grid.toRows)
def box6980_9_gram13_run0 : Option (Grid 12) := box6980_9_gram13_run0Rows.map Grid.ofRows
theorem box6980_9_gram13_run0_eq : (box6980_9_gram12_left.bind (run row6980Orientation.signs 8 0x2170b286725182702170867370635072765172515163)) = box6980_9_gram13_run0 := by decide +kernel

def box6980_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram13_run0.bind (run row6980Orientation.signs 3 0x2170b2867251))).map Grid.toRows)
def box6980_9_gram13_run8 : Option (Grid 12) := box6980_9_gram13_run8Rows.map Grid.ofRows
theorem box6980_9_gram13_run8_eq : (box6980_9_gram13_run0.bind (run row6980Orientation.signs 3 0x2170b2867251)) = box6980_9_gram13_run8 := by decide +kernel

theorem box6980_9_gram13_run : box6980_9_gram12_left.bind (run row6980Orientation.signs 11 0x2170b286725182702170867370635072765172515163) = box6980_9_gram13_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x2170b286725182702170867370635072765172515163 box6980_9_gram13_run0_eq (box6980_9_gram13_run8_eq)

def box6980_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram13_run8 0 0 3 4 (68453218315523) false).map Grid.toRows)
def box6980_9_gram13_left : Option (Grid 12) := box6980_9_gram13_leftRows.map Grid.ofRows
theorem box6980_9_gram13_left_eq : splitChild? row6980Orientation.signs box6980_9_gram13_run8 0 0 3 4 (68453218315523) false = box6980_9_gram13_left := by decide +kernel

def box6980_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram13_run8 0 0 3 4 (68453218315523) true).map Grid.toRows)
def box6980_9_gram13_right : Option (Grid 12) := box6980_9_gram13_rightRows.map Grid.ofRows
theorem box6980_9_gram13_right_eq : splitChild? row6980Orientation.signs box6980_9_gram13_run8 0 0 3 4 (68453218315523) true = box6980_9_gram13_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
