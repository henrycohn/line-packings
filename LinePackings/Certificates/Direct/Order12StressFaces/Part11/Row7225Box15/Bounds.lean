module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box7225_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box7225_15_start : Option (Grid 12) := box7225_15_startRows.map Grid.ofRows
theorem box7225_15_start_eq : (some (angleStart row7225Pattern row7225Cuts (209329421742506, 209698857649439))) = box7225_15_start := by decide +kernel

def box7225_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_start.bind (run row7225Orientation.signs 10 0x32614031213072b6b5869586b286516365824371))).map Grid.toRows)
def box7225_15_gram0_run0 : Option (Grid 12) := box7225_15_gram0_run0Rows.map Grid.ofRows
theorem box7225_15_gram0_run0_eq : (box7225_15_start.bind (run row7225Orientation.signs 10 0x32614031213072b6b5869586b286516365824371)) = box7225_15_gram0_run0 := by decide +kernel

theorem box7225_15_gram0_run : box7225_15_start.bind (run row7225Orientation.signs 10 0x32614031213072b6b5869586b286516365824371) = box7225_15_gram0_run0 :=
  box7225_15_gram0_run0_eq

def box7225_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram0_run0 0 0 3 5 (-119787614801521) false).map Grid.toRows)
def box7225_15_gram0_left : Option (Grid 12) := box7225_15_gram0_leftRows.map Grid.ofRows
theorem box7225_15_gram0_left_eq : splitChild? row7225Orientation.signs box7225_15_gram0_run0 0 0 3 5 (-119787614801521) false = box7225_15_gram0_left := by decide +kernel

def box7225_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram0_run0 0 0 3 5 (-119787614801521) true).map Grid.toRows)
def box7225_15_gram0_right : Option (Grid 12) := box7225_15_gram0_rightRows.map Grid.ofRows
theorem box7225_15_gram0_right_eq : splitChild? row7225Orientation.signs box7225_15_gram0_run0 0 0 3 5 (-119787614801521) true = box7225_15_gram0_right := by decide +kernel

def box7225_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram0_right.bind (run row7225Orientation.signs 22 0x21303261a3213210213032107261326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box7225_15_gram2_run0 : Option (Grid 12) := box7225_15_gram2_run0Rows.map Grid.ofRows
theorem box7225_15_gram2_run0_eq : (box7225_15_gram0_right.bind (run row7225Orientation.signs 22 0x21303261a3213210213032107261326121303210326121303210326121303210326121303210326121303210)) = box7225_15_gram2_run0 := by decide +kernel

theorem box7225_15_gram2_run : box7225_15_gram0_right.bind (run row7225Orientation.signs 22 0x21303261a3213210213032107261326121303210326121303210326121303210326121303210326121303210) = box7225_15_gram2_run0 :=
  box7225_15_gram2_run0_eq

def box7225_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram2_run0 0 0 3 10 (-110508200255301) false).map Grid.toRows)
def box7225_15_gram2_left : Option (Grid 12) := box7225_15_gram2_leftRows.map Grid.ofRows
theorem box7225_15_gram2_left_eq : splitChild? row7225Orientation.signs box7225_15_gram2_run0 0 0 3 10 (-110508200255301) false = box7225_15_gram2_left := by decide +kernel

def box7225_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram2_run0 0 0 3 10 (-110508200255301) true).map Grid.toRows)
def box7225_15_gram2_right : Option (Grid 12) := box7225_15_gram2_rightRows.map Grid.ofRows
theorem box7225_15_gram2_right_eq : splitChild? row7225Orientation.signs box7225_15_gram2_run0 0 0 3 10 (-110508200255301) true = box7225_15_gram2_right := by decide +kernel

theorem box7225_15_gram4_run : box7225_15_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram2_right

def box7225_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram2_right 0 0 0 5 (105417452621406) false).map Grid.toRows)
def box7225_15_gram4_left : Option (Grid 12) := box7225_15_gram4_leftRows.map Grid.ofRows
theorem box7225_15_gram4_left_eq : splitChild? row7225Orientation.signs box7225_15_gram2_right 0 0 0 5 (105417452621406) false = box7225_15_gram4_left := by decide +kernel

def box7225_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram2_right 0 0 0 5 (105417452621406) true).map Grid.toRows)
def box7225_15_gram4_right : Option (Grid 12) := box7225_15_gram4_rightRows.map Grid.ofRows
theorem box7225_15_gram4_right_eq : splitChild? row7225Orientation.signs box7225_15_gram2_right 0 0 0 5 (105417452621406) true = box7225_15_gram4_right := by decide +kernel

def box7225_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram4_right.bind (run row7225Orientation.signs 5 0x90737063605265215120))).map Grid.toRows)
def box7225_15_gram28_run0 : Option (Grid 12) := box7225_15_gram28_run0Rows.map Grid.ofRows
theorem box7225_15_gram28_run0_eq : (box7225_15_gram4_right.bind (run row7225Orientation.signs 5 0x90737063605265215120)) = box7225_15_gram28_run0 := by decide +kernel

theorem box7225_15_gram28_run : box7225_15_gram4_right.bind (run row7225Orientation.signs 5 0x90737063605265215120) = box7225_15_gram28_run0 :=
  box7225_15_gram28_run0_eq

def box7225_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram28_run0 0 0 3 5 (-74831993377562) false).map Grid.toRows)
def box7225_15_gram28_left : Option (Grid 12) := box7225_15_gram28_leftRows.map Grid.ofRows
theorem box7225_15_gram28_left_eq : splitChild? row7225Orientation.signs box7225_15_gram28_run0 0 0 3 5 (-74831993377562) false = box7225_15_gram28_left := by decide +kernel

def box7225_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram28_run0 0 0 3 5 (-74831993377562) true).map Grid.toRows)
def box7225_15_gram28_right : Option (Grid 12) := box7225_15_gram28_rightRows.map Grid.ofRows
theorem box7225_15_gram28_right_eq : splitChild? row7225Orientation.signs box7225_15_gram28_run0 0 0 3 5 (-74831993377562) true = box7225_15_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
