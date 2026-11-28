module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27689_9_start : Option (Grid 12) := box27689_9_startRows.map Grid.ofRows
theorem box27689_9_start_eq : (some (angleStart row27689Pattern row27689Cuts (207112806300908, 207482242207841))) = box27689_9_start := by decide +kernel

def box27689_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_start.bind (run row27689Orientation.signs 6 0x76b2b27676b26487b2764390))).map Grid.toRows)
def box27689_9_gram0_run0 : Option (Grid 12) := box27689_9_gram0_run0Rows.map Grid.ofRows
theorem box27689_9_gram0_run0_eq : (box27689_9_start.bind (run row27689Orientation.signs 6 0x76b2b27676b26487b2764390)) = box27689_9_gram0_run0 := by decide +kernel

theorem box27689_9_gram0_run : box27689_9_start.bind (run row27689Orientation.signs 6 0x76b2b27676b26487b2764390) = box27689_9_gram0_run0 :=
  box27689_9_gram0_run0_eq

def box27689_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram0_run0 0 0 1 7 (-114872357371954) false).map Grid.toRows)
def box27689_9_gram0_left : Option (Grid 12) := box27689_9_gram0_leftRows.map Grid.ofRows
theorem box27689_9_gram0_left_eq : splitChild? row27689Orientation.signs box27689_9_gram0_run0 0 0 1 7 (-114872357371954) false = box27689_9_gram0_left := by decide +kernel

def box27689_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram0_run0 0 0 1 7 (-114872357371954) true).map Grid.toRows)
def box27689_9_gram0_right : Option (Grid 12) := box27689_9_gram0_rightRows.map Grid.ofRows
theorem box27689_9_gram0_right_eq : splitChild? row27689Orientation.signs box27689_9_gram0_run0 0 0 1 7 (-114872357371954) true = box27689_9_gram0_right := by decide +kernel

theorem box27689_9_gram4_run : box27689_9_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram0_right

def box27689_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram0_right 0 0 3 7 (117528569079968) false).map Grid.toRows)
def box27689_9_gram4_left : Option (Grid 12) := box27689_9_gram4_leftRows.map Grid.ofRows
theorem box27689_9_gram4_left_eq : splitChild? row27689Orientation.signs box27689_9_gram0_right 0 0 3 7 (117528569079968) false = box27689_9_gram4_left := by decide +kernel

def box27689_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram0_right 0 0 3 7 (117528569079968) true).map Grid.toRows)
def box27689_9_gram4_right : Option (Grid 12) := box27689_9_gram4_rightRows.map Grid.ofRows
theorem box27689_9_gram4_right_eq : splitChild? row27689Orientation.signs box27689_9_gram0_right 0 0 3 7 (117528569079968) true = box27689_9_gram4_right := by decide +kernel

theorem box27689_9_gram5_run : box27689_9_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram4_left

def box27689_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram4_left 0 0 1 7 (-69094882116934) false).map Grid.toRows)
def box27689_9_gram5_left : Option (Grid 12) := box27689_9_gram5_leftRows.map Grid.ofRows
theorem box27689_9_gram5_left_eq : splitChild? row27689Orientation.signs box27689_9_gram4_left 0 0 1 7 (-69094882116934) false = box27689_9_gram5_left := by decide +kernel

def box27689_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram4_left 0 0 1 7 (-69094882116934) true).map Grid.toRows)
def box27689_9_gram5_right : Option (Grid 12) := box27689_9_gram5_rightRows.map Grid.ofRows
theorem box27689_9_gram5_right_eq : splitChild? row27689Orientation.signs box27689_9_gram4_left 0 0 1 7 (-69094882116934) true = box27689_9_gram5_right := by decide +kernel

theorem box27689_9_gram29_run : box27689_9_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram5_right

def box27689_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram5_right 0 0 3 7 (72551732516032) false).map Grid.toRows)
def box27689_9_gram29_left : Option (Grid 12) := box27689_9_gram29_leftRows.map Grid.ofRows
theorem box27689_9_gram29_left_eq : splitChild? row27689Orientation.signs box27689_9_gram5_right 0 0 3 7 (72551732516032) false = box27689_9_gram29_left := by decide +kernel

def box27689_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram5_right 0 0 3 7 (72551732516032) true).map Grid.toRows)
def box27689_9_gram29_right : Option (Grid 12) := box27689_9_gram29_rightRows.map Grid.ofRows
theorem box27689_9_gram29_right_eq : splitChild? row27689Orientation.signs box27689_9_gram5_right 0 0 3 7 (72551732516032) true = box27689_9_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
