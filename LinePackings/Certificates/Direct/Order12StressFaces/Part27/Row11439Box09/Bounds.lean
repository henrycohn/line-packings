module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box11439_9_start : Option (Grid 12) := box11439_9_startRows.map Grid.ofRows
theorem box11439_9_start_eq : (some (angleStart row11439Pattern row11439Cuts (207112806300908, 207482242207841))) = box11439_9_start := by decide +kernel

def box11439_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_start.bind (run row11439Orientation.signs 6 0x213040313270425363724371))).map Grid.toRows)
def box11439_9_gram0_run0 : Option (Grid 12) := box11439_9_gram0_run0Rows.map Grid.ofRows
theorem box11439_9_gram0_run0_eq : (box11439_9_start.bind (run row11439Orientation.signs 6 0x213040313270425363724371)) = box11439_9_gram0_run0 := by decide +kernel

theorem box11439_9_gram0_run : box11439_9_start.bind (run row11439Orientation.signs 6 0x213040313270425363724371) = box11439_9_gram0_run0 :=
  box11439_9_gram0_run0_eq

def box11439_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram0_run0 0 0 3 5 (-115399824534878) false).map Grid.toRows)
def box11439_9_gram0_left : Option (Grid 12) := box11439_9_gram0_leftRows.map Grid.ofRows
theorem box11439_9_gram0_left_eq : splitChild? row11439Orientation.signs box11439_9_gram0_run0 0 0 3 5 (-115399824534878) false = box11439_9_gram0_left := by decide +kernel

def box11439_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram0_run0 0 0 3 5 (-115399824534878) true).map Grid.toRows)
def box11439_9_gram0_right : Option (Grid 12) := box11439_9_gram0_rightRows.map Grid.ofRows
theorem box11439_9_gram0_right_eq : splitChild? row11439Orientation.signs box11439_9_gram0_run0 0 0 3 5 (-115399824534878) true = box11439_9_gram0_right := by decide +kernel

theorem box11439_9_gram4_run : box11439_9_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram0_right

def box11439_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram0_right 0 0 3 10 (-115399824534878) false).map Grid.toRows)
def box11439_9_gram4_left : Option (Grid 12) := box11439_9_gram4_leftRows.map Grid.ofRows
theorem box11439_9_gram4_left_eq : splitChild? row11439Orientation.signs box11439_9_gram0_right 0 0 3 10 (-115399824534878) false = box11439_9_gram4_left := by decide +kernel

def box11439_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram0_right 0 0 3 10 (-115399824534878) true).map Grid.toRows)
def box11439_9_gram4_right : Option (Grid 12) := box11439_9_gram4_rightRows.map Grid.ofRows
theorem box11439_9_gram4_right_eq : splitChild? row11439Orientation.signs box11439_9_gram0_right 0 0 3 10 (-115399824534878) true = box11439_9_gram4_right := by decide +kernel

def box11439_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram4_left.bind (run row11439Orientation.signs 1 0x93a8))).map Grid.toRows)
def box11439_9_gram5_run0 : Option (Grid 12) := box11439_9_gram5_run0Rows.map Grid.ofRows
theorem box11439_9_gram5_run0_eq : (box11439_9_gram4_left.bind (run row11439Orientation.signs 1 0x93a8)) = box11439_9_gram5_run0 := by decide +kernel

theorem box11439_9_gram5_run : box11439_9_gram4_left.bind (run row11439Orientation.signs 1 0x93a8) = box11439_9_gram5_run0 :=
  box11439_9_gram5_run0_eq

def box11439_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram5_run0 0 0 0 5 (113417175218204) false).map Grid.toRows)
def box11439_9_gram5_left : Option (Grid 12) := box11439_9_gram5_leftRows.map Grid.ofRows
theorem box11439_9_gram5_left_eq : splitChild? row11439Orientation.signs box11439_9_gram5_run0 0 0 0 5 (113417175218204) false = box11439_9_gram5_left := by decide +kernel

def box11439_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram5_run0 0 0 0 5 (113417175218204) true).map Grid.toRows)
def box11439_9_gram5_right : Option (Grid 12) := box11439_9_gram5_rightRows.map Grid.ofRows
theorem box11439_9_gram5_right_eq : splitChild? row11439Orientation.signs box11439_9_gram5_run0 0 0 0 5 (113417175218204) true = box11439_9_gram5_right := by decide +kernel

theorem box11439_9_gram6_run : box11439_9_gram5_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram5_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram5_left

def box11439_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram5_left 0 0 3 5 (-69358615698396) false).map Grid.toRows)
def box11439_9_gram6_left : Option (Grid 12) := box11439_9_gram6_leftRows.map Grid.ofRows
theorem box11439_9_gram6_left_eq : splitChild? row11439Orientation.signs box11439_9_gram5_left 0 0 3 5 (-69358615698396) false = box11439_9_gram6_left := by decide +kernel

def box11439_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram5_left 0 0 3 5 (-69358615698396) true).map Grid.toRows)
def box11439_9_gram6_right : Option (Grid 12) := box11439_9_gram6_rightRows.map Grid.ofRows
theorem box11439_9_gram6_right_eq : splitChild? row11439Orientation.signs box11439_9_gram5_left 0 0 3 5 (-69358615698396) true = box11439_9_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
