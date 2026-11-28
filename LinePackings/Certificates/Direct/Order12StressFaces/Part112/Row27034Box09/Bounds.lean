module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27034_9_start : Option (Grid 12) := box27034_9_startRows.map Grid.ofRows
theorem box27034_9_start_eq : (some (angleStart row27034Pattern row27034Cuts (207112806300908, 207482242207841))) = box27034_9_start := by decide +kernel

def box27034_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051))).map Grid.toRows)
def box27034_9_gram0_run0 : Option (Grid 12) := box27034_9_gram0_run0Rows.map Grid.ofRows
theorem box27034_9_gram0_run0_eq : (box27034_9_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051)) = box27034_9_gram0_run0 := by decide +kernel

theorem box27034_9_gram0_run : box27034_9_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051) = box27034_9_gram0_run0 :=
  box27034_9_gram0_run0_eq

def box27034_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_run0 0 0 0 11 (19503586265755) false).map Grid.toRows)
def box27034_9_gram0_left : Option (Grid 12) := box27034_9_gram0_leftRows.map Grid.ofRows
theorem box27034_9_gram0_left_eq : splitChild? row27034Orientation.signs box27034_9_gram0_run0 0 0 0 11 (19503586265755) false = box27034_9_gram0_left := by decide +kernel

def box27034_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_run0 0 0 0 11 (19503586265755) true).map Grid.toRows)
def box27034_9_gram0_right : Option (Grid 12) := box27034_9_gram0_rightRows.map Grid.ofRows
theorem box27034_9_gram0_right_eq : splitChild? row27034Orientation.signs box27034_9_gram0_run0 0 0 0 11 (19503586265755) true = box27034_9_gram0_right := by decide +kernel

theorem box27034_9_gram1_run : box27034_9_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram0_left

def box27034_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_left 0 0 0 11 (-74485741705288) false).map Grid.toRows)
def box27034_9_gram1_left : Option (Grid 12) := box27034_9_gram1_leftRows.map Grid.ofRows
theorem box27034_9_gram1_left_eq : splitChild? row27034Orientation.signs box27034_9_gram0_left 0 0 0 11 (-74485741705288) false = box27034_9_gram1_left := by decide +kernel

def box27034_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_left 0 0 0 11 (-74485741705288) true).map Grid.toRows)
def box27034_9_gram1_right : Option (Grid 12) := box27034_9_gram1_rightRows.map Grid.ofRows
theorem box27034_9_gram1_right_eq : splitChild? row27034Orientation.signs box27034_9_gram0_left 0 0 0 11 (-74485741705288) true = box27034_9_gram1_right := by decide +kernel

theorem box27034_9_gram5_run : box27034_9_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram1_right

def box27034_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram1_right 0 0 4 6 (-115399824534878) false).map Grid.toRows)
def box27034_9_gram5_left : Option (Grid 12) := box27034_9_gram5_leftRows.map Grid.ofRows
theorem box27034_9_gram5_left_eq : splitChild? row27034Orientation.signs box27034_9_gram1_right 0 0 4 6 (-115399824534878) false = box27034_9_gram5_left := by decide +kernel

def box27034_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram1_right 0 0 4 6 (-115399824534878) true).map Grid.toRows)
def box27034_9_gram5_right : Option (Grid 12) := box27034_9_gram5_rightRows.map Grid.ofRows
theorem box27034_9_gram5_right_eq : splitChild? row27034Orientation.signs box27034_9_gram1_right 0 0 4 6 (-115399824534878) true = box27034_9_gram5_right := by decide +kernel

theorem box27034_9_gram126_run : box27034_9_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram0_right

def box27034_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_right 0 0 0 11 (113492914236798) false).map Grid.toRows)
def box27034_9_gram126_left : Option (Grid 12) := box27034_9_gram126_leftRows.map Grid.ofRows
theorem box27034_9_gram126_left_eq : splitChild? row27034Orientation.signs box27034_9_gram0_right 0 0 0 11 (113492914236798) false = box27034_9_gram126_left := by decide +kernel

def box27034_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram0_right 0 0 0 11 (113492914236798) true).map Grid.toRows)
def box27034_9_gram126_right : Option (Grid 12) := box27034_9_gram126_rightRows.map Grid.ofRows
theorem box27034_9_gram126_right_eq : splitChild? row27034Orientation.signs box27034_9_gram0_right 0 0 0 11 (113492914236798) true = box27034_9_gram126_right := by decide +kernel

theorem box27034_9_gram127_run : box27034_9_gram126_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram126_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram126_left

def box27034_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram126_left 0 0 0 6 (115399824534877) false).map Grid.toRows)
def box27034_9_gram127_left : Option (Grid 12) := box27034_9_gram127_leftRows.map Grid.ofRows
theorem box27034_9_gram127_left_eq : splitChild? row27034Orientation.signs box27034_9_gram126_left 0 0 0 6 (115399824534877) false = box27034_9_gram127_left := by decide +kernel

def box27034_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram126_left 0 0 0 6 (115399824534877) true).map Grid.toRows)
def box27034_9_gram127_right : Option (Grid 12) := box27034_9_gram127_rightRows.map Grid.ofRows
theorem box27034_9_gram127_right_eq : splitChild? row27034Orientation.signs box27034_9_gram126_left 0 0 0 6 (115399824534877) true = box27034_9_gram127_right := by decide +kernel

def box27034_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram127_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_9_gram219_run0 : Option (Grid 12) := box27034_9_gram219_run0Rows.map Grid.ofRows
theorem box27034_9_gram219_run0_eq : (box27034_9_gram127_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram219_run0 := by decide +kernel

theorem box27034_9_gram219_run : box27034_9_gram127_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram219_run0 :=
  box27034_9_gram219_run0_eq

def box27034_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram219_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
def box27034_9_gram219_left : Option (Grid 12) := box27034_9_gram219_leftRows.map Grid.ofRows
theorem box27034_9_gram219_left_eq : splitChild? row27034Orientation.signs box27034_9_gram219_run0 0 0 4 6 (-115399824534878) false = box27034_9_gram219_left := by decide +kernel

def box27034_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram219_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
def box27034_9_gram219_right : Option (Grid 12) := box27034_9_gram219_rightRows.map Grid.ofRows
theorem box27034_9_gram219_right_eq : splitChild? row27034Orientation.signs box27034_9_gram219_run0 0 0 4 6 (-115399824534878) true = box27034_9_gram219_right := by decide +kernel

theorem box27034_9_gram362_run : box27034_9_gram126_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram126_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram126_right

def box27034_9_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram126_right 0 0 0 6 (115399824534877) false).map Grid.toRows)
def box27034_9_gram362_left : Option (Grid 12) := box27034_9_gram362_leftRows.map Grid.ofRows
theorem box27034_9_gram362_left_eq : splitChild? row27034Orientation.signs box27034_9_gram126_right 0 0 0 6 (115399824534877) false = box27034_9_gram362_left := by decide +kernel

def box27034_9_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram126_right 0 0 0 6 (115399824534877) true).map Grid.toRows)
def box27034_9_gram362_right : Option (Grid 12) := box27034_9_gram362_rightRows.map Grid.ofRows
theorem box27034_9_gram362_right_eq : splitChild? row27034Orientation.signs box27034_9_gram126_right 0 0 0 6 (115399824534877) true = box27034_9_gram362_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
