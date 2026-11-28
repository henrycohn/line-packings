module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box12134_9_start : Option (Grid 12) := box12134_9_startRows.map Grid.ofRows
theorem box12134_9_start_eq : (some (angleStart row12134Pattern row12134Cuts (207112806300908, 207482242207841))) = box12134_9_start := by decide +kernel

def box12134_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_start.bind (run row12134Orientation.signs 12 0x3210213032102130321095b865b2a8b596b586b59285b765))).map Grid.toRows)
def box12134_9_gram0_run0 : Option (Grid 12) := box12134_9_gram0_run0Rows.map Grid.ofRows
theorem box12134_9_gram0_run0_eq : (box12134_9_start.bind (run row12134Orientation.signs 12 0x3210213032102130321095b865b2a8b596b586b59285b765)) = box12134_9_gram0_run0 := by decide +kernel

theorem box12134_9_gram0_run : box12134_9_start.bind (run row12134Orientation.signs 12 0x3210213032102130321095b865b2a8b596b586b59285b765) = box12134_9_gram0_run0 :=
  box12134_9_gram0_run0_eq

def box12134_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram0_run0 0 0 3 9 (115399824534877) false).map Grid.toRows)
def box12134_9_gram0_left : Option (Grid 12) := box12134_9_gram0_leftRows.map Grid.ofRows
theorem box12134_9_gram0_left_eq : splitChild? row12134Orientation.signs box12134_9_gram0_run0 0 0 3 9 (115399824534877) false = box12134_9_gram0_left := by decide +kernel

def box12134_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram0_run0 0 0 3 9 (115399824534877) true).map Grid.toRows)
def box12134_9_gram0_right : Option (Grid 12) := box12134_9_gram0_rightRows.map Grid.ofRows
theorem box12134_9_gram0_right_eq : splitChild? row12134Orientation.signs box12134_9_gram0_run0 0 0 3 9 (115399824534877) true = box12134_9_gram0_right := by decide +kernel

theorem box12134_9_gram1_run : box12134_9_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram0_left

def box12134_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram0_left 0 0 3 10 (-115399824534878) false).map Grid.toRows)
def box12134_9_gram1_left : Option (Grid 12) := box12134_9_gram1_leftRows.map Grid.ofRows
theorem box12134_9_gram1_left_eq : splitChild? row12134Orientation.signs box12134_9_gram0_left 0 0 3 10 (-115399824534878) false = box12134_9_gram1_left := by decide +kernel

def box12134_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram0_left 0 0 3 10 (-115399824534878) true).map Grid.toRows)
def box12134_9_gram1_right : Option (Grid 12) := box12134_9_gram1_rightRows.map Grid.ofRows
theorem box12134_9_gram1_right_eq : splitChild? row12134Orientation.signs box12134_9_gram0_left 0 0 3 10 (-115399824534878) true = box12134_9_gram1_right := by decide +kernel

theorem box12134_9_gram37_run : box12134_9_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram1_right

def box12134_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram1_right 0 0 9 10 (115399824534877) false).map Grid.toRows)
def box12134_9_gram37_left : Option (Grid 12) := box12134_9_gram37_leftRows.map Grid.ofRows
theorem box12134_9_gram37_left_eq : splitChild? row12134Orientation.signs box12134_9_gram1_right 0 0 9 10 (115399824534877) false = box12134_9_gram37_left := by decide +kernel

def box12134_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram1_right 0 0 9 10 (115399824534877) true).map Grid.toRows)
def box12134_9_gram37_right : Option (Grid 12) := box12134_9_gram37_rightRows.map Grid.ofRows
theorem box12134_9_gram37_right_eq : splitChild? row12134Orientation.signs box12134_9_gram1_right 0 0 9 10 (115399824534877) true = box12134_9_gram37_right := by decide +kernel

def box12134_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram0_right.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
def box12134_9_gram110_run0 : Option (Grid 12) := box12134_9_gram110_run0Rows.map Grid.ofRows
theorem box12134_9_gram110_run0_eq : (box12134_9_gram0_right.bind (run row12134Orientation.signs 1 0x5398)) = box12134_9_gram110_run0 := by decide +kernel

theorem box12134_9_gram110_run : box12134_9_gram0_right.bind (run row12134Orientation.signs 1 0x5398) = box12134_9_gram110_run0 :=
  box12134_9_gram110_run0_eq

def box12134_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram110_run0 0 0 3 10 (-115399824534878) false).map Grid.toRows)
def box12134_9_gram110_left : Option (Grid 12) := box12134_9_gram110_leftRows.map Grid.ofRows
theorem box12134_9_gram110_left_eq : splitChild? row12134Orientation.signs box12134_9_gram110_run0 0 0 3 10 (-115399824534878) false = box12134_9_gram110_left := by decide +kernel

def box12134_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram110_run0 0 0 3 10 (-115399824534878) true).map Grid.toRows)
def box12134_9_gram110_right : Option (Grid 12) := box12134_9_gram110_rightRows.map Grid.ofRows
theorem box12134_9_gram110_right_eq : splitChild? row12134Orientation.signs box12134_9_gram110_run0 0 0 3 10 (-115399824534878) true = box12134_9_gram110_right := by decide +kernel

theorem box12134_9_gram142_run : box12134_9_gram110_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram110_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram110_right

def box12134_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram110_right 0 0 9 10 (115399824534877) false).map Grid.toRows)
def box12134_9_gram142_left : Option (Grid 12) := box12134_9_gram142_leftRows.map Grid.ofRows
theorem box12134_9_gram142_left_eq : splitChild? row12134Orientation.signs box12134_9_gram110_right 0 0 9 10 (115399824534877) false = box12134_9_gram142_left := by decide +kernel

def box12134_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram110_right 0 0 9 10 (115399824534877) true).map Grid.toRows)
def box12134_9_gram142_right : Option (Grid 12) := box12134_9_gram142_rightRows.map Grid.ofRows
theorem box12134_9_gram142_right_eq : splitChild? row12134Orientation.signs box12134_9_gram110_right 0 0 9 10 (115399824534877) true = box12134_9_gram142_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
