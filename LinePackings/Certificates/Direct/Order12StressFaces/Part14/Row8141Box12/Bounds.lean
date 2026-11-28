module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box8141_12_start : Option (Grid 12) := box8141_12_startRows.map Grid.ofRows
theorem box8141_12_start_eq : (some (angleStart row8141Pattern row8141Cuts (208221114021707, 208590549928640))) = box8141_12_start := by decide +kernel

def box8141_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_start.bind (run row8141Orientation.signs 12 0x4021b398839785ba87b9a9b8b49872949674a17491429042))).map Grid.toRows)
def box8141_12_gram0_run0 : Option (Grid 12) := box8141_12_gram0_run0Rows.map Grid.ofRows
theorem box8141_12_gram0_run0_eq : (box8141_12_start.bind (run row8141Orientation.signs 12 0x4021b398839785ba87b9a9b8b49872949674a17491429042)) = box8141_12_gram0_run0 := by decide +kernel

theorem box8141_12_gram0_run : box8141_12_start.bind (run row8141Orientation.signs 12 0x4021b398839785ba87b9a9b8b49872949674a17491429042) = box8141_12_gram0_run0 :=
  box8141_12_gram0_run0_eq

def box8141_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram0_run0 0 0 1 9 (122804373867251) false).map Grid.toRows)
def box8141_12_gram0_left : Option (Grid 12) := box8141_12_gram0_leftRows.map Grid.ofRows
theorem box8141_12_gram0_left_eq : splitChild? row8141Orientation.signs box8141_12_gram0_run0 0 0 1 9 (122804373867251) false = box8141_12_gram0_left := by decide +kernel

def box8141_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram0_run0 0 0 1 9 (122804373867251) true).map Grid.toRows)
def box8141_12_gram0_right : Option (Grid 12) := box8141_12_gram0_rightRows.map Grid.ofRows
theorem box8141_12_gram0_right_eq : splitChild? row8141Orientation.signs box8141_12_gram0_run0 0 0 1 9 (122804373867251) true = box8141_12_gram0_right := by decide +kernel

def box8141_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram0_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9))).map Grid.toRows)
def box8141_12_gram1_run0 : Option (Grid 12) := box8141_12_gram1_run0Rows.map Grid.ofRows
theorem box8141_12_gram1_run0_eq : (box8141_12_gram0_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9)) = box8141_12_gram1_run0 := by decide +kernel

theorem box8141_12_gram1_run : box8141_12_gram0_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9) = box8141_12_gram1_run0 :=
  box8141_12_gram1_run0_eq

def box8141_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram1_run0 0 0 1 7 (81729521514790) false).map Grid.toRows)
def box8141_12_gram1_left : Option (Grid 12) := box8141_12_gram1_leftRows.map Grid.ofRows
theorem box8141_12_gram1_left_eq : splitChild? row8141Orientation.signs box8141_12_gram1_run0 0 0 1 7 (81729521514790) false = box8141_12_gram1_left := by decide +kernel

def box8141_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram1_run0 0 0 1 7 (81729521514790) true).map Grid.toRows)
def box8141_12_gram1_right : Option (Grid 12) := box8141_12_gram1_rightRows.map Grid.ofRows
theorem box8141_12_gram1_right_eq : splitChild? row8141Orientation.signs box8141_12_gram1_run0 0 0 1 7 (81729521514790) true = box8141_12_gram1_right := by decide +kernel

theorem box8141_12_gram38_run : box8141_12_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram0_right

def box8141_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram0_right 0 0 1 7 (75548824609992) false).map Grid.toRows)
def box8141_12_gram38_left : Option (Grid 12) := box8141_12_gram38_leftRows.map Grid.ofRows
theorem box8141_12_gram38_left_eq : splitChild? row8141Orientation.signs box8141_12_gram0_right 0 0 1 7 (75548824609992) false = box8141_12_gram38_left := by decide +kernel

def box8141_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram0_right 0 0 1 7 (75548824609992) true).map Grid.toRows)
def box8141_12_gram38_right : Option (Grid 12) := box8141_12_gram38_rightRows.map Grid.ofRows
theorem box8141_12_gram38_right_eq : splitChild? row8141Orientation.signs box8141_12_gram0_right 0 0 1 7 (75548824609992) true = box8141_12_gram38_right := by decide +kernel

def box8141_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram38_left.bind (run row8141Orientation.signs 2 0x76b93210))).map Grid.toRows)
def box8141_12_gram39_run0 : Option (Grid 12) := box8141_12_gram39_run0Rows.map Grid.ofRows
theorem box8141_12_gram39_run0_eq : (box8141_12_gram38_left.bind (run row8141Orientation.signs 2 0x76b93210)) = box8141_12_gram39_run0 := by decide +kernel

theorem box8141_12_gram39_run : box8141_12_gram38_left.bind (run row8141Orientation.signs 2 0x76b93210) = box8141_12_gram39_run0 :=
  box8141_12_gram39_run0_eq

def box8141_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram39_run0 0 0 1 9 (163242345344072) false).map Grid.toRows)
def box8141_12_gram39_left : Option (Grid 12) := box8141_12_gram39_leftRows.map Grid.ofRows
theorem box8141_12_gram39_left_eq : splitChild? row8141Orientation.signs box8141_12_gram39_run0 0 0 1 9 (163242345344072) false = box8141_12_gram39_left := by decide +kernel

def box8141_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram39_run0 0 0 1 9 (163242345344072) true).map Grid.toRows)
def box8141_12_gram39_right : Option (Grid 12) := box8141_12_gram39_rightRows.map Grid.ofRows
theorem box8141_12_gram39_right_eq : splitChild? row8141Orientation.signs box8141_12_gram39_run0 0 0 1 9 (163242345344072) true = box8141_12_gram39_right := by decide +kernel

def box8141_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram39_left.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_12_gram40_run0 : Option (Grid 12) := box8141_12_gram40_run0Rows.map Grid.ofRows
theorem box8141_12_gram40_run0_eq : (box8141_12_gram39_left.bind (run row8141Orientation.signs 1 0x5194)) = box8141_12_gram40_run0 := by decide +kernel

theorem box8141_12_gram40_run : box8141_12_gram39_left.bind (run row8141Orientation.signs 1 0x5194) = box8141_12_gram40_run0 :=
  box8141_12_gram40_run0_eq

def box8141_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram40_run0 0 0 1 7 (51068493047225) false).map Grid.toRows)
def box8141_12_gram40_left : Option (Grid 12) := box8141_12_gram40_leftRows.map Grid.ofRows
theorem box8141_12_gram40_left_eq : splitChild? row8141Orientation.signs box8141_12_gram40_run0 0 0 1 7 (51068493047225) false = box8141_12_gram40_left := by decide +kernel

def box8141_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram40_run0 0 0 1 7 (51068493047225) true).map Grid.toRows)
def box8141_12_gram40_right : Option (Grid 12) := box8141_12_gram40_rightRows.map Grid.ofRows
theorem box8141_12_gram40_right_eq : splitChild? row8141Orientation.signs box8141_12_gram40_run0 0 0 1 7 (51068493047225) true = box8141_12_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
