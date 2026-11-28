module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27689_12_start : Option (Grid 12) := box27689_12_startRows.map Grid.ofRows
theorem box27689_12_start_eq : (some (angleStart row27689Pattern row27689Cuts (208221114021707, 208590549928640))) = box27689_12_start := by decide +kernel

def box27689_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_start.bind (run row27689Orientation.signs 7 0x76b2b27676b2b27676b2b27664b7))).map Grid.toRows)
def box27689_12_gram0_run0 : Option (Grid 12) := box27689_12_gram0_run0Rows.map Grid.ofRows
theorem box27689_12_gram0_run0_eq : (box27689_12_start.bind (run row27689Orientation.signs 7 0x76b2b27676b2b27676b2b27664b7)) = box27689_12_gram0_run0 := by decide +kernel

theorem box27689_12_gram0_run : box27689_12_start.bind (run row27689Orientation.signs 7 0x76b2b27676b2b27676b2b27664b7) = box27689_12_gram0_run0 :=
  box27689_12_gram0_run0_eq

def box27689_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram0_run0 0 0 3 7 (119621583717204) false).map Grid.toRows)
def box27689_12_gram0_left : Option (Grid 12) := box27689_12_gram0_leftRows.map Grid.ofRows
theorem box27689_12_gram0_left_eq : splitChild? row27689Orientation.signs box27689_12_gram0_run0 0 0 3 7 (119621583717204) false = box27689_12_gram0_left := by decide +kernel

def box27689_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram0_run0 0 0 3 7 (119621583717204) true).map Grid.toRows)
def box27689_12_gram0_right : Option (Grid 12) := box27689_12_gram0_rightRows.map Grid.ofRows
theorem box27689_12_gram0_right_eq : splitChild? row27689Orientation.signs box27689_12_gram0_run0 0 0 3 7 (119621583717204) true = box27689_12_gram0_right := by decide +kernel

theorem box27689_12_gram1_run : box27689_12_gram0_left.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram0_left :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram0_left

def box27689_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram0_left 0 0 1 7 (-115134239152676) false).map Grid.toRows)
def box27689_12_gram1_left : Option (Grid 12) := box27689_12_gram1_leftRows.map Grid.ofRows
theorem box27689_12_gram1_left_eq : splitChild? row27689Orientation.signs box27689_12_gram0_left 0 0 1 7 (-115134239152676) false = box27689_12_gram1_left := by decide +kernel

def box27689_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram0_left 0 0 1 7 (-115134239152676) true).map Grid.toRows)
def box27689_12_gram1_right : Option (Grid 12) := box27689_12_gram1_rightRows.map Grid.ofRows
theorem box27689_12_gram1_right_eq : splitChild? row27689Orientation.signs box27689_12_gram0_left 0 0 1 7 (-115134239152676) true = box27689_12_gram1_right := by decide +kernel

theorem box27689_12_gram3_run : box27689_12_gram1_right.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram1_right :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram1_right

def box27689_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram1_right 0 0 3 7 (75137100611486) false).map Grid.toRows)
def box27689_12_gram3_left : Option (Grid 12) := box27689_12_gram3_leftRows.map Grid.ofRows
theorem box27689_12_gram3_left_eq : splitChild? row27689Orientation.signs box27689_12_gram1_right 0 0 3 7 (75137100611486) false = box27689_12_gram3_left := by decide +kernel

def box27689_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram1_right 0 0 3 7 (75137100611486) true).map Grid.toRows)
def box27689_12_gram3_right : Option (Grid 12) := box27689_12_gram3_rightRows.map Grid.ofRows
theorem box27689_12_gram3_right_eq : splitChild? row27689Orientation.signs box27689_12_gram1_right 0 0 3 7 (75137100611486) true = box27689_12_gram3_right := by decide +kernel

theorem box27689_12_gram4_run : box27689_12_gram3_left.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram3_left :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram3_left

def box27689_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram3_left 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27689_12_gram4_left : Option (Grid 12) := box27689_12_gram4_leftRows.map Grid.ofRows
theorem box27689_12_gram4_left_eq : splitChild? row27689Orientation.signs box27689_12_gram3_left 0 0 1 7 (-70861200318567) false = box27689_12_gram4_left := by decide +kernel

def box27689_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram3_left 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27689_12_gram4_right : Option (Grid 12) := box27689_12_gram4_rightRows.map Grid.ofRows
theorem box27689_12_gram4_right_eq : splitChild? row27689Orientation.signs box27689_12_gram3_left 0 0 1 7 (-70861200318567) true = box27689_12_gram4_right := by decide +kernel

def box27689_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram4_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
def box27689_12_gram5_run0 : Option (Grid 12) := box27689_12_gram5_run0Rows.map Grid.ofRows
theorem box27689_12_gram5_run0_eq : (box27689_12_gram4_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_12_gram5_run0 := by decide +kernel

theorem box27689_12_gram5_run : box27689_12_gram4_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_12_gram5_run0 :=
  box27689_12_gram5_run0_eq

def box27689_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram5_run0 0 0 3 7 (52894859058627) false).map Grid.toRows)
def box27689_12_gram5_left : Option (Grid 12) := box27689_12_gram5_leftRows.map Grid.ofRows
theorem box27689_12_gram5_left_eq : splitChild? row27689Orientation.signs box27689_12_gram5_run0 0 0 3 7 (52894859058627) false = box27689_12_gram5_left := by decide +kernel

def box27689_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram5_run0 0 0 3 7 (52894859058627) true).map Grid.toRows)
def box27689_12_gram5_right : Option (Grid 12) := box27689_12_gram5_rightRows.map Grid.ofRows
theorem box27689_12_gram5_right_eq : splitChild? row27689Orientation.signs box27689_12_gram5_run0 0 0 3 7 (52894859058627) true = box27689_12_gram5_right := by decide +kernel

def box27689_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram4_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
def box27689_12_gram32_run0 : Option (Grid 12) := box27689_12_gram32_run0Rows.map Grid.ofRows
theorem box27689_12_gram32_run0_eq : (box27689_12_gram4_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_12_gram32_run0 := by decide +kernel

theorem box27689_12_gram32_run : box27689_12_gram4_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_12_gram32_run0 :=
  box27689_12_gram32_run0_eq

def box27689_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram32_run0 0 0 3 7 (52894859058627) false).map Grid.toRows)
def box27689_12_gram32_left : Option (Grid 12) := box27689_12_gram32_leftRows.map Grid.ofRows
theorem box27689_12_gram32_left_eq : splitChild? row27689Orientation.signs box27689_12_gram32_run0 0 0 3 7 (52894859058627) false = box27689_12_gram32_left := by decide +kernel

def box27689_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram32_run0 0 0 3 7 (52894859058627) true).map Grid.toRows)
def box27689_12_gram32_right : Option (Grid 12) := box27689_12_gram32_rightRows.map Grid.ofRows
theorem box27689_12_gram32_right_eq : splitChild? row27689Orientation.signs box27689_12_gram32_run0 0 0 3 7 (52894859058627) true = box27689_12_gram32_right := by decide +kernel

theorem box27689_12_gram69_run : box27689_12_gram3_right.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram3_right :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram3_right

def box27689_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram3_right 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27689_12_gram69_left : Option (Grid 12) := box27689_12_gram69_leftRows.map Grid.ofRows
theorem box27689_12_gram69_left_eq : splitChild? row27689Orientation.signs box27689_12_gram3_right 0 0 1 7 (-70861200318567) false = box27689_12_gram69_left := by decide +kernel

def box27689_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram3_right 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27689_12_gram69_right : Option (Grid 12) := box27689_12_gram69_rightRows.map Grid.ofRows
theorem box27689_12_gram69_right_eq : splitChild? row27689Orientation.signs box27689_12_gram3_right 0 0 1 7 (-70861200318567) true = box27689_12_gram69_right := by decide +kernel

theorem box27689_12_gram75_run : box27689_12_gram69_right.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram69_right :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram69_right

def box27689_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram69_right 0 0 3 7 (97379342164345) false).map Grid.toRows)
def box27689_12_gram75_left : Option (Grid 12) := box27689_12_gram75_leftRows.map Grid.ofRows
theorem box27689_12_gram75_left_eq : splitChild? row27689Orientation.signs box27689_12_gram69_right 0 0 3 7 (97379342164345) false = box27689_12_gram75_left := by decide +kernel

def box27689_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram69_right 0 0 3 7 (97379342164345) true).map Grid.toRows)
def box27689_12_gram75_right : Option (Grid 12) := box27689_12_gram75_rightRows.map Grid.ofRows
theorem box27689_12_gram75_right_eq : splitChild? row27689Orientation.signs box27689_12_gram69_right 0 0 3 7 (97379342164345) true = box27689_12_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
