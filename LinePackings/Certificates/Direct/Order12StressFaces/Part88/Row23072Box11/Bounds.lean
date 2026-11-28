module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23072_11_start : Option (Grid 12) := box23072_11_startRows.map Grid.ofRows
theorem box23072_11_start_eq : (some (angleStart row23072Pattern row23072Cuts (207851678114774, 208221114021707))) = box23072_11_start := by decide +kernel

def box23072_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_start.bind (run row23072Orientation.signs 10 0x8051502164902130321064a971852153a0623210))).map Grid.toRows)
def box23072_11_gram0_run0 : Option (Grid 12) := box23072_11_gram0_run0Rows.map Grid.ofRows
theorem box23072_11_gram0_run0_eq : (box23072_11_start.bind (run row23072Orientation.signs 10 0x8051502164902130321064a971852153a0623210)) = box23072_11_gram0_run0 := by decide +kernel

theorem box23072_11_gram0_run : box23072_11_start.bind (run row23072Orientation.signs 10 0x8051502164902130321064a971852153a0623210) = box23072_11_gram0_run0 :=
  box23072_11_gram0_run0_eq

def box23072_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram0_run0 0 0 1 11 (115052523533644) false).map Grid.toRows)
def box23072_11_gram0_left : Option (Grid 12) := box23072_11_gram0_leftRows.map Grid.ofRows
theorem box23072_11_gram0_left_eq : splitChild? row23072Orientation.signs box23072_11_gram0_run0 0 0 1 11 (115052523533644) false = box23072_11_gram0_left := by decide +kernel

def box23072_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram0_run0 0 0 1 11 (115052523533644) true).map Grid.toRows)
def box23072_11_gram0_right : Option (Grid 12) := box23072_11_gram0_rightRows.map Grid.ofRows
theorem box23072_11_gram0_right_eq : splitChild? row23072Orientation.signs box23072_11_gram0_run0 0 0 1 11 (115052523533644) true = box23072_11_gram0_right := by decide +kernel

def box23072_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23072_11_gram1_run0 : Option (Grid 12) := box23072_11_gram1_run0Rows.map Grid.ofRows
theorem box23072_11_gram1_run0_eq : (box23072_11_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23072_11_gram1_run0 := by decide +kernel

theorem box23072_11_gram1_run : box23072_11_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23072_11_gram1_run0 :=
  box23072_11_gram1_run0_eq

def box23072_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_run0 0 0 1 11 (70274246969371) false).map Grid.toRows)
def box23072_11_gram1_left : Option (Grid 12) := box23072_11_gram1_leftRows.map Grid.ofRows
theorem box23072_11_gram1_left_eq : splitChild? row23072Orientation.signs box23072_11_gram1_run0 0 0 1 11 (70274246969371) false = box23072_11_gram1_left := by decide +kernel

def box23072_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_run0 0 0 1 11 (70274246969371) true).map Grid.toRows)
def box23072_11_gram1_right : Option (Grid 12) := box23072_11_gram1_rightRows.map Grid.ofRows
theorem box23072_11_gram1_right_eq : splitChild? row23072Orientation.signs box23072_11_gram1_run0 0 0 1 11 (70274246969371) true = box23072_11_gram1_right := by decide +kernel

theorem box23072_11_gram13_run : box23072_11_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram1_right

def box23072_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_right 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box23072_11_gram13_left : Option (Grid 12) := box23072_11_gram13_leftRows.map Grid.ofRows
theorem box23072_11_gram13_left_eq : splitChild? row23072Orientation.signs box23072_11_gram1_right 0 0 0 5 (165254104200589) false = box23072_11_gram13_left := by decide +kernel

def box23072_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_right 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box23072_11_gram13_right : Option (Grid 12) := box23072_11_gram13_rightRows.map Grid.ofRows
theorem box23072_11_gram13_right_eq : splitChild? row23072Orientation.signs box23072_11_gram1_right 0 0 0 5 (165254104200589) true = box23072_11_gram13_right := by decide +kernel

theorem box23072_11_gram15_run : box23072_11_gram13_right.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram13_right :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram13_right

def box23072_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram13_right 0 0 1 11 (92663385251507) false).map Grid.toRows)
def box23072_11_gram15_left : Option (Grid 12) := box23072_11_gram15_leftRows.map Grid.ofRows
theorem box23072_11_gram15_left_eq : splitChild? row23072Orientation.signs box23072_11_gram13_right 0 0 1 11 (92663385251507) false = box23072_11_gram15_left := by decide +kernel

def box23072_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram13_right 0 0 1 11 (92663385251507) true).map Grid.toRows)
def box23072_11_gram15_right : Option (Grid 12) := box23072_11_gram15_rightRows.map Grid.ofRows
theorem box23072_11_gram15_right_eq : splitChild? row23072Orientation.signs box23072_11_gram13_right 0 0 1 11 (92663385251507) true = box23072_11_gram15_right := by decide +kernel

theorem box23072_11_gram25_run : box23072_11_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram15_right

def box23072_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram15_right 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box23072_11_gram25_left : Option (Grid 12) := box23072_11_gram25_leftRows.map Grid.ofRows
theorem box23072_11_gram25_left_eq : splitChild? row23072Orientation.signs box23072_11_gram15_right 0 0 0 5 (186737609111148) false = box23072_11_gram25_left := by decide +kernel

def box23072_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram15_right 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box23072_11_gram25_right : Option (Grid 12) := box23072_11_gram25_rightRows.map Grid.ofRows
theorem box23072_11_gram25_right_eq : splitChild? row23072Orientation.signs box23072_11_gram15_right 0 0 0 5 (186737609111148) true = box23072_11_gram25_right := by decide +kernel

def box23072_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram0_right.bind (run row23072Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23072_11_gram50_run0 : Option (Grid 12) := box23072_11_gram50_run0Rows.map Grid.ofRows
theorem box23072_11_gram50_run0_eq : (box23072_11_gram0_right.bind (run row23072Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153)) = box23072_11_gram50_run0 := by decide +kernel

theorem box23072_11_gram50_run : box23072_11_gram0_right.bind (run row23072Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153) = box23072_11_gram50_run0 :=
  box23072_11_gram50_run0_eq

def box23072_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram50_run0 0 0 1 11 (159830800097917) false).map Grid.toRows)
def box23072_11_gram50_left : Option (Grid 12) := box23072_11_gram50_leftRows.map Grid.ofRows
theorem box23072_11_gram50_left_eq : splitChild? row23072Orientation.signs box23072_11_gram50_run0 0 0 1 11 (159830800097917) false = box23072_11_gram50_left := by decide +kernel

def box23072_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram50_run0 0 0 1 11 (159830800097917) true).map Grid.toRows)
def box23072_11_gram50_right : Option (Grid 12) := box23072_11_gram50_rightRows.map Grid.ofRows
theorem box23072_11_gram50_right_eq : splitChild? row23072Orientation.signs box23072_11_gram50_run0 0 0 1 11 (159830800097917) true = box23072_11_gram50_right := by decide +kernel

theorem box23072_11_gram51_run : box23072_11_gram50_left.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram50_left :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram50_left

def box23072_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram50_left 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box23072_11_gram51_left : Option (Grid 12) := box23072_11_gram51_leftRows.map Grid.ofRows
theorem box23072_11_gram51_left_eq : splitChild? row23072Orientation.signs box23072_11_gram50_left 0 0 0 5 (165254104200589) false = box23072_11_gram51_left := by decide +kernel

def box23072_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram50_left 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box23072_11_gram51_right : Option (Grid 12) := box23072_11_gram51_rightRows.map Grid.ofRows
theorem box23072_11_gram51_right_eq : splitChild? row23072Orientation.signs box23072_11_gram50_left 0 0 0 5 (165254104200589) true = box23072_11_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
