module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30664_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30664_11_start : Option (Grid 12) := box30664_11_startRows.map Grid.ofRows
theorem box30664_11_start_eq : (some (angleStart row30664Pattern row30664Cuts (208959985835573, 209329421742506))) = box30664_11_start := by decide +kernel

def box30664_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_start.bind (run row30664Orientation.signs 4 0xb9a67042a6b853a8))).map Grid.toRows)
def box30664_11_gram0_run0 : Option (Grid 12) := box30664_11_gram0_run0Rows.map Grid.ofRows
theorem box30664_11_gram0_run0_eq : (box30664_11_start.bind (run row30664Orientation.signs 4 0xb9a67042a6b853a8)) = box30664_11_gram0_run0 := by decide +kernel

theorem box30664_11_gram0_run : box30664_11_start.bind (run row30664Orientation.signs 4 0xb9a67042a6b853a8) = box30664_11_gram0_run0 :=
  box30664_11_gram0_run0_eq

def box30664_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram0_run0 0 0 6 7 (119053892000608) false).map Grid.toRows)
def box30664_11_gram0_left : Option (Grid 12) := box30664_11_gram0_leftRows.map Grid.ofRows
theorem box30664_11_gram0_left_eq : splitChild? row30664Orientation.signs box30664_11_gram0_run0 0 0 6 7 (119053892000608) false = box30664_11_gram0_left := by decide +kernel

def box30664_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram0_run0 0 0 6 7 (119053892000608) true).map Grid.toRows)
def box30664_11_gram0_right : Option (Grid 12) := box30664_11_gram0_rightRows.map Grid.ofRows
theorem box30664_11_gram0_right_eq : splitChild? row30664Orientation.signs box30664_11_gram0_run0 0 0 6 7 (119053892000608) true = box30664_11_gram0_right := by decide +kernel

theorem box30664_11_gram1_run : box30664_11_gram0_left.bind (run row30664Orientation.signs 0 0x0) = box30664_11_gram0_left :=
  run_from_zero row30664Orientation.signs 0 box30664_11_gram0_left

def box30664_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram0_left 0 0 9 11 (-131381825149904) false).map Grid.toRows)
def box30664_11_gram1_left : Option (Grid 12) := box30664_11_gram1_leftRows.map Grid.ofRows
theorem box30664_11_gram1_left_eq : splitChild? row30664Orientation.signs box30664_11_gram0_left 0 0 9 11 (-131381825149904) false = box30664_11_gram1_left := by decide +kernel

def box30664_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram0_left 0 0 9 11 (-131381825149904) true).map Grid.toRows)
def box30664_11_gram1_right : Option (Grid 12) := box30664_11_gram1_rightRows.map Grid.ofRows
theorem box30664_11_gram1_right_eq : splitChild? row30664Orientation.signs box30664_11_gram0_left 0 0 9 11 (-131381825149904) true = box30664_11_gram1_right := by decide +kernel

theorem box30664_11_gram2_run : box30664_11_gram1_left.bind (run row30664Orientation.signs 0 0x0) = box30664_11_gram1_left :=
  run_from_zero row30664Orientation.signs 0 box30664_11_gram1_left

def box30664_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram1_left 0 0 6 7 (73916127129659) false).map Grid.toRows)
def box30664_11_gram2_left : Option (Grid 12) := box30664_11_gram2_leftRows.map Grid.ofRows
theorem box30664_11_gram2_left_eq : splitChild? row30664Orientation.signs box30664_11_gram1_left 0 0 6 7 (73916127129659) false = box30664_11_gram2_left := by decide +kernel

def box30664_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram1_left 0 0 6 7 (73916127129659) true).map Grid.toRows)
def box30664_11_gram2_right : Option (Grid 12) := box30664_11_gram2_rightRows.map Grid.ofRows
theorem box30664_11_gram2_right_eq : splitChild? row30664Orientation.signs box30664_11_gram1_left 0 0 6 7 (73916127129659) true = box30664_11_gram2_right := by decide +kernel

def box30664_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram2_right.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
def box30664_11_gram4_run0 : Option (Grid 12) := box30664_11_gram4_run0Rows.map Grid.ofRows
theorem box30664_11_gram4_run0_eq : (box30664_11_gram2_right.bind (run row30664Orientation.signs 1 0xb276)) = box30664_11_gram4_run0 := by decide +kernel

theorem box30664_11_gram4_run : box30664_11_gram2_right.bind (run row30664Orientation.signs 1 0xb276) = box30664_11_gram4_run0 :=
  box30664_11_gram4_run0_eq

def box30664_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram4_run0 0 0 9 11 (-170355623446205) false).map Grid.toRows)
def box30664_11_gram4_left : Option (Grid 12) := box30664_11_gram4_leftRows.map Grid.ofRows
theorem box30664_11_gram4_left_eq : splitChild? row30664Orientation.signs box30664_11_gram4_run0 0 0 9 11 (-170355623446205) false = box30664_11_gram4_left := by decide +kernel

def box30664_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram4_run0 0 0 9 11 (-170355623446205) true).map Grid.toRows)
def box30664_11_gram4_right : Option (Grid 12) := box30664_11_gram4_rightRows.map Grid.ofRows
theorem box30664_11_gram4_right_eq : splitChild? row30664Orientation.signs box30664_11_gram4_run0 0 0 9 11 (-170355623446205) true = box30664_11_gram4_right := by decide +kernel

def box30664_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596))).map Grid.toRows)
def box30664_11_gram5_run0 : Option (Grid 12) := box30664_11_gram5_run0Rows.map Grid.ofRows
theorem box30664_11_gram5_run0_eq : (box30664_11_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596)) = box30664_11_gram5_run0 := by decide +kernel

theorem box30664_11_gram5_run : box30664_11_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596) = box30664_11_gram5_run0 :=
  box30664_11_gram5_run0_eq

def box30664_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram5_run0 0 0 6 7 (96485009565133) false).map Grid.toRows)
def box30664_11_gram5_left : Option (Grid 12) := box30664_11_gram5_leftRows.map Grid.ofRows
theorem box30664_11_gram5_left_eq : splitChild? row30664Orientation.signs box30664_11_gram5_run0 0 0 6 7 (96485009565133) false = box30664_11_gram5_left := by decide +kernel

def box30664_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram5_run0 0 0 6 7 (96485009565133) true).map Grid.toRows)
def box30664_11_gram5_right : Option (Grid 12) := box30664_11_gram5_rightRows.map Grid.ofRows
theorem box30664_11_gram5_right_eq : splitChild? row30664Orientation.signs box30664_11_gram5_run0 0 0 6 7 (96485009565133) true = box30664_11_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
