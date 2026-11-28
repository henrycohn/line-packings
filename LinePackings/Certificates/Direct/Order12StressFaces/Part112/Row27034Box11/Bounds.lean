module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27034_11_start : Option (Grid 12) := box27034_11_startRows.map Grid.ofRows
theorem box27034_11_start_eq : (some (angleStart row27034Pattern row27034Cuts (207851678114774, 208221114021707))) = box27034_11_start := by decide +kernel

def box27034_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051))).map Grid.toRows)
def box27034_11_gram0_run0 : Option (Grid 12) := box27034_11_gram0_run0Rows.map Grid.ofRows
theorem box27034_11_gram0_run0_eq : (box27034_11_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051)) = box27034_11_gram0_run0 := by decide +kernel

theorem box27034_11_gram0_run : box27034_11_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051) = box27034_11_gram0_run0 :=
  box27034_11_gram0_run0_eq

def box27034_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_run0 0 0 0 11 (21083029927479) false).map Grid.toRows)
def box27034_11_gram0_left : Option (Grid 12) := box27034_11_gram0_leftRows.map Grid.ofRows
theorem box27034_11_gram0_left_eq : splitChild? row27034Orientation.signs box27034_11_gram0_run0 0 0 0 11 (21083029927479) false = box27034_11_gram0_left := by decide +kernel

def box27034_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_run0 0 0 0 11 (21083029927479) true).map Grid.toRows)
def box27034_11_gram0_right : Option (Grid 12) := box27034_11_gram0_rightRows.map Grid.ofRows
theorem box27034_11_gram0_right_eq : splitChild? row27034Orientation.signs box27034_11_gram0_run0 0 0 0 11 (21083029927479) true = box27034_11_gram0_right := by decide +kernel

theorem box27034_11_gram1_run : box27034_11_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram0_left

def box27034_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_left 0 0 0 11 (-72486012119635) false).map Grid.toRows)
def box27034_11_gram1_left : Option (Grid 12) := box27034_11_gram1_leftRows.map Grid.ofRows
theorem box27034_11_gram1_left_eq : splitChild? row27034Orientation.signs box27034_11_gram0_left 0 0 0 11 (-72486012119635) false = box27034_11_gram1_left := by decide +kernel

def box27034_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_left 0 0 0 11 (-72486012119635) true).map Grid.toRows)
def box27034_11_gram1_right : Option (Grid 12) := box27034_11_gram1_rightRows.map Grid.ofRows
theorem box27034_11_gram1_right_eq : splitChild? row27034Orientation.signs box27034_11_gram0_left 0 0 0 11 (-72486012119635) true = box27034_11_gram1_right := by decide +kernel

theorem box27034_11_gram5_run : box27034_11_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram1_right

def box27034_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram1_right 0 0 4 6 (-116858542213403) false).map Grid.toRows)
def box27034_11_gram5_left : Option (Grid 12) := box27034_11_gram5_leftRows.map Grid.ofRows
theorem box27034_11_gram5_left_eq : splitChild? row27034Orientation.signs box27034_11_gram1_right 0 0 4 6 (-116858542213403) false = box27034_11_gram5_left := by decide +kernel

def box27034_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram1_right 0 0 4 6 (-116858542213403) true).map Grid.toRows)
def box27034_11_gram5_right : Option (Grid 12) := box27034_11_gram5_rightRows.map Grid.ofRows
theorem box27034_11_gram5_right_eq : splitChild? row27034Orientation.signs box27034_11_gram1_right 0 0 4 6 (-116858542213403) true = box27034_11_gram5_right := by decide +kernel

theorem box27034_11_gram136_run : box27034_11_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram0_right

def box27034_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_right 0 0 0 11 (114652071974593) false).map Grid.toRows)
def box27034_11_gram136_left : Option (Grid 12) := box27034_11_gram136_leftRows.map Grid.ofRows
theorem box27034_11_gram136_left_eq : splitChild? row27034Orientation.signs box27034_11_gram0_right 0 0 0 11 (114652071974593) false = box27034_11_gram136_left := by decide +kernel

def box27034_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram0_right 0 0 0 11 (114652071974593) true).map Grid.toRows)
def box27034_11_gram136_right : Option (Grid 12) := box27034_11_gram136_rightRows.map Grid.ofRows
theorem box27034_11_gram136_right_eq : splitChild? row27034Orientation.signs box27034_11_gram0_right 0 0 0 11 (114652071974593) true = box27034_11_gram136_right := by decide +kernel

theorem box27034_11_gram137_run : box27034_11_gram136_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram136_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram136_left

def box27034_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram136_left 0 0 0 6 (116858542213402) false).map Grid.toRows)
def box27034_11_gram137_left : Option (Grid 12) := box27034_11_gram137_leftRows.map Grid.ofRows
theorem box27034_11_gram137_left_eq : splitChild? row27034Orientation.signs box27034_11_gram136_left 0 0 0 6 (116858542213402) false = box27034_11_gram137_left := by decide +kernel

def box27034_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram136_left 0 0 0 6 (116858542213402) true).map Grid.toRows)
def box27034_11_gram137_right : Option (Grid 12) := box27034_11_gram137_rightRows.map Grid.ofRows
theorem box27034_11_gram137_right_eq : splitChild? row27034Orientation.signs box27034_11_gram136_left 0 0 0 6 (116858542213402) true = box27034_11_gram137_right := by decide +kernel

def box27034_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram137_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_11_gram235_run0 : Option (Grid 12) := box27034_11_gram235_run0Rows.map Grid.ofRows
theorem box27034_11_gram235_run0_eq : (box27034_11_gram137_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_11_gram235_run0 := by decide +kernel

theorem box27034_11_gram235_run : box27034_11_gram137_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_11_gram235_run0 :=
  box27034_11_gram235_run0_eq

def box27034_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram235_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
def box27034_11_gram235_left : Option (Grid 12) := box27034_11_gram235_leftRows.map Grid.ofRows
theorem box27034_11_gram235_left_eq : splitChild? row27034Orientation.signs box27034_11_gram235_run0 0 0 4 6 (-116858542213403) false = box27034_11_gram235_left := by decide +kernel

def box27034_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram235_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
def box27034_11_gram235_right : Option (Grid 12) := box27034_11_gram235_rightRows.map Grid.ofRows
theorem box27034_11_gram235_right_eq : splitChild? row27034Orientation.signs box27034_11_gram235_run0 0 0 4 6 (-116858542213403) true = box27034_11_gram235_right := by decide +kernel

theorem box27034_11_gram382_run : box27034_11_gram136_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram136_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram136_right

def box27034_11_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram136_right 0 0 0 6 (116858542213402) false).map Grid.toRows)
def box27034_11_gram382_left : Option (Grid 12) := box27034_11_gram382_leftRows.map Grid.ofRows
theorem box27034_11_gram382_left_eq : splitChild? row27034Orientation.signs box27034_11_gram136_right 0 0 0 6 (116858542213402) false = box27034_11_gram382_left := by decide +kernel

def box27034_11_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram136_right 0 0 0 6 (116858542213402) true).map Grid.toRows)
def box27034_11_gram382_right : Option (Grid 12) := box27034_11_gram382_rightRows.map Grid.ofRows
theorem box27034_11_gram382_right_eq : splitChild? row27034Orientation.signs box27034_11_gram136_right 0 0 0 6 (116858542213402) true = box27034_11_gram382_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
