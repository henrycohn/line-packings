module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
def box36647_6_start : Option (Grid 11) := box36647_6_startRows.map Grid.ofRows
theorem box36647_6_start_eq : (some (angleStart row36647Pattern row36647Cuts (196796924326324, 197226789392319))) = box36647_6_start := by decide +kernel

def box36647_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_6_gram0_run0 : Option (Grid 11) := box36647_6_gram0_run0Rows.map Grid.ofRows
theorem box36647_6_gram0_run0_eq : (box36647_6_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_6_gram0_run0 := by decide +kernel

theorem box36647_6_gram0_run : box36647_6_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_6_gram0_run0 :=
  box36647_6_gram0_run0_eq

def box36647_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram0_run0 0 0 4 5 (95469058943211) false).map Grid.toRows)
def box36647_6_gram0_left : Option (Grid 11) := box36647_6_gram0_leftRows.map Grid.ofRows
theorem box36647_6_gram0_left_eq : splitChild? row36647Orientation.signs box36647_6_gram0_run0 0 0 4 5 (95469058943211) false = box36647_6_gram0_left := by decide +kernel

def box36647_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram0_run0 0 0 4 5 (95469058943211) true).map Grid.toRows)
def box36647_6_gram0_right : Option (Grid 11) := box36647_6_gram0_rightRows.map Grid.ofRows
theorem box36647_6_gram0_right_eq : splitChild? row36647Orientation.signs box36647_6_gram0_run0 0 0 4 5 (95469058943211) true = box36647_6_gram0_right := by decide +kernel

def box36647_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_6_gram1_run0 : Option (Grid 11) := box36647_6_gram1_run0Rows.map Grid.ofRows
theorem box36647_6_gram1_run0_eq : (box36647_6_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram1_run0 := by decide +kernel

theorem box36647_6_gram1_run : box36647_6_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_6_gram1_run0 :=
  box36647_6_gram1_run0_eq

def box36647_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_run0 0 0 4 6 (-95469058943212) false).map Grid.toRows)
def box36647_6_gram1_left : Option (Grid 11) := box36647_6_gram1_leftRows.map Grid.ofRows
theorem box36647_6_gram1_left_eq : splitChild? row36647Orientation.signs box36647_6_gram1_run0 0 0 4 6 (-95469058943212) false = box36647_6_gram1_left := by decide +kernel

def box36647_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_run0 0 0 4 6 (-95469058943212) true).map Grid.toRows)
def box36647_6_gram1_right : Option (Grid 11) := box36647_6_gram1_rightRows.map Grid.ofRows
theorem box36647_6_gram1_right_eq : splitChild? row36647Orientation.signs box36647_6_gram1_run0 0 0 4 6 (-95469058943212) true = box36647_6_gram1_right := by decide +kernel

theorem box36647_6_gram2_run : box36647_6_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram1_left

def box36647_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_left 0 0 5 6 (95469058943211) false).map Grid.toRows)
def box36647_6_gram2_left : Option (Grid 11) := box36647_6_gram2_leftRows.map Grid.ofRows
theorem box36647_6_gram2_left_eq : splitChild? row36647Orientation.signs box36647_6_gram1_left 0 0 5 6 (95469058943211) false = box36647_6_gram2_left := by decide +kernel

def box36647_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_left 0 0 5 6 (95469058943211) true).map Grid.toRows)
def box36647_6_gram2_right : Option (Grid 11) := box36647_6_gram2_rightRows.map Grid.ofRows
theorem box36647_6_gram2_right_eq : splitChild? row36647Orientation.signs box36647_6_gram1_left 0 0 5 6 (95469058943211) true = box36647_6_gram2_right := by decide +kernel

def box36647_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_6_gram3_run0 : Option (Grid 11) := box36647_6_gram3_run0Rows.map Grid.ofRows
theorem box36647_6_gram3_run0_eq : (box36647_6_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_6_gram3_run0 := by decide +kernel

theorem box36647_6_gram3_run : box36647_6_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_6_gram3_run0 :=
  box36647_6_gram3_run0_eq

def box36647_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram3_run0 0 0 4 5 (44590193718657) false).map Grid.toRows)
def box36647_6_gram3_left : Option (Grid 11) := box36647_6_gram3_leftRows.map Grid.ofRows
theorem box36647_6_gram3_left_eq : splitChild? row36647Orientation.signs box36647_6_gram3_run0 0 0 4 5 (44590193718657) false = box36647_6_gram3_left := by decide +kernel

def box36647_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram3_run0 0 0 4 5 (44590193718657) true).map Grid.toRows)
def box36647_6_gram3_right : Option (Grid 11) := box36647_6_gram3_rightRows.map Grid.ofRows
theorem box36647_6_gram3_right_eq : splitChild? row36647Orientation.signs box36647_6_gram3_run0 0 0 4 5 (44590193718657) true = box36647_6_gram3_right := by decide +kernel

def box36647_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_6_gram4_run0 : Option (Grid 11) := box36647_6_gram4_run0Rows.map Grid.ofRows
theorem box36647_6_gram4_run0_eq : (box36647_6_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram4_run0 := by decide +kernel

theorem box36647_6_gram4_run : box36647_6_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_6_gram4_run0 :=
  box36647_6_gram4_run0_eq

def box36647_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram4_run0 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram4_left : Option (Grid 11) := box36647_6_gram4_leftRows.map Grid.ofRows
theorem box36647_6_gram4_left_eq : splitChild? row36647Orientation.signs box36647_6_gram4_run0 0 0 4 6 (-146347924167766) false = box36647_6_gram4_left := by decide +kernel

def box36647_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram4_run0 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram4_right : Option (Grid 11) := box36647_6_gram4_rightRows.map Grid.ofRows
theorem box36647_6_gram4_right_eq : splitChild? row36647Orientation.signs box36647_6_gram4_run0 0 0 4 6 (-146347924167766) true = box36647_6_gram4_right := by decide +kernel

def box36647_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
def box36647_6_gram5_run0 : Option (Grid 11) := box36647_6_gram5_run0Rows.map Grid.ofRows
theorem box36647_6_gram5_run0_eq : (box36647_6_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_6_gram5_run0 := by decide +kernel

theorem box36647_6_gram5_run : box36647_6_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_6_gram5_run0 :=
  box36647_6_gram5_run0_eq

def box36647_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram5_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
def box36647_6_gram5_left : Option (Grid 11) := box36647_6_gram5_leftRows.map Grid.ofRows
theorem box36647_6_gram5_left_eq : splitChild? row36647Orientation.signs box36647_6_gram5_run0 0 0 5 6 (44590193718657) false = box36647_6_gram5_left := by decide +kernel

def box36647_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram5_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
def box36647_6_gram5_right : Option (Grid 11) := box36647_6_gram5_rightRows.map Grid.ofRows
theorem box36647_6_gram5_right_eq : splitChild? row36647Orientation.signs box36647_6_gram5_run0 0 0 5 6 (44590193718657) true = box36647_6_gram5_right := by decide +kernel

def box36647_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152))).map Grid.toRows)
def box36647_6_gram15_run0 : Option (Grid 11) := box36647_6_gram15_run0Rows.map Grid.ofRows
theorem box36647_6_gram15_run0_eq : (box36647_6_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152)) = box36647_6_gram15_run0 := by decide +kernel

theorem box36647_6_gram15_run : box36647_6_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152) = box36647_6_gram15_run0 :=
  box36647_6_gram15_run0_eq

def box36647_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram15_run0 0 0 5 6 (70029626330934) false).map Grid.toRows)
def box36647_6_gram15_left : Option (Grid 11) := box36647_6_gram15_leftRows.map Grid.ofRows
theorem box36647_6_gram15_left_eq : splitChild? row36647Orientation.signs box36647_6_gram15_run0 0 0 5 6 (70029626330934) false = box36647_6_gram15_left := by decide +kernel

def box36647_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram15_run0 0 0 5 6 (70029626330934) true).map Grid.toRows)
def box36647_6_gram15_right : Option (Grid 11) := box36647_6_gram15_rightRows.map Grid.ofRows
theorem box36647_6_gram15_right_eq : splitChild? row36647Orientation.signs box36647_6_gram15_run0 0 0 5 6 (70029626330934) true = box36647_6_gram15_right := by decide +kernel

theorem box36647_6_gram59_run : box36647_6_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram3_right

def box36647_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram3_right 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram59_left : Option (Grid 11) := box36647_6_gram59_leftRows.map Grid.ofRows
theorem box36647_6_gram59_left_eq : splitChild? row36647Orientation.signs box36647_6_gram3_right 0 0 4 6 (-146347924167766) false = box36647_6_gram59_left := by decide +kernel

def box36647_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram3_right 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram59_right : Option (Grid 11) := box36647_6_gram59_rightRows.map Grid.ofRows
theorem box36647_6_gram59_right_eq : splitChild? row36647Orientation.signs box36647_6_gram3_right 0 0 4 6 (-146347924167766) true = box36647_6_gram59_right := by decide +kernel

theorem box36647_6_gram60_run : box36647_6_gram59_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram59_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram59_left

def box36647_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram59_left 0 0 5 6 (44590193718657) false).map Grid.toRows)
def box36647_6_gram60_left : Option (Grid 11) := box36647_6_gram60_leftRows.map Grid.ofRows
theorem box36647_6_gram60_left_eq : splitChild? row36647Orientation.signs box36647_6_gram59_left 0 0 5 6 (44590193718657) false = box36647_6_gram60_left := by decide +kernel

def box36647_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram59_left 0 0 5 6 (44590193718657) true).map Grid.toRows)
def box36647_6_gram60_right : Option (Grid 11) := box36647_6_gram60_rightRows.map Grid.ofRows
theorem box36647_6_gram60_right_eq : splitChild? row36647Orientation.signs box36647_6_gram59_left 0 0 5 6 (44590193718657) true = box36647_6_gram60_right := by decide +kernel

theorem box36647_6_gram114_run : box36647_6_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram2_right

def box36647_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram2_right 0 0 5 6 (146347924167765) false).map Grid.toRows)
def box36647_6_gram114_left : Option (Grid 11) := box36647_6_gram114_leftRows.map Grid.ofRows
theorem box36647_6_gram114_left_eq : splitChild? row36647Orientation.signs box36647_6_gram2_right 0 0 5 6 (146347924167765) false = box36647_6_gram114_left := by decide +kernel

def box36647_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram2_right 0 0 5 6 (146347924167765) true).map Grid.toRows)
def box36647_6_gram114_right : Option (Grid 11) := box36647_6_gram114_rightRows.map Grid.ofRows
theorem box36647_6_gram114_right_eq : splitChild? row36647Orientation.signs box36647_6_gram2_right 0 0 5 6 (146347924167765) true = box36647_6_gram114_right := by decide +kernel

def box36647_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram114_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_6_gram115_run0 : Option (Grid 11) := box36647_6_gram115_run0Rows.map Grid.ofRows
theorem box36647_6_gram115_run0_eq : (box36647_6_gram114_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_6_gram115_run0 := by decide +kernel

theorem box36647_6_gram115_run : box36647_6_gram114_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_6_gram115_run0 :=
  box36647_6_gram115_run0_eq

def box36647_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram115_run0 0 0 4 5 (44590193718657) false).map Grid.toRows)
def box36647_6_gram115_left : Option (Grid 11) := box36647_6_gram115_leftRows.map Grid.ofRows
theorem box36647_6_gram115_left_eq : splitChild? row36647Orientation.signs box36647_6_gram115_run0 0 0 4 5 (44590193718657) false = box36647_6_gram115_left := by decide +kernel

def box36647_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram115_run0 0 0 4 5 (44590193718657) true).map Grid.toRows)
def box36647_6_gram115_right : Option (Grid 11) := box36647_6_gram115_rightRows.map Grid.ofRows
theorem box36647_6_gram115_right_eq : splitChild? row36647Orientation.signs box36647_6_gram115_run0 0 0 4 5 (44590193718657) true = box36647_6_gram115_right := by decide +kernel

def box36647_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram115_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_6_gram116_run0 : Option (Grid 11) := box36647_6_gram116_run0Rows.map Grid.ofRows
theorem box36647_6_gram116_run0_eq : (box36647_6_gram115_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_6_gram116_run0 := by decide +kernel

theorem box36647_6_gram116_run : box36647_6_gram115_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_6_gram116_run0 :=
  box36647_6_gram116_run0_eq

def box36647_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram116_run0 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram116_left : Option (Grid 11) := box36647_6_gram116_leftRows.map Grid.ofRows
theorem box36647_6_gram116_left_eq : splitChild? row36647Orientation.signs box36647_6_gram116_run0 0 0 4 6 (-146347924167766) false = box36647_6_gram116_left := by decide +kernel

def box36647_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram116_run0 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram116_right : Option (Grid 11) := box36647_6_gram116_rightRows.map Grid.ofRows
theorem box36647_6_gram116_right_eq : splitChild? row36647Orientation.signs box36647_6_gram116_run0 0 0 4 6 (-146347924167766) true = box36647_6_gram116_right := by decide +kernel

def box36647_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram116_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_6_gram117_run0 : Option (Grid 11) := box36647_6_gram117_run0Rows.map Grid.ofRows
theorem box36647_6_gram117_run0_eq : (box36647_6_gram116_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_6_gram117_run0 := by decide +kernel

theorem box36647_6_gram117_run : box36647_6_gram116_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_6_gram117_run0 :=
  box36647_6_gram117_run0_eq

def box36647_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram117_run0 0 0 5 6 (120908491555488) false).map Grid.toRows)
def box36647_6_gram117_left : Option (Grid 11) := box36647_6_gram117_leftRows.map Grid.ofRows
theorem box36647_6_gram117_left_eq : splitChild? row36647Orientation.signs box36647_6_gram117_run0 0 0 5 6 (120908491555488) false = box36647_6_gram117_left := by decide +kernel

def box36647_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram117_run0 0 0 5 6 (120908491555488) true).map Grid.toRows)
def box36647_6_gram117_right : Option (Grid 11) := box36647_6_gram117_rightRows.map Grid.ofRows
theorem box36647_6_gram117_right_eq : splitChild? row36647Orientation.signs box36647_6_gram117_run0 0 0 5 6 (120908491555488) true = box36647_6_gram117_right := by decide +kernel

theorem box36647_6_gram163_run : box36647_6_gram115_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram115_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram115_right

def box36647_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram115_right 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram163_left : Option (Grid 11) := box36647_6_gram163_leftRows.map Grid.ofRows
theorem box36647_6_gram163_left_eq : splitChild? row36647Orientation.signs box36647_6_gram115_right 0 0 4 6 (-146347924167766) false = box36647_6_gram163_left := by decide +kernel

def box36647_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram115_right 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram163_right : Option (Grid 11) := box36647_6_gram163_rightRows.map Grid.ofRows
theorem box36647_6_gram163_right_eq : splitChild? row36647Orientation.signs box36647_6_gram115_right 0 0 4 6 (-146347924167766) true = box36647_6_gram163_right := by decide +kernel

def box36647_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram163_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_6_gram164_run0 : Option (Grid 11) := box36647_6_gram164_run0Rows.map Grid.ofRows
theorem box36647_6_gram164_run0_eq : (box36647_6_gram163_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_6_gram164_run0 := by decide +kernel

theorem box36647_6_gram164_run : box36647_6_gram163_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_6_gram164_run0 :=
  box36647_6_gram164_run0_eq

def box36647_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram164_run0 0 0 4 5 (70029626330934) false).map Grid.toRows)
def box36647_6_gram164_left : Option (Grid 11) := box36647_6_gram164_leftRows.map Grid.ofRows
theorem box36647_6_gram164_left_eq : splitChild? row36647Orientation.signs box36647_6_gram164_run0 0 0 4 5 (70029626330934) false = box36647_6_gram164_left := by decide +kernel

def box36647_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram164_run0 0 0 4 5 (70029626330934) true).map Grid.toRows)
def box36647_6_gram164_right : Option (Grid 11) := box36647_6_gram164_rightRows.map Grid.ofRows
theorem box36647_6_gram164_right_eq : splitChild? row36647Orientation.signs box36647_6_gram164_run0 0 0 4 5 (70029626330934) true = box36647_6_gram164_right := by decide +kernel

def box36647_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram114_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605295a69276a265506276526052))).map Grid.toRows)
def box36647_6_gram214_run0 : Option (Grid 11) := box36647_6_gram214_run0Rows.map Grid.ofRows
theorem box36647_6_gram214_run0_eq : (box36647_6_gram114_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605295a69276a265506276526052)) = box36647_6_gram214_run0 := by decide +kernel

def box36647_6_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram214_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052))).map Grid.toRows)
def box36647_6_gram214_run8 : Option (Grid 11) := box36647_6_gram214_run8Rows.map Grid.ofRows
theorem box36647_6_gram214_run8_eq : (box36647_6_gram214_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052)) = box36647_6_gram214_run8 := by decide +kernel

theorem box36647_6_gram214_run : box36647_6_gram114_right.bind (run row36647Orientation.signs 13 0x215050626052506260525062605295a69276a265506276526052) = box36647_6_gram214_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x215050626052506260525062605295a69276a265506276526052 box36647_6_gram214_run0_eq (box36647_6_gram214_run8_eq)

def box36647_6_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram214_run8 0 0 4 5 (44590193718657) false).map Grid.toRows)
def box36647_6_gram214_left : Option (Grid 11) := box36647_6_gram214_leftRows.map Grid.ofRows
theorem box36647_6_gram214_left_eq : splitChild? row36647Orientation.signs box36647_6_gram214_run8 0 0 4 5 (44590193718657) false = box36647_6_gram214_left := by decide +kernel

def box36647_6_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram214_run8 0 0 4 5 (44590193718657) true).map Grid.toRows)
def box36647_6_gram214_right : Option (Grid 11) := box36647_6_gram214_rightRows.map Grid.ofRows
theorem box36647_6_gram214_right_eq : splitChild? row36647Orientation.signs box36647_6_gram214_run8 0 0 4 5 (44590193718657) true = box36647_6_gram214_right := by decide +kernel

theorem box36647_6_gram215_run : box36647_6_gram214_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram214_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram214_left

def box36647_6_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram214_left 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram215_left : Option (Grid 11) := box36647_6_gram215_leftRows.map Grid.ofRows
theorem box36647_6_gram215_left_eq : splitChild? row36647Orientation.signs box36647_6_gram214_left 0 0 4 6 (-146347924167766) false = box36647_6_gram215_left := by decide +kernel

def box36647_6_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram214_left 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram215_right : Option (Grid 11) := box36647_6_gram215_rightRows.map Grid.ofRows
theorem box36647_6_gram215_right_eq : splitChild? row36647Orientation.signs box36647_6_gram214_left 0 0 4 6 (-146347924167766) true = box36647_6_gram215_right := by decide +kernel

def box36647_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram215_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_6_gram216_run0 : Option (Grid 11) := box36647_6_gram216_run0Rows.map Grid.ofRows
theorem box36647_6_gram216_run0_eq : (box36647_6_gram215_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_6_gram216_run0 := by decide +kernel

theorem box36647_6_gram216_run : box36647_6_gram215_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_6_gram216_run0 :=
  box36647_6_gram216_run0_eq

def box36647_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram216_run0 0 0 5 6 (171787356780042) false).map Grid.toRows)
def box36647_6_gram216_left : Option (Grid 11) := box36647_6_gram216_leftRows.map Grid.ofRows
theorem box36647_6_gram216_left_eq : splitChild? row36647Orientation.signs box36647_6_gram216_run0 0 0 5 6 (171787356780042) false = box36647_6_gram216_left := by decide +kernel

def box36647_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram216_run0 0 0 5 6 (171787356780042) true).map Grid.toRows)
def box36647_6_gram216_right : Option (Grid 11) := box36647_6_gram216_rightRows.map Grid.ofRows
theorem box36647_6_gram216_right_eq : splitChild? row36647Orientation.signs box36647_6_gram216_run0 0 0 5 6 (171787356780042) true = box36647_6_gram216_right := by decide +kernel

def box36647_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram216_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
def box36647_6_gram217_run0 : Option (Grid 11) := box36647_6_gram217_run0Rows.map Grid.ofRows
theorem box36647_6_gram217_run0_eq : (box36647_6_gram216_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_6_gram217_run0 := by decide +kernel

theorem box36647_6_gram217_run : box36647_6_gram216_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_6_gram217_run0 :=
  box36647_6_gram217_run0_eq

def box36647_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram217_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
def box36647_6_gram217_left : Option (Grid 11) := box36647_6_gram217_leftRows.map Grid.ofRows
theorem box36647_6_gram217_left_eq : splitChild? row36647Orientation.signs box36647_6_gram217_run0 0 0 4 5 (19150761106380) false = box36647_6_gram217_left := by decide +kernel

def box36647_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram217_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
def box36647_6_gram217_right : Option (Grid 11) := box36647_6_gram217_rightRows.map Grid.ofRows
theorem box36647_6_gram217_right_eq : splitChild? row36647Orientation.signs box36647_6_gram217_run0 0 0 4 5 (19150761106380) true = box36647_6_gram217_right := by decide +kernel

def box36647_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_6_gram376_run0 : Option (Grid 11) := box36647_6_gram376_run0Rows.map Grid.ofRows
theorem box36647_6_gram376_run0_eq : (box36647_6_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_6_gram376_run0 := by decide +kernel

theorem box36647_6_gram376_run : box36647_6_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_6_gram376_run0 :=
  box36647_6_gram376_run0_eq

def box36647_6_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_run0 0 0 4 6 (-95469058943212) false).map Grid.toRows)
def box36647_6_gram376_left : Option (Grid 11) := box36647_6_gram376_leftRows.map Grid.ofRows
theorem box36647_6_gram376_left_eq : splitChild? row36647Orientation.signs box36647_6_gram376_run0 0 0 4 6 (-95469058943212) false = box36647_6_gram376_left := by decide +kernel

def box36647_6_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_run0 0 0 4 6 (-95469058943212) true).map Grid.toRows)
def box36647_6_gram376_right : Option (Grid 11) := box36647_6_gram376_rightRows.map Grid.ofRows
theorem box36647_6_gram376_right_eq : splitChild? row36647Orientation.signs box36647_6_gram376_run0 0 0 4 6 (-95469058943212) true = box36647_6_gram376_right := by decide +kernel

theorem box36647_6_gram377_run : box36647_6_gram376_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram376_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram376_left

def box36647_6_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_left 0 0 5 6 (95469058943211) false).map Grid.toRows)
def box36647_6_gram377_left : Option (Grid 11) := box36647_6_gram377_leftRows.map Grid.ofRows
theorem box36647_6_gram377_left_eq : splitChild? row36647Orientation.signs box36647_6_gram376_left 0 0 5 6 (95469058943211) false = box36647_6_gram377_left := by decide +kernel

def box36647_6_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_left 0 0 5 6 (95469058943211) true).map Grid.toRows)
def box36647_6_gram377_right : Option (Grid 11) := box36647_6_gram377_rightRows.map Grid.ofRows
theorem box36647_6_gram377_right_eq : splitChild? row36647Orientation.signs box36647_6_gram376_left 0 0 5 6 (95469058943211) true = box36647_6_gram377_right := by decide +kernel

def box36647_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram377_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_6_gram378_run0 : Option (Grid 11) := box36647_6_gram378_run0Rows.map Grid.ofRows
theorem box36647_6_gram378_run0_eq : (box36647_6_gram377_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_6_gram378_run0 := by decide +kernel

theorem box36647_6_gram378_run : box36647_6_gram377_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_6_gram378_run0 :=
  box36647_6_gram378_run0_eq

def box36647_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram378_run0 0 0 4 5 (146347924167765) false).map Grid.toRows)
def box36647_6_gram378_left : Option (Grid 11) := box36647_6_gram378_leftRows.map Grid.ofRows
theorem box36647_6_gram378_left_eq : splitChild? row36647Orientation.signs box36647_6_gram378_run0 0 0 4 5 (146347924167765) false = box36647_6_gram378_left := by decide +kernel

def box36647_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram378_run0 0 0 4 5 (146347924167765) true).map Grid.toRows)
def box36647_6_gram378_right : Option (Grid 11) := box36647_6_gram378_rightRows.map Grid.ofRows
theorem box36647_6_gram378_right_eq : splitChild? row36647Orientation.signs box36647_6_gram378_run0 0 0 4 5 (146347924167765) true = box36647_6_gram378_right := by decide +kernel

def box36647_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram378_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_6_gram379_run0 : Option (Grid 11) := box36647_6_gram379_run0Rows.map Grid.ofRows
theorem box36647_6_gram379_run0_eq : (box36647_6_gram378_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_6_gram379_run0 := by decide +kernel

theorem box36647_6_gram379_run : box36647_6_gram378_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_6_gram379_run0 :=
  box36647_6_gram379_run0_eq

def box36647_6_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram379_run0 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram379_left : Option (Grid 11) := box36647_6_gram379_leftRows.map Grid.ofRows
theorem box36647_6_gram379_left_eq : splitChild? row36647Orientation.signs box36647_6_gram379_run0 0 0 4 6 (-146347924167766) false = box36647_6_gram379_left := by decide +kernel

def box36647_6_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram379_run0 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram379_right : Option (Grid 11) := box36647_6_gram379_rightRows.map Grid.ofRows
theorem box36647_6_gram379_right_eq : splitChild? row36647Orientation.signs box36647_6_gram379_run0 0 0 4 6 (-146347924167766) true = box36647_6_gram379_right := by decide +kernel

def box36647_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram379_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_6_gram380_run0 : Option (Grid 11) := box36647_6_gram380_run0Rows.map Grid.ofRows
theorem box36647_6_gram380_run0_eq : (box36647_6_gram379_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_6_gram380_run0 := by decide +kernel

theorem box36647_6_gram380_run : box36647_6_gram379_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_6_gram380_run0 :=
  box36647_6_gram380_run0_eq

def box36647_6_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram380_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
def box36647_6_gram380_left : Option (Grid 11) := box36647_6_gram380_leftRows.map Grid.ofRows
theorem box36647_6_gram380_left_eq : splitChild? row36647Orientation.signs box36647_6_gram380_run0 0 0 5 6 (44590193718657) false = box36647_6_gram380_left := by decide +kernel

def box36647_6_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram380_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
def box36647_6_gram380_right : Option (Grid 11) := box36647_6_gram380_rightRows.map Grid.ofRows
theorem box36647_6_gram380_right_eq : splitChild? row36647Orientation.signs box36647_6_gram380_run0 0 0 5 6 (44590193718657) true = box36647_6_gram380_right := by decide +kernel

theorem box36647_6_gram388_run : box36647_6_gram380_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram380_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram380_right

def box36647_6_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram380_right 0 0 4 5 (120908491555488) false).map Grid.toRows)
def box36647_6_gram388_left : Option (Grid 11) := box36647_6_gram388_leftRows.map Grid.ofRows
theorem box36647_6_gram388_left_eq : splitChild? row36647Orientation.signs box36647_6_gram380_right 0 0 4 5 (120908491555488) false = box36647_6_gram388_left := by decide +kernel

def box36647_6_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram380_right 0 0 4 5 (120908491555488) true).map Grid.toRows)
def box36647_6_gram388_right : Option (Grid 11) := box36647_6_gram388_rightRows.map Grid.ofRows
theorem box36647_6_gram388_right_eq : splitChild? row36647Orientation.signs box36647_6_gram380_right 0 0 4 5 (120908491555488) true = box36647_6_gram388_right := by decide +kernel

def box36647_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram378_right.bind (run row36647Orientation.signs 7 0x215050419154a451405195415041))).map Grid.toRows)
def box36647_6_gram430_run0 : Option (Grid 11) := box36647_6_gram430_run0Rows.map Grid.ofRows
theorem box36647_6_gram430_run0_eq : (box36647_6_gram378_right.bind (run row36647Orientation.signs 7 0x215050419154a451405195415041)) = box36647_6_gram430_run0 := by decide +kernel

theorem box36647_6_gram430_run : box36647_6_gram378_right.bind (run row36647Orientation.signs 7 0x215050419154a451405195415041) = box36647_6_gram430_run0 :=
  box36647_6_gram430_run0_eq

def box36647_6_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram430_run0 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram430_left : Option (Grid 11) := box36647_6_gram430_leftRows.map Grid.ofRows
theorem box36647_6_gram430_left_eq : splitChild? row36647Orientation.signs box36647_6_gram430_run0 0 0 4 6 (-146347924167766) false = box36647_6_gram430_left := by decide +kernel

def box36647_6_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram430_run0 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram430_right : Option (Grid 11) := box36647_6_gram430_rightRows.map Grid.ofRows
theorem box36647_6_gram430_right_eq : splitChild? row36647Orientation.signs box36647_6_gram430_run0 0 0 4 6 (-146347924167766) true = box36647_6_gram430_right := by decide +kernel

def box36647_6_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram377_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_6_gram461_run0 : Option (Grid 11) := box36647_6_gram461_run0Rows.map Grid.ofRows
theorem box36647_6_gram461_run0_eq : (box36647_6_gram377_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_6_gram461_run0 := by decide +kernel

theorem box36647_6_gram461_run : box36647_6_gram377_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_6_gram461_run0 :=
  box36647_6_gram461_run0_eq

def box36647_6_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram461_run0 0 0 4 5 (146347924167765) false).map Grid.toRows)
def box36647_6_gram461_left : Option (Grid 11) := box36647_6_gram461_leftRows.map Grid.ofRows
theorem box36647_6_gram461_left_eq : splitChild? row36647Orientation.signs box36647_6_gram461_run0 0 0 4 5 (146347924167765) false = box36647_6_gram461_left := by decide +kernel

def box36647_6_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram461_run0 0 0 4 5 (146347924167765) true).map Grid.toRows)
def box36647_6_gram461_right : Option (Grid 11) := box36647_6_gram461_rightRows.map Grid.ofRows
theorem box36647_6_gram461_right_eq : splitChild? row36647Orientation.signs box36647_6_gram461_run0 0 0 4 5 (146347924167765) true = box36647_6_gram461_right := by decide +kernel

theorem box36647_6_gram462_run : box36647_6_gram461_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram461_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram461_left

def box36647_6_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram461_left 0 0 5 6 (146347924167765) false).map Grid.toRows)
def box36647_6_gram462_left : Option (Grid 11) := box36647_6_gram462_leftRows.map Grid.ofRows
theorem box36647_6_gram462_left_eq : splitChild? row36647Orientation.signs box36647_6_gram461_left 0 0 5 6 (146347924167765) false = box36647_6_gram462_left := by decide +kernel

def box36647_6_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram461_left 0 0 5 6 (146347924167765) true).map Grid.toRows)
def box36647_6_gram462_right : Option (Grid 11) := box36647_6_gram462_rightRows.map Grid.ofRows
theorem box36647_6_gram462_right_eq : splitChild? row36647Orientation.signs box36647_6_gram461_left 0 0 5 6 (146347924167765) true = box36647_6_gram462_right := by decide +kernel

def box36647_6_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram462_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_6_gram463_run0 : Option (Grid 11) := box36647_6_gram463_run0Rows.map Grid.ofRows
theorem box36647_6_gram463_run0_eq : (box36647_6_gram462_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_6_gram463_run0 := by decide +kernel

theorem box36647_6_gram463_run : box36647_6_gram462_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_6_gram463_run0 :=
  box36647_6_gram463_run0_eq

def box36647_6_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram463_run0 0 0 4 6 (-146347924167766) false).map Grid.toRows)
def box36647_6_gram463_left : Option (Grid 11) := box36647_6_gram463_leftRows.map Grid.ofRows
theorem box36647_6_gram463_left_eq : splitChild? row36647Orientation.signs box36647_6_gram463_run0 0 0 4 6 (-146347924167766) false = box36647_6_gram463_left := by decide +kernel

def box36647_6_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram463_run0 0 0 4 6 (-146347924167766) true).map Grid.toRows)
def box36647_6_gram463_right : Option (Grid 11) := box36647_6_gram463_rightRows.map Grid.ofRows
theorem box36647_6_gram463_right_eq : splitChild? row36647Orientation.signs box36647_6_gram463_run0 0 0 4 6 (-146347924167766) true = box36647_6_gram463_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
