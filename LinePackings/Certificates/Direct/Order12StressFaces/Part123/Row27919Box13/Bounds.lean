module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27919_13_start : Option (Grid 12) := box27919_13_startRows.map Grid.ofRows
theorem box27919_13_start_eq : (some (angleStart row27919Pattern row27919Cuts (208590549928640, 208959985835573))) = box27919_13_start := by decide +kernel

def box27919_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_start.bind (run row27919Orientation.signs 2 0x92b5b152))).map Grid.toRows)
def box27919_13_gram0_run0 : Option (Grid 12) := box27919_13_gram0_run0Rows.map Grid.ofRows
theorem box27919_13_gram0_run0_eq : (box27919_13_start.bind (run row27919Orientation.signs 2 0x92b5b152)) = box27919_13_gram0_run0 := by decide +kernel

theorem box27919_13_gram0_run : box27919_13_start.bind (run row27919Orientation.signs 2 0x92b5b152) = box27919_13_gram0_run0 :=
  box27919_13_gram0_run0_eq

def box27919_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram0_run0 0 0 3 7 (117303893797112) false).map Grid.toRows)
def box27919_13_gram0_left : Option (Grid 12) := box27919_13_gram0_leftRows.map Grid.ofRows
theorem box27919_13_gram0_left_eq : splitChild? row27919Orientation.signs box27919_13_gram0_run0 0 0 3 7 (117303893797112) false = box27919_13_gram0_left := by decide +kernel

def box27919_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram0_run0 0 0 3 7 (117303893797112) true).map Grid.toRows)
def box27919_13_gram0_right : Option (Grid 12) := box27919_13_gram0_rightRows.map Grid.ofRows
theorem box27919_13_gram0_right_eq : splitChild? row27919Orientation.signs box27919_13_gram0_run0 0 0 3 7 (117303893797112) true = box27919_13_gram0_right := by decide +kernel

theorem box27919_13_gram1_run : box27919_13_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram0_left

def box27919_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram0_left 0 0 1 7 (-115210183657350) false).map Grid.toRows)
def box27919_13_gram1_left : Option (Grid 12) := box27919_13_gram1_leftRows.map Grid.ofRows
theorem box27919_13_gram1_left_eq : splitChild? row27919Orientation.signs box27919_13_gram0_left 0 0 1 7 (-115210183657350) false = box27919_13_gram1_left := by decide +kernel

def box27919_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram0_left 0 0 1 7 (-115210183657350) true).map Grid.toRows)
def box27919_13_gram1_right : Option (Grid 12) := box27919_13_gram1_rightRows.map Grid.ofRows
theorem box27919_13_gram1_right_eq : splitChild? row27919Orientation.signs box27919_13_gram0_left 0 0 1 7 (-115210183657350) true = box27919_13_gram1_right := by decide +kernel

theorem box27919_13_gram15_run : box27919_13_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram1_right

def box27919_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram1_right 0 0 3 7 (72493092949720) false).map Grid.toRows)
def box27919_13_gram15_left : Option (Grid 12) := box27919_13_gram15_leftRows.map Grid.ofRows
theorem box27919_13_gram15_left_eq : splitChild? row27919Orientation.signs box27919_13_gram1_right 0 0 3 7 (72493092949720) false = box27919_13_gram15_left := by decide +kernel

def box27919_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram1_right 0 0 3 7 (72493092949720) true).map Grid.toRows)
def box27919_13_gram15_right : Option (Grid 12) := box27919_13_gram15_rightRows.map Grid.ofRows
theorem box27919_13_gram15_right_eq : splitChild? row27919Orientation.signs box27919_13_gram1_right 0 0 3 7 (72493092949720) true = box27919_13_gram15_right := by decide +kernel

theorem box27919_13_gram16_run : box27919_13_gram15_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram15_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram15_left

def box27919_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram15_left 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27919_13_gram16_left : Option (Grid 12) := box27919_13_gram16_leftRows.map Grid.ofRows
theorem box27919_13_gram16_left_eq : splitChild? row27919Orientation.signs box27919_13_gram15_left 0 0 1 7 (-71446237879839) false = box27919_13_gram16_left := by decide +kernel

def box27919_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram15_left 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27919_13_gram16_right : Option (Grid 12) := box27919_13_gram16_rightRows.map Grid.ofRows
theorem box27919_13_gram16_right_eq : splitChild? row27919Orientation.signs box27919_13_gram15_left 0 0 1 7 (-71446237879839) true = box27919_13_gram16_right := by decide +kernel

theorem box27919_13_gram17_run : box27919_13_gram16_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram16_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram16_left

def box27919_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram16_left 0 0 3 7 (50087692526024) false).map Grid.toRows)
def box27919_13_gram17_left : Option (Grid 12) := box27919_13_gram17_leftRows.map Grid.ofRows
theorem box27919_13_gram17_left_eq : splitChild? row27919Orientation.signs box27919_13_gram16_left 0 0 3 7 (50087692526024) false = box27919_13_gram17_left := by decide +kernel

def box27919_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram16_left 0 0 3 7 (50087692526024) true).map Grid.toRows)
def box27919_13_gram17_right : Option (Grid 12) := box27919_13_gram17_rightRows.map Grid.ofRows
theorem box27919_13_gram17_right_eq : splitChild? row27919Orientation.signs box27919_13_gram16_left 0 0 3 7 (50087692526024) true = box27919_13_gram17_right := by decide +kernel

def box27919_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram17_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_13_gram18_run0 : Option (Grid 12) := box27919_13_gram18_run0Rows.map Grid.ofRows
theorem box27919_13_gram18_run0_eq : (box27919_13_gram17_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_13_gram18_run0 := by decide +kernel

theorem box27919_13_gram18_run : box27919_13_gram17_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_13_gram18_run0 :=
  box27919_13_gram18_run0_eq

def box27919_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram18_run0 0 0 1 7 (-93328210768595) false).map Grid.toRows)
def box27919_13_gram18_left : Option (Grid 12) := box27919_13_gram18_leftRows.map Grid.ofRows
theorem box27919_13_gram18_left_eq : splitChild? row27919Orientation.signs box27919_13_gram18_run0 0 0 1 7 (-93328210768595) false = box27919_13_gram18_left := by decide +kernel

def box27919_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram18_run0 0 0 1 7 (-93328210768595) true).map Grid.toRows)
def box27919_13_gram18_right : Option (Grid 12) := box27919_13_gram18_rightRows.map Grid.ofRows
theorem box27919_13_gram18_right_eq : splitChild? row27919Orientation.signs box27919_13_gram18_run0 0 0 1 7 (-93328210768595) true = box27919_13_gram18_right := by decide +kernel

def box27919_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram18_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27919_13_gram32_run0 : Option (Grid 12) := box27919_13_gram32_run0Rows.map Grid.ofRows
theorem box27919_13_gram32_run0_eq : (box27919_13_gram18_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_13_gram32_run0 := by decide +kernel

theorem box27919_13_gram32_run : box27919_13_gram18_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_13_gram32_run0 :=
  box27919_13_gram32_run0_eq

def box27919_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_run0 0 0 3 7 (38884992314176) false).map Grid.toRows)
def box27919_13_gram32_left : Option (Grid 12) := box27919_13_gram32_leftRows.map Grid.ofRows
theorem box27919_13_gram32_left_eq : splitChild? row27919Orientation.signs box27919_13_gram32_run0 0 0 3 7 (38884992314176) false = box27919_13_gram32_left := by decide +kernel

def box27919_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_run0 0 0 3 7 (38884992314176) true).map Grid.toRows)
def box27919_13_gram32_right : Option (Grid 12) := box27919_13_gram32_rightRows.map Grid.ofRows
theorem box27919_13_gram32_right_eq : splitChild? row27919Orientation.signs box27919_13_gram32_run0 0 0 3 7 (38884992314176) true = box27919_13_gram32_right := by decide +kernel

theorem box27919_13_gram57_run : box27919_13_gram17_right.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram17_right :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram17_right

def box27919_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram17_right 0 0 1 7 (-93328210768595) false).map Grid.toRows)
def box27919_13_gram57_left : Option (Grid 12) := box27919_13_gram57_leftRows.map Grid.ofRows
theorem box27919_13_gram57_left_eq : splitChild? row27919Orientation.signs box27919_13_gram17_right 0 0 1 7 (-93328210768595) false = box27919_13_gram57_left := by decide +kernel

def box27919_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram17_right 0 0 1 7 (-93328210768595) true).map Grid.toRows)
def box27919_13_gram57_right : Option (Grid 12) := box27919_13_gram57_rightRows.map Grid.ofRows
theorem box27919_13_gram57_right_eq : splitChild? row27919Orientation.signs box27919_13_gram17_right 0 0 1 7 (-93328210768595) true = box27919_13_gram57_right := by decide +kernel

def box27919_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram57_left.bind (run row27919Orientation.signs 11 0x4350502121303210b175978385b2b781547182713271))).map Grid.toRows)
def box27919_13_gram58_run0 : Option (Grid 12) := box27919_13_gram58_run0Rows.map Grid.ofRows
theorem box27919_13_gram58_run0_eq : (box27919_13_gram57_left.bind (run row27919Orientation.signs 11 0x4350502121303210b175978385b2b781547182713271)) = box27919_13_gram58_run0 := by decide +kernel

theorem box27919_13_gram58_run : box27919_13_gram57_left.bind (run row27919Orientation.signs 11 0x4350502121303210b175978385b2b781547182713271) = box27919_13_gram58_run0 :=
  box27919_13_gram58_run0_eq

def box27919_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram58_run0 0 0 3 7 (61290392737872) false).map Grid.toRows)
def box27919_13_gram58_left : Option (Grid 12) := box27919_13_gram58_leftRows.map Grid.ofRows
theorem box27919_13_gram58_left_eq : splitChild? row27919Orientation.signs box27919_13_gram58_run0 0 0 3 7 (61290392737872) false = box27919_13_gram58_left := by decide +kernel

def box27919_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram58_run0 0 0 3 7 (61290392737872) true).map Grid.toRows)
def box27919_13_gram58_right : Option (Grid 12) := box27919_13_gram58_rightRows.map Grid.ofRows
theorem box27919_13_gram58_right_eq : splitChild? row27919Orientation.signs box27919_13_gram58_run0 0 0 3 7 (61290392737872) true = box27919_13_gram58_right := by decide +kernel

def box27919_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram57_right.bind (run row27919Orientation.signs 3 0x978343755471))).map Grid.toRows)
def box27919_13_gram83_run0 : Option (Grid 12) := box27919_13_gram83_run0Rows.map Grid.ofRows
theorem box27919_13_gram83_run0_eq : (box27919_13_gram57_right.bind (run row27919Orientation.signs 3 0x978343755471)) = box27919_13_gram83_run0 := by decide +kernel

theorem box27919_13_gram83_run : box27919_13_gram57_right.bind (run row27919Orientation.signs 3 0x978343755471) = box27919_13_gram83_run0 :=
  box27919_13_gram83_run0_eq

def box27919_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram83_run0 0 0 3 7 (61290392737872) false).map Grid.toRows)
def box27919_13_gram83_left : Option (Grid 12) := box27919_13_gram83_leftRows.map Grid.ofRows
theorem box27919_13_gram83_left_eq : splitChild? row27919Orientation.signs box27919_13_gram83_run0 0 0 3 7 (61290392737872) false = box27919_13_gram83_left := by decide +kernel

def box27919_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram83_run0 0 0 3 7 (61290392737872) true).map Grid.toRows)
def box27919_13_gram83_right : Option (Grid 12) := box27919_13_gram83_rightRows.map Grid.ofRows
theorem box27919_13_gram83_right_eq : splitChild? row27919Orientation.signs box27919_13_gram83_run0 0 0 3 7 (61290392737872) true = box27919_13_gram83_right := by decide +kernel

theorem box27919_13_gram119_run : box27919_13_gram15_right.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram15_right :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram15_right

def box27919_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram15_right 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27919_13_gram119_left : Option (Grid 12) := box27919_13_gram119_leftRows.map Grid.ofRows
theorem box27919_13_gram119_left_eq : splitChild? row27919Orientation.signs box27919_13_gram15_right 0 0 1 7 (-71446237879839) false = box27919_13_gram119_left := by decide +kernel

def box27919_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram15_right 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27919_13_gram119_right : Option (Grid 12) := box27919_13_gram119_rightRows.map Grid.ofRows
theorem box27919_13_gram119_right_eq : splitChild? row27919Orientation.signs box27919_13_gram15_right 0 0 1 7 (-71446237879839) true = box27919_13_gram119_right := by decide +kernel

def box27919_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram119_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_13_gram120_run0 : Option (Grid 12) := box27919_13_gram120_run0Rows.map Grid.ofRows
theorem box27919_13_gram120_run0_eq : (box27919_13_gram119_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_13_gram120_run0 := by decide +kernel

theorem box27919_13_gram120_run : box27919_13_gram119_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_13_gram120_run0 :=
  box27919_13_gram120_run0_eq

def box27919_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram120_run0 0 0 3 7 (94898493373416) false).map Grid.toRows)
def box27919_13_gram120_left : Option (Grid 12) := box27919_13_gram120_leftRows.map Grid.ofRows
theorem box27919_13_gram120_left_eq : splitChild? row27919Orientation.signs box27919_13_gram120_run0 0 0 3 7 (94898493373416) false = box27919_13_gram120_left := by decide +kernel

def box27919_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram120_run0 0 0 3 7 (94898493373416) true).map Grid.toRows)
def box27919_13_gram120_right : Option (Grid 12) := box27919_13_gram120_rightRows.map Grid.ofRows
theorem box27919_13_gram120_right_eq : splitChild? row27919Orientation.signs box27919_13_gram120_run0 0 0 3 7 (94898493373416) true = box27919_13_gram120_right := by decide +kernel

theorem box27919_13_gram121_run : box27919_13_gram120_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram120_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram120_left

def box27919_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram120_left 0 0 1 7 (-93328210768595) false).map Grid.toRows)
def box27919_13_gram121_left : Option (Grid 12) := box27919_13_gram121_leftRows.map Grid.ofRows
theorem box27919_13_gram121_left_eq : splitChild? row27919Orientation.signs box27919_13_gram120_left 0 0 1 7 (-93328210768595) false = box27919_13_gram121_left := by decide +kernel

def box27919_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram120_left 0 0 1 7 (-93328210768595) true).map Grid.toRows)
def box27919_13_gram121_right : Option (Grid 12) := box27919_13_gram121_rightRows.map Grid.ofRows
theorem box27919_13_gram121_right_eq : splitChild? row27919Orientation.signs box27919_13_gram120_left 0 0 1 7 (-93328210768595) true = box27919_13_gram121_right := by decide +kernel

def box27919_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram121_right.bind (run row27919Orientation.signs 3 0x854181735471))).map Grid.toRows)
def box27919_13_gram133_run0 : Option (Grid 12) := box27919_13_gram133_run0Rows.map Grid.ofRows
theorem box27919_13_gram133_run0_eq : (box27919_13_gram121_right.bind (run row27919Orientation.signs 3 0x854181735471)) = box27919_13_gram133_run0 := by decide +kernel

theorem box27919_13_gram133_run : box27919_13_gram121_right.bind (run row27919Orientation.signs 3 0x854181735471) = box27919_13_gram133_run0 :=
  box27919_13_gram133_run0_eq

def box27919_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram133_run0 0 0 3 7 (83695793161568) false).map Grid.toRows)
def box27919_13_gram133_left : Option (Grid 12) := box27919_13_gram133_leftRows.map Grid.ofRows
theorem box27919_13_gram133_left_eq : splitChild? row27919Orientation.signs box27919_13_gram133_run0 0 0 3 7 (83695793161568) false = box27919_13_gram133_left := by decide +kernel

def box27919_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram133_run0 0 0 3 7 (83695793161568) true).map Grid.toRows)
def box27919_13_gram133_right : Option (Grid 12) := box27919_13_gram133_rightRows.map Grid.ofRows
theorem box27919_13_gram133_right_eq : splitChild? row27919Orientation.signs box27919_13_gram133_run0 0 0 3 7 (83695793161568) true = box27919_13_gram133_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
