module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11104_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11104_12_start : Option (Grid 12) := box11104_12_startRows.map Grid.ofRows
theorem box11104_12_start_eq : (some (angleStart row11104Pattern row11104Cuts (208221114021707, 208590549928640))) = box11104_12_start := by decide +kernel

def box11104_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_start.bind (run row11104Orientation.signs 3 0xa7b95142a042))).map Grid.toRows)
def box11104_12_gram0_run0 : Option (Grid 12) := box11104_12_gram0_run0Rows.map Grid.ofRows
theorem box11104_12_gram0_run0_eq : (box11104_12_start.bind (run row11104Orientation.signs 3 0xa7b95142a042)) = box11104_12_gram0_run0 := by decide +kernel

theorem box11104_12_gram0_run : box11104_12_start.bind (run row11104Orientation.signs 3 0xa7b95142a042) = box11104_12_gram0_run0 :=
  box11104_12_gram0_run0_eq

def box11104_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram0_run0 0 0 3 6 (111728697539011) false).map Grid.toRows)
def box11104_12_gram0_left : Option (Grid 12) := box11104_12_gram0_leftRows.map Grid.ofRows
theorem box11104_12_gram0_left_eq : splitChild? row11104Orientation.signs box11104_12_gram0_run0 0 0 3 6 (111728697539011) false = box11104_12_gram0_left := by decide +kernel

def box11104_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram0_run0 0 0 3 6 (111728697539011) true).map Grid.toRows)
def box11104_12_gram0_right : Option (Grid 12) := box11104_12_gram0_rightRows.map Grid.ofRows
theorem box11104_12_gram0_right_eq : splitChild? row11104Orientation.signs box11104_12_gram0_run0 0 0 3 6 (111728697539011) true = box11104_12_gram0_right := by decide +kernel

theorem box11104_12_gram1_run : box11104_12_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram0_left

def box11104_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram0_left 0 0 3 4 (104622441789191) false).map Grid.toRows)
def box11104_12_gram1_left : Option (Grid 12) := box11104_12_gram1_leftRows.map Grid.ofRows
theorem box11104_12_gram1_left_eq : splitChild? row11104Orientation.signs box11104_12_gram0_left 0 0 3 4 (104622441789191) false = box11104_12_gram1_left := by decide +kernel

def box11104_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram0_left 0 0 3 4 (104622441789191) true).map Grid.toRows)
def box11104_12_gram1_right : Option (Grid 12) := box11104_12_gram1_rightRows.map Grid.ofRows
theorem box11104_12_gram1_right_eq : splitChild? row11104Orientation.signs box11104_12_gram0_left 0 0 3 4 (104622441789191) true = box11104_12_gram1_right := by decide +kernel

def box11104_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
def box11104_12_gram2_run0 : Option (Grid 12) := box11104_12_gram2_run0Rows.map Grid.ofRows
theorem box11104_12_gram2_run0_eq : (box11104_12_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_12_gram2_run0 := by decide +kernel

theorem box11104_12_gram2_run : box11104_12_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_12_gram2_run0 :=
  box11104_12_gram2_run0_eq

def box11104_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_run0 0 0 3 6 (69158429511734) false).map Grid.toRows)
def box11104_12_gram2_left : Option (Grid 12) := box11104_12_gram2_leftRows.map Grid.ofRows
theorem box11104_12_gram2_left_eq : splitChild? row11104Orientation.signs box11104_12_gram2_run0 0 0 3 6 (69158429511734) false = box11104_12_gram2_left := by decide +kernel

def box11104_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_run0 0 0 3 6 (69158429511734) true).map Grid.toRows)
def box11104_12_gram2_right : Option (Grid 12) := box11104_12_gram2_rightRows.map Grid.ofRows
theorem box11104_12_gram2_right_eq : splitChild? row11104Orientation.signs box11104_12_gram2_run0 0 0 3 6 (69158429511734) true = box11104_12_gram2_right := by decide +kernel

theorem box11104_12_gram3_run : box11104_12_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram2_left

def box11104_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_left 0 0 3 4 (65605301636824) false).map Grid.toRows)
def box11104_12_gram3_left : Option (Grid 12) := box11104_12_gram3_leftRows.map Grid.ofRows
theorem box11104_12_gram3_left_eq : splitChild? row11104Orientation.signs box11104_12_gram2_left 0 0 3 4 (65605301636824) false = box11104_12_gram3_left := by decide +kernel

def box11104_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_left 0 0 3 4 (65605301636824) true).map Grid.toRows)
def box11104_12_gram3_right : Option (Grid 12) := box11104_12_gram3_rightRows.map Grid.ofRows
theorem box11104_12_gram3_right_eq : splitChild? row11104Orientation.signs box11104_12_gram2_left 0 0 3 4 (65605301636824) true = box11104_12_gram3_right := by decide +kernel

theorem box11104_12_gram34_run : box11104_12_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram2_right

def box11104_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_right 0 0 3 4 (65605301636824) false).map Grid.toRows)
def box11104_12_gram34_left : Option (Grid 12) := box11104_12_gram34_leftRows.map Grid.ofRows
theorem box11104_12_gram34_left_eq : splitChild? row11104Orientation.signs box11104_12_gram2_right 0 0 3 4 (65605301636824) false = box11104_12_gram34_left := by decide +kernel

def box11104_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram2_right 0 0 3 4 (65605301636824) true).map Grid.toRows)
def box11104_12_gram34_right : Option (Grid 12) := box11104_12_gram34_rightRows.map Grid.ofRows
theorem box11104_12_gram34_right_eq : splitChild? row11104Orientation.signs box11104_12_gram2_right 0 0 3 4 (65605301636824) true = box11104_12_gram34_right := by decide +kernel

theorem box11104_12_gram35_run : box11104_12_gram34_left.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram34_left :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram34_left

def box11104_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram34_left 0 0 3 6 (90443563525372) false).map Grid.toRows)
def box11104_12_gram35_left : Option (Grid 12) := box11104_12_gram35_leftRows.map Grid.ofRows
theorem box11104_12_gram35_left_eq : splitChild? row11104Orientation.signs box11104_12_gram34_left 0 0 3 6 (90443563525372) false = box11104_12_gram35_left := by decide +kernel

def box11104_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram34_left 0 0 3 6 (90443563525372) true).map Grid.toRows)
def box11104_12_gram35_right : Option (Grid 12) := box11104_12_gram35_rightRows.map Grid.ofRows
theorem box11104_12_gram35_right_eq : splitChild? row11104Orientation.signs box11104_12_gram34_left 0 0 3 6 (90443563525372) true = box11104_12_gram35_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
