module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30498_9_start : Option (Grid 12) := box30498_9_startRows.map Grid.ofRows
theorem box30498_9_start_eq : (some (angleStart row30498Pattern row30498Cuts (207112806300908, 207482242207841))) = box30498_9_start := by decide +kernel

def box30498_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_start.bind (run row30498Orientation.signs 5 0x5497a397a28695746082))).map Grid.toRows)
def box30498_9_gram0_run0 : Option (Grid 12) := box30498_9_gram0_run0Rows.map Grid.ofRows
theorem box30498_9_gram0_run0_eq : (box30498_9_start.bind (run row30498Orientation.signs 5 0x5497a397a28695746082)) = box30498_9_gram0_run0 := by decide +kernel

theorem box30498_9_gram0_run : box30498_9_start.bind (run row30498Orientation.signs 5 0x5497a397a28695746082) = box30498_9_gram0_run0 :=
  box30498_9_gram0_run0_eq

def box30498_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram0_run0 0 0 2 10 (-114872357371954) false).map Grid.toRows)
def box30498_9_gram0_left : Option (Grid 12) := box30498_9_gram0_leftRows.map Grid.ofRows
theorem box30498_9_gram0_left_eq : splitChild? row30498Orientation.signs box30498_9_gram0_run0 0 0 2 10 (-114872357371954) false = box30498_9_gram0_left := by decide +kernel

def box30498_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram0_run0 0 0 2 10 (-114872357371954) true).map Grid.toRows)
def box30498_9_gram0_right : Option (Grid 12) := box30498_9_gram0_rightRows.map Grid.ofRows
theorem box30498_9_gram0_right_eq : splitChild? row30498Orientation.signs box30498_9_gram0_run0 0 0 2 10 (-114872357371954) true = box30498_9_gram0_right := by decide +kernel

def box30498_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_9_gram2_run0 : Option (Grid 12) := box30498_9_gram2_run0Rows.map Grid.ofRows
theorem box30498_9_gram2_run0_eq : (box30498_9_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_9_gram2_run0 := by decide +kernel

theorem box30498_9_gram2_run : box30498_9_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_9_gram2_run0 :=
  box30498_9_gram2_run0_eq

def box30498_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram2_run0 0 0 5 10 (99105104960547) false).map Grid.toRows)
def box30498_9_gram2_left : Option (Grid 12) := box30498_9_gram2_leftRows.map Grid.ofRows
theorem box30498_9_gram2_left_eq : splitChild? row30498Orientation.signs box30498_9_gram2_run0 0 0 5 10 (99105104960547) false = box30498_9_gram2_left := by decide +kernel

def box30498_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram2_run0 0 0 5 10 (99105104960547) true).map Grid.toRows)
def box30498_9_gram2_right : Option (Grid 12) := box30498_9_gram2_rightRows.map Grid.ofRows
theorem box30498_9_gram2_right_eq : splitChild? row30498Orientation.signs box30498_9_gram2_run0 0 0 5 10 (99105104960547) true = box30498_9_gram2_right := by decide +kernel

theorem box30498_9_gram3_run : box30498_9_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram2_left

def box30498_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram2_left 0 0 2 10 (-69094882116934) false).map Grid.toRows)
def box30498_9_gram3_left : Option (Grid 12) := box30498_9_gram3_leftRows.map Grid.ofRows
theorem box30498_9_gram3_left_eq : splitChild? row30498Orientation.signs box30498_9_gram2_left 0 0 2 10 (-69094882116934) false = box30498_9_gram3_left := by decide +kernel

def box30498_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram2_left 0 0 2 10 (-69094882116934) true).map Grid.toRows)
def box30498_9_gram3_right : Option (Grid 12) := box30498_9_gram3_rightRows.map Grid.ofRows
theorem box30498_9_gram3_right_eq : splitChild? row30498Orientation.signs box30498_9_gram2_left 0 0 2 10 (-69094882116934) true = box30498_9_gram3_right := by decide +kernel

def box30498_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_9_gram4_run0 : Option (Grid 12) := box30498_9_gram4_run0Rows.map Grid.ofRows
theorem box30498_9_gram4_run0_eq : (box30498_9_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_9_gram4_run0 := by decide +kernel

theorem box30498_9_gram4_run : box30498_9_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_9_gram4_run0 :=
  box30498_9_gram4_run0_eq

def box30498_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_run0 0 0 5 10 (61211255911230) false).map Grid.toRows)
def box30498_9_gram4_left : Option (Grid 12) := box30498_9_gram4_leftRows.map Grid.ofRows
theorem box30498_9_gram4_left_eq : splitChild? row30498Orientation.signs box30498_9_gram4_run0 0 0 5 10 (61211255911230) false = box30498_9_gram4_left := by decide +kernel

def box30498_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_run0 0 0 5 10 (61211255911230) true).map Grid.toRows)
def box30498_9_gram4_right : Option (Grid 12) := box30498_9_gram4_rightRows.map Grid.ofRows
theorem box30498_9_gram4_right_eq : splitChild? row30498Orientation.signs box30498_9_gram4_run0 0 0 5 10 (61211255911230) true = box30498_9_gram4_right := by decide +kernel

theorem box30498_9_gram22_run : box30498_9_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram4_right

def box30498_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_right 0 0 2 10 (-91983619744444) false).map Grid.toRows)
def box30498_9_gram22_left : Option (Grid 12) := box30498_9_gram22_leftRows.map Grid.ofRows
theorem box30498_9_gram22_left_eq : splitChild? row30498Orientation.signs box30498_9_gram4_right 0 0 2 10 (-91983619744444) false = box30498_9_gram22_left := by decide +kernel

def box30498_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_right 0 0 2 10 (-91983619744444) true).map Grid.toRows)
def box30498_9_gram22_right : Option (Grid 12) := box30498_9_gram22_rightRows.map Grid.ofRows
theorem box30498_9_gram22_right_eq : splitChild? row30498Orientation.signs box30498_9_gram4_right 0 0 2 10 (-91983619744444) true = box30498_9_gram22_right := by decide +kernel

def box30498_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram22_right.bind (run row30498Orientation.signs 4 0x876242a770a676a2))).map Grid.toRows)
def box30498_9_gram34_run0 : Option (Grid 12) := box30498_9_gram34_run0Rows.map Grid.ofRows
theorem box30498_9_gram34_run0_eq : (box30498_9_gram22_right.bind (run row30498Orientation.signs 4 0x876242a770a676a2)) = box30498_9_gram34_run0 := by decide +kernel

theorem box30498_9_gram34_run : box30498_9_gram22_right.bind (run row30498Orientation.signs 4 0x876242a770a676a2) = box30498_9_gram34_run0 :=
  box30498_9_gram34_run0_eq

def box30498_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram34_run0 0 0 5 10 (80158180435888) false).map Grid.toRows)
def box30498_9_gram34_left : Option (Grid 12) := box30498_9_gram34_leftRows.map Grid.ofRows
theorem box30498_9_gram34_left_eq : splitChild? row30498Orientation.signs box30498_9_gram34_run0 0 0 5 10 (80158180435888) false = box30498_9_gram34_left := by decide +kernel

def box30498_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram34_run0 0 0 5 10 (80158180435888) true).map Grid.toRows)
def box30498_9_gram34_right : Option (Grid 12) := box30498_9_gram34_rightRows.map Grid.ofRows
theorem box30498_9_gram34_right_eq : splitChild? row30498Orientation.signs box30498_9_gram34_run0 0 0 5 10 (80158180435888) true = box30498_9_gram34_right := by decide +kernel

def box30498_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
def box30498_9_gram60_run0 : Option (Grid 12) := box30498_9_gram60_run0Rows.map Grid.ofRows
theorem box30498_9_gram60_run0_eq : (box30498_9_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_9_gram60_run0 := by decide +kernel

theorem box30498_9_gram60_run : box30498_9_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_9_gram60_run0 :=
  box30498_9_gram60_run0_eq

def box30498_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram60_run0 0 0 2 10 (-69094882116934) false).map Grid.toRows)
def box30498_9_gram60_left : Option (Grid 12) := box30498_9_gram60_leftRows.map Grid.ofRows
theorem box30498_9_gram60_left_eq : splitChild? row30498Orientation.signs box30498_9_gram60_run0 0 0 2 10 (-69094882116934) false = box30498_9_gram60_left := by decide +kernel

def box30498_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram60_run0 0 0 2 10 (-69094882116934) true).map Grid.toRows)
def box30498_9_gram60_right : Option (Grid 12) := box30498_9_gram60_rightRows.map Grid.ofRows
theorem box30498_9_gram60_right_eq : splitChild? row30498Orientation.signs box30498_9_gram60_run0 0 0 2 10 (-69094882116934) true = box30498_9_gram60_right := by decide +kernel

def box30498_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082))).map Grid.toRows)
def box30498_9_gram61_run0 : Option (Grid 12) := box30498_9_gram61_run0Rows.map Grid.ofRows
theorem box30498_9_gram61_run0_eq : (box30498_9_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082)) = box30498_9_gram61_run0 := by decide +kernel

theorem box30498_9_gram61_run : box30498_9_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082) = box30498_9_gram61_run0 :=
  box30498_9_gram61_run0_eq

def box30498_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram61_run0 0 0 5 10 (132309877312977) false).map Grid.toRows)
def box30498_9_gram61_left : Option (Grid 12) := box30498_9_gram61_leftRows.map Grid.ofRows
theorem box30498_9_gram61_left_eq : splitChild? row30498Orientation.signs box30498_9_gram61_run0 0 0 5 10 (132309877312977) false = box30498_9_gram61_left := by decide +kernel

def box30498_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram61_run0 0 0 5 10 (132309877312977) true).map Grid.toRows)
def box30498_9_gram61_right : Option (Grid 12) := box30498_9_gram61_rightRows.map Grid.ofRows
theorem box30498_9_gram61_right_eq : splitChild? row30498Orientation.signs box30498_9_gram61_run0 0 0 5 10 (132309877312977) true = box30498_9_gram61_right := by decide +kernel

theorem box30498_9_gram62_run : box30498_9_gram61_left.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram61_left :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram61_left

def box30498_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram61_left 0 0 2 10 (-91983619744444) false).map Grid.toRows)
def box30498_9_gram62_left : Option (Grid 12) := box30498_9_gram62_leftRows.map Grid.ofRows
theorem box30498_9_gram62_left_eq : splitChild? row30498Orientation.signs box30498_9_gram61_left 0 0 2 10 (-91983619744444) false = box30498_9_gram62_left := by decide +kernel

def box30498_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram61_left 0 0 2 10 (-91983619744444) true).map Grid.toRows)
def box30498_9_gram62_right : Option (Grid 12) := box30498_9_gram62_rightRows.map Grid.ofRows
theorem box30498_9_gram62_right_eq : splitChild? row30498Orientation.signs box30498_9_gram61_left 0 0 2 10 (-91983619744444) true = box30498_9_gram62_right := by decide +kernel

def box30498_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram62_right.bind (run row30498Orientation.signs 3 0x876270a676a2))).map Grid.toRows)
def box30498_9_gram64_run0 : Option (Grid 12) := box30498_9_gram64_run0Rows.map Grid.ofRows
theorem box30498_9_gram64_run0_eq : (box30498_9_gram62_right.bind (run row30498Orientation.signs 3 0x876270a676a2)) = box30498_9_gram64_run0 := by decide +kernel

theorem box30498_9_gram64_run : box30498_9_gram62_right.bind (run row30498Orientation.signs 3 0x876270a676a2) = box30498_9_gram64_run0 :=
  box30498_9_gram64_run0_eq

def box30498_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram64_run0 0 0 5 10 (115707491136762) false).map Grid.toRows)
def box30498_9_gram64_left : Option (Grid 12) := box30498_9_gram64_leftRows.map Grid.ofRows
theorem box30498_9_gram64_left_eq : splitChild? row30498Orientation.signs box30498_9_gram64_run0 0 0 5 10 (115707491136762) false = box30498_9_gram64_left := by decide +kernel

def box30498_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram64_run0 0 0 5 10 (115707491136762) true).map Grid.toRows)
def box30498_9_gram64_right : Option (Grid 12) := box30498_9_gram64_rightRows.map Grid.ofRows
theorem box30498_9_gram64_right_eq : splitChild? row30498Orientation.signs box30498_9_gram64_run0 0 0 5 10 (115707491136762) true = box30498_9_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
