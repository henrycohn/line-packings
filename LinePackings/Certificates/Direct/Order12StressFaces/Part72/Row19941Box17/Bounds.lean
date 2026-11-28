module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_17_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206928088347442, 207112806300908)))).map Grid.toRows)
def box19941_17_start : Option (Grid 12) := box19941_17_startRows.map Grid.ofRows
theorem box19941_17_start_eq : (some (angleStart row19941Pattern row19941Cuts (206928088347442, 207112806300908))) = box19941_17_start := by decide +kernel

def box19941_17_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_start.bind (run row19941Orientation.signs 18 0x213032102153321021532130321021532130321021532130321021533251753121303210))).map Grid.toRows)
def box19941_17_gram0_run0 : Option (Grid 12) := box19941_17_gram0_run0Rows.map Grid.ofRows
theorem box19941_17_gram0_run0_eq : (box19941_17_start.bind (run row19941Orientation.signs 18 0x213032102153321021532130321021532130321021532130321021533251753121303210)) = box19941_17_gram0_run0 := by decide +kernel

theorem box19941_17_gram0_run : box19941_17_start.bind (run row19941Orientation.signs 18 0x213032102153321021532130321021532130321021532130321021533251753121303210) = box19941_17_gram0_run0 :=
  box19941_17_gram0_run0_eq

def box19941_17_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram0_run0 0 0 1 11 (114943392244299) false).map Grid.toRows)
def box19941_17_gram0_left : Option (Grid 12) := box19941_17_gram0_leftRows.map Grid.ofRows
theorem box19941_17_gram0_left_eq : splitChild? row19941Orientation.signs box19941_17_gram0_run0 0 0 1 11 (114943392244299) false = box19941_17_gram0_left := by decide +kernel

def box19941_17_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram0_run0 0 0 1 11 (114943392244299) true).map Grid.toRows)
def box19941_17_gram0_right : Option (Grid 12) := box19941_17_gram0_rightRows.map Grid.ofRows
theorem box19941_17_gram0_right_eq : splitChild? row19941Orientation.signs box19941_17_gram0_run0 0 0 1 11 (114943392244299) true = box19941_17_gram0_right := by decide +kernel

def box19941_17_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram0_left.bind (run row19941Orientation.signs 22 0x6571615360525021823021306320612042103210725321533210215360526032502121303210215321303210))).map Grid.toRows)
def box19941_17_gram1_run0 : Option (Grid 12) := box19941_17_gram1_run0Rows.map Grid.ofRows
theorem box19941_17_gram1_run0_eq : (box19941_17_gram0_left.bind (run row19941Orientation.signs 22 0x6571615360525021823021306320612042103210725321533210215360526032502121303210215321303210)) = box19941_17_gram1_run0 := by decide +kernel

theorem box19941_17_gram1_run : box19941_17_gram0_left.bind (run row19941Orientation.signs 22 0x6571615360525021823021306320612042103210725321533210215360526032502121303210215321303210) = box19941_17_gram1_run0 :=
  box19941_17_gram1_run0_eq

def box19941_17_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram1_run0 0 0 3 11 (-114943392244299) false).map Grid.toRows)
def box19941_17_gram1_left : Option (Grid 12) := box19941_17_gram1_leftRows.map Grid.ofRows
theorem box19941_17_gram1_left_eq : splitChild? row19941Orientation.signs box19941_17_gram1_run0 0 0 3 11 (-114943392244299) false = box19941_17_gram1_left := by decide +kernel

def box19941_17_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram1_run0 0 0 3 11 (-114943392244299) true).map Grid.toRows)
def box19941_17_gram1_right : Option (Grid 12) := box19941_17_gram1_rightRows.map Grid.ofRows
theorem box19941_17_gram1_right_eq : splitChild? row19941Orientation.signs box19941_17_gram1_run0 0 0 3 11 (-114943392244299) true = box19941_17_gram1_right := by decide +kernel

def box19941_17_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_17_gram2_run0 : Option (Grid 12) := box19941_17_gram2_run0Rows.map Grid.ofRows
theorem box19941_17_gram2_run0_eq : (box19941_17_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_17_gram2_run0 := by decide +kernel

theorem box19941_17_gram2_run : box19941_17_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_17_gram2_run0 :=
  box19941_17_gram2_run0_eq

def box19941_17_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_run0 0 0 4 11 (114943392244299) false).map Grid.toRows)
def box19941_17_gram2_left : Option (Grid 12) := box19941_17_gram2_leftRows.map Grid.ofRows
theorem box19941_17_gram2_left_eq : splitChild? row19941Orientation.signs box19941_17_gram2_run0 0 0 4 11 (114943392244299) false = box19941_17_gram2_left := by decide +kernel

def box19941_17_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_run0 0 0 4 11 (114943392244299) true).map Grid.toRows)
def box19941_17_gram2_right : Option (Grid 12) := box19941_17_gram2_rightRows.map Grid.ofRows
theorem box19941_17_gram2_right_eq : splitChild? row19941Orientation.signs box19941_17_gram2_run0 0 0 4 11 (114943392244299) true = box19941_17_gram2_right := by decide +kernel

theorem box19941_17_gram3_run : box19941_17_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram2_left

def box19941_17_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_left 0 0 1 11 (68858685215994) false).map Grid.toRows)
def box19941_17_gram3_left : Option (Grid 12) := box19941_17_gram3_leftRows.map Grid.ofRows
theorem box19941_17_gram3_left_eq : splitChild? row19941Orientation.signs box19941_17_gram2_left 0 0 1 11 (68858685215994) false = box19941_17_gram3_left := by decide +kernel

def box19941_17_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_left 0 0 1 11 (68858685215994) true).map Grid.toRows)
def box19941_17_gram3_right : Option (Grid 12) := box19941_17_gram3_rightRows.map Grid.ofRows
theorem box19941_17_gram3_right_eq : splitChild? row19941Orientation.signs box19941_17_gram2_left 0 0 1 11 (68858685215994) true = box19941_17_gram3_right := by decide +kernel

def box19941_17_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram3_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_17_gram4_run0 : Option (Grid 12) := box19941_17_gram4_run0Rows.map Grid.ofRows
theorem box19941_17_gram4_run0_eq : (box19941_17_gram3_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_17_gram4_run0 := by decide +kernel

theorem box19941_17_gram4_run : box19941_17_gram3_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_17_gram4_run0 :=
  box19941_17_gram4_run0_eq

def box19941_17_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram4_run0 0 0 3 11 (-161028099272604) false).map Grid.toRows)
def box19941_17_gram4_left : Option (Grid 12) := box19941_17_gram4_leftRows.map Grid.ofRows
theorem box19941_17_gram4_left_eq : splitChild? row19941Orientation.signs box19941_17_gram4_run0 0 0 3 11 (-161028099272604) false = box19941_17_gram4_left := by decide +kernel

def box19941_17_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram4_run0 0 0 3 11 (-161028099272604) true).map Grid.toRows)
def box19941_17_gram4_right : Option (Grid 12) := box19941_17_gram4_rightRows.map Grid.ofRows
theorem box19941_17_gram4_right_eq : splitChild? row19941Orientation.signs box19941_17_gram4_run0 0 0 3 11 (-161028099272604) true = box19941_17_gram4_right := by decide +kernel

theorem box19941_17_gram10_run : box19941_17_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram4_right

def box19941_17_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram4_right 0 0 4 11 (68858685215994) false).map Grid.toRows)
def box19941_17_gram10_left : Option (Grid 12) := box19941_17_gram10_leftRows.map Grid.ofRows
theorem box19941_17_gram10_left_eq : splitChild? row19941Orientation.signs box19941_17_gram4_right 0 0 4 11 (68858685215994) false = box19941_17_gram10_left := by decide +kernel

def box19941_17_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram4_right 0 0 4 11 (68858685215994) true).map Grid.toRows)
def box19941_17_gram10_right : Option (Grid 12) := box19941_17_gram10_rightRows.map Grid.ofRows
theorem box19941_17_gram10_right_eq : splitChild? row19941Orientation.signs box19941_17_gram4_right 0 0 4 11 (68858685215994) true = box19941_17_gram10_right := by decide +kernel

theorem box19941_17_gram11_run : box19941_17_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram10_left

def box19941_17_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram10_left 0 0 3 11 (-137985745758452) false).map Grid.toRows)
def box19941_17_gram11_left : Option (Grid 12) := box19941_17_gram11_leftRows.map Grid.ofRows
theorem box19941_17_gram11_left_eq : splitChild? row19941Orientation.signs box19941_17_gram10_left 0 0 3 11 (-137985745758452) false = box19941_17_gram11_left := by decide +kernel

def box19941_17_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram10_left 0 0 3 11 (-137985745758452) true).map Grid.toRows)
def box19941_17_gram11_right : Option (Grid 12) := box19941_17_gram11_rightRows.map Grid.ofRows
theorem box19941_17_gram11_right_eq : splitChild? row19941Orientation.signs box19941_17_gram10_left 0 0 3 11 (-137985745758452) true = box19941_17_gram11_right := by decide +kernel

def box19941_17_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram11_left.bind (run row19941Orientation.signs 5 0x7083817393b887b381b3))).map Grid.toRows)
def box19941_17_gram12_run0 : Option (Grid 12) := box19941_17_gram12_run0Rows.map Grid.ofRows
theorem box19941_17_gram12_run0_eq : (box19941_17_gram11_left.bind (run row19941Orientation.signs 5 0x7083817393b887b381b3)) = box19941_17_gram12_run0 := by decide +kernel

theorem box19941_17_gram12_run : box19941_17_gram11_left.bind (run row19941Orientation.signs 5 0x7083817393b887b381b3) = box19941_17_gram12_run0 :=
  box19941_17_gram12_run0_eq

def box19941_17_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram12_run0 0 0 1 11 (45816331701842) false).map Grid.toRows)
def box19941_17_gram12_left : Option (Grid 12) := box19941_17_gram12_leftRows.map Grid.ofRows
theorem box19941_17_gram12_left_eq : splitChild? row19941Orientation.signs box19941_17_gram12_run0 0 0 1 11 (45816331701842) false = box19941_17_gram12_left := by decide +kernel

def box19941_17_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram12_run0 0 0 1 11 (45816331701842) true).map Grid.toRows)
def box19941_17_gram12_right : Option (Grid 12) := box19941_17_gram12_rightRows.map Grid.ofRows
theorem box19941_17_gram12_right_eq : splitChild? row19941Orientation.signs box19941_17_gram12_run0 0 0 1 11 (45816331701842) true = box19941_17_gram12_right := by decide +kernel

theorem box19941_17_gram47_run : box19941_17_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram11_right

def box19941_17_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram11_right 0 0 1 11 (45816331701842) false).map Grid.toRows)
def box19941_17_gram47_left : Option (Grid 12) := box19941_17_gram47_leftRows.map Grid.ofRows
theorem box19941_17_gram47_left_eq : splitChild? row19941Orientation.signs box19941_17_gram11_right 0 0 1 11 (45816331701842) false = box19941_17_gram47_left := by decide +kernel

def box19941_17_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram11_right 0 0 1 11 (45816331701842) true).map Grid.toRows)
def box19941_17_gram47_right : Option (Grid 12) := box19941_17_gram47_rightRows.map Grid.ofRows
theorem box19941_17_gram47_right_eq : splitChild? row19941Orientation.signs box19941_17_gram11_right 0 0 1 11 (45816331701842) true = box19941_17_gram47_right := by decide +kernel

def box19941_17_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_17_gram113_run0 : Option (Grid 12) := box19941_17_gram113_run0Rows.map Grid.ofRows
theorem box19941_17_gram113_run0_eq : (box19941_17_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_17_gram113_run0 := by decide +kernel

theorem box19941_17_gram113_run : box19941_17_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_17_gram113_run0 :=
  box19941_17_gram113_run0_eq

def box19941_17_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram113_run0 0 0 4 11 (68858685215994) false).map Grid.toRows)
def box19941_17_gram113_left : Option (Grid 12) := box19941_17_gram113_leftRows.map Grid.ofRows
theorem box19941_17_gram113_left_eq : splitChild? row19941Orientation.signs box19941_17_gram113_run0 0 0 4 11 (68858685215994) false = box19941_17_gram113_left := by decide +kernel

def box19941_17_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram113_run0 0 0 4 11 (68858685215994) true).map Grid.toRows)
def box19941_17_gram113_right : Option (Grid 12) := box19941_17_gram113_rightRows.map Grid.ofRows
theorem box19941_17_gram113_right_eq : splitChild? row19941Orientation.signs box19941_17_gram113_run0 0 0 4 11 (68858685215994) true = box19941_17_gram113_right := by decide +kernel

theorem box19941_17_gram114_run : box19941_17_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram113_left

def box19941_17_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram113_left 0 0 1 11 (91901038730146) false).map Grid.toRows)
def box19941_17_gram114_left : Option (Grid 12) := box19941_17_gram114_leftRows.map Grid.ofRows
theorem box19941_17_gram114_left_eq : splitChild? row19941Orientation.signs box19941_17_gram113_left 0 0 1 11 (91901038730146) false = box19941_17_gram114_left := by decide +kernel

def box19941_17_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram113_left 0 0 1 11 (91901038730146) true).map Grid.toRows)
def box19941_17_gram114_right : Option (Grid 12) := box19941_17_gram114_rightRows.map Grid.ofRows
theorem box19941_17_gram114_right_eq : splitChild? row19941Orientation.signs box19941_17_gram113_left 0 0 1 11 (91901038730146) true = box19941_17_gram114_right := by decide +kernel

def box19941_17_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_17_gram161_run0 : Option (Grid 12) := box19941_17_gram161_run0Rows.map Grid.ofRows
theorem box19941_17_gram161_run0_eq : (box19941_17_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_17_gram161_run0 := by decide +kernel

theorem box19941_17_gram161_run : box19941_17_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_17_gram161_run0 :=
  box19941_17_gram161_run0_eq

def box19941_17_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_run0 0 0 4 11 (114943392244299) false).map Grid.toRows)
def box19941_17_gram161_left : Option (Grid 12) := box19941_17_gram161_leftRows.map Grid.ofRows
theorem box19941_17_gram161_left_eq : splitChild? row19941Orientation.signs box19941_17_gram161_run0 0 0 4 11 (114943392244299) false = box19941_17_gram161_left := by decide +kernel

def box19941_17_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_run0 0 0 4 11 (114943392244299) true).map Grid.toRows)
def box19941_17_gram161_right : Option (Grid 12) := box19941_17_gram161_rightRows.map Grid.ofRows
theorem box19941_17_gram161_right_eq : splitChild? row19941Orientation.signs box19941_17_gram161_run0 0 0 4 11 (114943392244299) true = box19941_17_gram161_right := by decide +kernel

theorem box19941_17_gram162_run : box19941_17_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram161_left

def box19941_17_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_left 0 0 1 11 (68858685215994) false).map Grid.toRows)
def box19941_17_gram162_left : Option (Grid 12) := box19941_17_gram162_leftRows.map Grid.ofRows
theorem box19941_17_gram162_left_eq : splitChild? row19941Orientation.signs box19941_17_gram161_left 0 0 1 11 (68858685215994) false = box19941_17_gram162_left := by decide +kernel

def box19941_17_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_left 0 0 1 11 (68858685215994) true).map Grid.toRows)
def box19941_17_gram162_right : Option (Grid 12) := box19941_17_gram162_rightRows.map Grid.ofRows
theorem box19941_17_gram162_right_eq : splitChild? row19941Orientation.signs box19941_17_gram161_left 0 0 1 11 (68858685215994) true = box19941_17_gram162_right := by decide +kernel

theorem box19941_17_gram190_run : box19941_17_gram162_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram162_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram162_right

def box19941_17_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram162_right 0 0 3 11 (-68858685215995) false).map Grid.toRows)
def box19941_17_gram190_left : Option (Grid 12) := box19941_17_gram190_leftRows.map Grid.ofRows
theorem box19941_17_gram190_left_eq : splitChild? row19941Orientation.signs box19941_17_gram162_right 0 0 3 11 (-68858685215995) false = box19941_17_gram190_left := by decide +kernel

def box19941_17_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram162_right 0 0 3 11 (-68858685215995) true).map Grid.toRows)
def box19941_17_gram190_right : Option (Grid 12) := box19941_17_gram190_rightRows.map Grid.ofRows
theorem box19941_17_gram190_right_eq : splitChild? row19941Orientation.signs box19941_17_gram162_right 0 0 3 11 (-68858685215995) true = box19941_17_gram190_right := by decide +kernel

theorem box19941_17_gram191_run : box19941_17_gram190_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram190_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram190_left

def box19941_17_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram190_left 0 0 4 11 (68858685215994) false).map Grid.toRows)
def box19941_17_gram191_left : Option (Grid 12) := box19941_17_gram191_leftRows.map Grid.ofRows
theorem box19941_17_gram191_left_eq : splitChild? row19941Orientation.signs box19941_17_gram190_left 0 0 4 11 (68858685215994) false = box19941_17_gram191_left := by decide +kernel

def box19941_17_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram190_left 0 0 4 11 (68858685215994) true).map Grid.toRows)
def box19941_17_gram191_right : Option (Grid 12) := box19941_17_gram191_rightRows.map Grid.ofRows
theorem box19941_17_gram191_right_eq : splitChild? row19941Orientation.signs box19941_17_gram190_left 0 0 4 11 (68858685215994) true = box19941_17_gram191_right := by decide +kernel

def box19941_17_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram0_right.bind (run row19941Orientation.signs 25 0x657161204210605275326032502121303210725361532153213032102153213032102153213032102153b351b25121303210))).map Grid.toRows)
def box19941_17_gram274_run0 : Option (Grid 12) := box19941_17_gram274_run0Rows.map Grid.ofRows
theorem box19941_17_gram274_run0_eq : (box19941_17_gram0_right.bind (run row19941Orientation.signs 25 0x657161204210605275326032502121303210725361532153213032102153213032102153213032102153b351b25121303210)) = box19941_17_gram274_run0 := by decide +kernel

theorem box19941_17_gram274_run : box19941_17_gram0_right.bind (run row19941Orientation.signs 25 0x657161204210605275326032502121303210725361532153213032102153213032102153213032102153b351b25121303210) = box19941_17_gram274_run0 :=
  box19941_17_gram274_run0_eq

def box19941_17_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_run0 0 0 4 11 (114943392244299) false).map Grid.toRows)
def box19941_17_gram274_left : Option (Grid 12) := box19941_17_gram274_leftRows.map Grid.ofRows
theorem box19941_17_gram274_left_eq : splitChild? row19941Orientation.signs box19941_17_gram274_run0 0 0 4 11 (114943392244299) false = box19941_17_gram274_left := by decide +kernel

def box19941_17_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_run0 0 0 4 11 (114943392244299) true).map Grid.toRows)
def box19941_17_gram274_right : Option (Grid 12) := box19941_17_gram274_rightRows.map Grid.ofRows
theorem box19941_17_gram274_right_eq : splitChild? row19941Orientation.signs box19941_17_gram274_run0 0 0 4 11 (114943392244299) true = box19941_17_gram274_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
