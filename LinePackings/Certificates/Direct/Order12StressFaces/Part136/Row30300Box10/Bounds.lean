module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30300_10_start : Option (Grid 12) := box30300_10_startRows.map Grid.ofRows
theorem box30300_10_start_eq : (some (angleStart row30300Pattern row30300Cuts (207482242207841, 207851678114774))) = box30300_10_start := by decide +kernel

def box30300_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_start.bind (run row30300Orientation.signs 6 0x603232606032326096b87263))).map Grid.toRows)
def box30300_10_gram0_run0 : Option (Grid 12) := box30300_10_gram0_run0Rows.map Grid.ofRows
theorem box30300_10_gram0_run0_eq : (box30300_10_start.bind (run row30300Orientation.signs 6 0x603232606032326096b87263)) = box30300_10_gram0_run0 := by decide +kernel

theorem box30300_10_gram0_run : box30300_10_start.bind (run row30300Orientation.signs 6 0x603232606032326096b87263) = box30300_10_gram0_run0 :=
  box30300_10_gram0_run0_eq

def box30300_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram0_run0 0 0 4 5 (114179307592387) false).map Grid.toRows)
def box30300_10_gram0_left : Option (Grid 12) := box30300_10_gram0_leftRows.map Grid.ofRows
theorem box30300_10_gram0_left_eq : splitChild? row30300Orientation.signs box30300_10_gram0_run0 0 0 4 5 (114179307592387) false = box30300_10_gram0_left := by decide +kernel

def box30300_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram0_run0 0 0 4 5 (114179307592387) true).map Grid.toRows)
def box30300_10_gram0_right : Option (Grid 12) := box30300_10_gram0_rightRows.map Grid.ofRows
theorem box30300_10_gram0_right_eq : splitChild? row30300Orientation.signs box30300_10_gram0_run0 0 0 4 5 (114179307592387) true = box30300_10_gram0_right := by decide +kernel

theorem box30300_10_gram1_run : box30300_10_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram0_left

def box30300_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram0_left 0 0 5 6 (106455922269873) false).map Grid.toRows)
def box30300_10_gram1_left : Option (Grid 12) := box30300_10_gram1_leftRows.map Grid.ofRows
theorem box30300_10_gram1_left_eq : splitChild? row30300Orientation.signs box30300_10_gram0_left 0 0 5 6 (106455922269873) false = box30300_10_gram1_left := by decide +kernel

def box30300_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram0_left 0 0 5 6 (106455922269873) true).map Grid.toRows)
def box30300_10_gram1_right : Option (Grid 12) := box30300_10_gram1_rightRows.map Grid.ofRows
theorem box30300_10_gram1_right_eq : splitChild? row30300Orientation.signs box30300_10_gram0_left 0 0 5 6 (106455922269873) true = box30300_10_gram1_right := by decide +kernel

theorem box30300_10_gram2_run : box30300_10_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram1_left

def box30300_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram1_left 0 0 4 5 (69292513228318) false).map Grid.toRows)
def box30300_10_gram2_left : Option (Grid 12) := box30300_10_gram2_leftRows.map Grid.ofRows
theorem box30300_10_gram2_left_eq : splitChild? row30300Orientation.signs box30300_10_gram1_left 0 0 4 5 (69292513228318) false = box30300_10_gram2_left := by decide +kernel

def box30300_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram1_left 0 0 4 5 (69292513228318) true).map Grid.toRows)
def box30300_10_gram2_right : Option (Grid 12) := box30300_10_gram2_rightRows.map Grid.ofRows
theorem box30300_10_gram2_right_eq : splitChild? row30300Orientation.signs box30300_10_gram1_left 0 0 4 5 (69292513228318) true = box30300_10_gram2_right := by decide +kernel

def box30300_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_10_gram4_run0 : Option (Grid 12) := box30300_10_gram4_run0Rows.map Grid.ofRows
theorem box30300_10_gram4_run0_eq : (box30300_10_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_10_gram4_run0 := by decide +kernel

theorem box30300_10_gram4_run : box30300_10_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_10_gram4_run0 :=
  box30300_10_gram4_run0_eq

def box30300_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram4_run0 0 0 5 6 (65430820567061) false).map Grid.toRows)
def box30300_10_gram4_left : Option (Grid 12) := box30300_10_gram4_leftRows.map Grid.ofRows
theorem box30300_10_gram4_left_eq : splitChild? row30300Orientation.signs box30300_10_gram4_run0 0 0 5 6 (65430820567061) false = box30300_10_gram4_left := by decide +kernel

def box30300_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram4_run0 0 0 5 6 (65430820567061) true).map Grid.toRows)
def box30300_10_gram4_right : Option (Grid 12) := box30300_10_gram4_rightRows.map Grid.ofRows
theorem box30300_10_gram4_right_eq : splitChild? row30300Orientation.signs box30300_10_gram4_run0 0 0 5 6 (65430820567061) true = box30300_10_gram4_right := by decide +kernel

def box30300_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_10_gram5_run0 : Option (Grid 12) := box30300_10_gram5_run0Rows.map Grid.ofRows
theorem box30300_10_gram5_run0_eq : (box30300_10_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_10_gram5_run0 := by decide +kernel

theorem box30300_10_gram5_run : box30300_10_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_10_gram5_run0 :=
  box30300_10_gram5_run0_eq

def box30300_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram5_run0 0 0 4 5 (91735910410352) false).map Grid.toRows)
def box30300_10_gram5_left : Option (Grid 12) := box30300_10_gram5_leftRows.map Grid.ofRows
theorem box30300_10_gram5_left_eq : splitChild? row30300Orientation.signs box30300_10_gram5_run0 0 0 4 5 (91735910410352) false = box30300_10_gram5_left := by decide +kernel

def box30300_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram5_run0 0 0 4 5 (91735910410352) true).map Grid.toRows)
def box30300_10_gram5_right : Option (Grid 12) := box30300_10_gram5_rightRows.map Grid.ofRows
theorem box30300_10_gram5_right_eq : splitChild? row30300Orientation.signs box30300_10_gram5_run0 0 0 4 5 (91735910410352) true = box30300_10_gram5_right := by decide +kernel

theorem box30300_10_gram26_run : box30300_10_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram4_right

def box30300_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram4_right 0 0 4 5 (91735910410352) false).map Grid.toRows)
def box30300_10_gram26_left : Option (Grid 12) := box30300_10_gram26_leftRows.map Grid.ofRows
theorem box30300_10_gram26_left_eq : splitChild? row30300Orientation.signs box30300_10_gram4_right 0 0 4 5 (91735910410352) false = box30300_10_gram26_left := by decide +kernel

def box30300_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram4_right 0 0 4 5 (91735910410352) true).map Grid.toRows)
def box30300_10_gram26_right : Option (Grid 12) := box30300_10_gram26_rightRows.map Grid.ofRows
theorem box30300_10_gram26_right_eq : splitChild? row30300Orientation.signs box30300_10_gram4_right 0 0 4 5 (91735910410352) true = box30300_10_gram26_right := by decide +kernel

def box30300_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram26_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
def box30300_10_gram50_run0 : Option (Grid 12) := box30300_10_gram50_run0Rows.map Grid.ofRows
theorem box30300_10_gram50_run0_eq : (box30300_10_gram26_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_10_gram50_run0 := by decide +kernel

theorem box30300_10_gram50_run : box30300_10_gram26_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_10_gram50_run0 :=
  box30300_10_gram50_run0_eq

def box30300_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram50_run0 0 0 5 6 (85943371418467) false).map Grid.toRows)
def box30300_10_gram50_left : Option (Grid 12) := box30300_10_gram50_leftRows.map Grid.ofRows
theorem box30300_10_gram50_left_eq : splitChild? row30300Orientation.signs box30300_10_gram50_run0 0 0 5 6 (85943371418467) false = box30300_10_gram50_left := by decide +kernel

def box30300_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram50_run0 0 0 5 6 (85943371418467) true).map Grid.toRows)
def box30300_10_gram50_right : Option (Grid 12) := box30300_10_gram50_rightRows.map Grid.ofRows
theorem box30300_10_gram50_right_eq : splitChild? row30300Orientation.signs box30300_10_gram50_run0 0 0 5 6 (85943371418467) true = box30300_10_gram50_right := by decide +kernel

def box30300_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486a2548254654250425041))).map Grid.toRows)
def box30300_10_gram100_run0 : Option (Grid 12) := box30300_10_gram100_run0Rows.map Grid.ofRows
theorem box30300_10_gram100_run0_eq : (box30300_10_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486a2548254654250425041)) = box30300_10_gram100_run0 := by decide +kernel

theorem box30300_10_gram100_run : box30300_10_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486a2548254654250425041) = box30300_10_gram100_run0 :=
  box30300_10_gram100_run0_eq

def box30300_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram100_run0 0 0 5 6 (79033089006351) false).map Grid.toRows)
def box30300_10_gram100_left : Option (Grid 12) := box30300_10_gram100_leftRows.map Grid.ofRows
theorem box30300_10_gram100_left_eq : splitChild? row30300Orientation.signs box30300_10_gram100_run0 0 0 5 6 (79033089006351) false = box30300_10_gram100_left := by decide +kernel

def box30300_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram100_run0 0 0 5 6 (79033089006351) true).map Grid.toRows)
def box30300_10_gram100_right : Option (Grid 12) := box30300_10_gram100_rightRows.map Grid.ofRows
theorem box30300_10_gram100_right_eq : splitChild? row30300Orientation.signs box30300_10_gram100_run0 0 0 5 6 (79033089006351) true = box30300_10_gram100_right := by decide +kernel

def box30300_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram100_left.bind (run row30300Orientation.signs 2 0x90415486))).map Grid.toRows)
def box30300_10_gram101_run0 : Option (Grid 12) := box30300_10_gram101_run0Rows.map Grid.ofRows
theorem box30300_10_gram101_run0_eq : (box30300_10_gram100_left.bind (run row30300Orientation.signs 2 0x90415486)) = box30300_10_gram101_run0 := by decide +kernel

theorem box30300_10_gram101_run : box30300_10_gram100_left.bind (run row30300Orientation.signs 2 0x90415486) = box30300_10_gram101_run0 :=
  box30300_10_gram101_run0_eq

def box30300_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram101_run0 0 0 4 5 (141724926794713) false).map Grid.toRows)
def box30300_10_gram101_left : Option (Grid 12) := box30300_10_gram101_leftRows.map Grid.ofRows
theorem box30300_10_gram101_left_eq : splitChild? row30300Orientation.signs box30300_10_gram101_run0 0 0 4 5 (141724926794713) false = box30300_10_gram101_left := by decide +kernel

def box30300_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram101_run0 0 0 4 5 (141724926794713) true).map Grid.toRows)
def box30300_10_gram101_right : Option (Grid 12) := box30300_10_gram101_rightRows.map Grid.ofRows
theorem box30300_10_gram101_right_eq : splitChild? row30300Orientation.signs box30300_10_gram101_run0 0 0 4 5 (141724926794713) true = box30300_10_gram101_right := by decide +kernel

theorem box30300_10_gram102_run : box30300_10_gram101_left.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram101_left :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram101_left

def box30300_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram101_left 0 0 5 6 (51719403935300) false).map Grid.toRows)
def box30300_10_gram102_left : Option (Grid 12) := box30300_10_gram102_leftRows.map Grid.ofRows
theorem box30300_10_gram102_left_eq : splitChild? row30300Orientation.signs box30300_10_gram101_left 0 0 5 6 (51719403935300) false = box30300_10_gram102_left := by decide +kernel

def box30300_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram101_left 0 0 5 6 (51719403935300) true).map Grid.toRows)
def box30300_10_gram102_right : Option (Grid 12) := box30300_10_gram102_rightRows.map Grid.ofRows
theorem box30300_10_gram102_right_eq : splitChild? row30300Orientation.signs box30300_10_gram101_left 0 0 5 6 (51719403935300) true = box30300_10_gram102_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
