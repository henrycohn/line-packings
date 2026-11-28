module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30498_11_start : Option (Grid 12) := box30498_11_startRows.map Grid.ofRows
theorem box30498_11_start_eq : (some (angleStart row30498Pattern row30498Cuts (207851678114774, 208221114021707))) = box30498_11_start := by decide +kernel

def box30498_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_start.bind (run row30498Orientation.signs 3 0x5497a3979574))).map Grid.toRows)
def box30498_11_gram0_run0 : Option (Grid 12) := box30498_11_gram0_run0Rows.map Grid.ofRows
theorem box30498_11_gram0_run0_eq : (box30498_11_start.bind (run row30498Orientation.signs 3 0x5497a3979574)) = box30498_11_gram0_run0 := by decide +kernel

theorem box30498_11_gram0_run : box30498_11_start.bind (run row30498Orientation.signs 3 0x5497a3979574) = box30498_11_gram0_run0 :=
  box30498_11_gram0_run0_eq

def box30498_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram0_run0 0 0 2 10 (-115052523533645) false).map Grid.toRows)
def box30498_11_gram0_left : Option (Grid 12) := box30498_11_gram0_leftRows.map Grid.ofRows
theorem box30498_11_gram0_left_eq : splitChild? row30498Orientation.signs box30498_11_gram0_run0 0 0 2 10 (-115052523533645) false = box30498_11_gram0_left := by decide +kernel

def box30498_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram0_run0 0 0 2 10 (-115052523533645) true).map Grid.toRows)
def box30498_11_gram0_right : Option (Grid 12) := box30498_11_gram0_rightRows.map Grid.ofRows
theorem box30498_11_gram0_right_eq : splitChild? row30498Orientation.signs box30498_11_gram0_run0 0 0 2 10 (-115052523533645) true = box30498_11_gram0_right := by decide +kernel

def box30498_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_11_gram2_run0 : Option (Grid 12) := box30498_11_gram2_run0Rows.map Grid.ofRows
theorem box30498_11_gram2_run0_eq : (box30498_11_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_11_gram2_run0 := by decide +kernel

theorem box30498_11_gram2_run : box30498_11_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_11_gram2_run0 :=
  box30498_11_gram2_run0_eq

def box30498_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram2_run0 0 0 5 10 (98134611637602) false).map Grid.toRows)
def box30498_11_gram2_left : Option (Grid 12) := box30498_11_gram2_leftRows.map Grid.ofRows
theorem box30498_11_gram2_left_eq : splitChild? row30498Orientation.signs box30498_11_gram2_run0 0 0 5 10 (98134611637602) false = box30498_11_gram2_left := by decide +kernel

def box30498_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram2_run0 0 0 5 10 (98134611637602) true).map Grid.toRows)
def box30498_11_gram2_right : Option (Grid 12) := box30498_11_gram2_rightRows.map Grid.ofRows
theorem box30498_11_gram2_right_eq : splitChild? row30498Orientation.signs box30498_11_gram2_run0 0 0 5 10 (98134611637602) true = box30498_11_gram2_right := by decide +kernel

theorem box30498_11_gram3_run : box30498_11_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_11_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_11_gram2_left

def box30498_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram2_left 0 0 2 10 (-70274246969372) false).map Grid.toRows)
def box30498_11_gram3_left : Option (Grid 12) := box30498_11_gram3_leftRows.map Grid.ofRows
theorem box30498_11_gram3_left_eq : splitChild? row30498Orientation.signs box30498_11_gram2_left 0 0 2 10 (-70274246969372) false = box30498_11_gram3_left := by decide +kernel

def box30498_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram2_left 0 0 2 10 (-70274246969372) true).map Grid.toRows)
def box30498_11_gram3_right : Option (Grid 12) := box30498_11_gram3_rightRows.map Grid.ofRows
theorem box30498_11_gram3_right_eq : splitChild? row30498Orientation.signs box30498_11_gram2_left 0 0 2 10 (-70274246969372) true = box30498_11_gram3_right := by decide +kernel

def box30498_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_11_gram4_run0 : Option (Grid 12) := box30498_11_gram4_run0Rows.map Grid.ofRows
theorem box30498_11_gram4_run0_eq : (box30498_11_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_11_gram4_run0 := by decide +kernel

theorem box30498_11_gram4_run : box30498_11_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_11_gram4_run0 :=
  box30498_11_gram4_run0_eq

def box30498_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_run0 0 0 5 10 (61815291021350) false).map Grid.toRows)
def box30498_11_gram4_left : Option (Grid 12) := box30498_11_gram4_leftRows.map Grid.ofRows
theorem box30498_11_gram4_left_eq : splitChild? row30498Orientation.signs box30498_11_gram4_run0 0 0 5 10 (61815291021350) false = box30498_11_gram4_left := by decide +kernel

def box30498_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_run0 0 0 5 10 (61815291021350) true).map Grid.toRows)
def box30498_11_gram4_right : Option (Grid 12) := box30498_11_gram4_rightRows.map Grid.ofRows
theorem box30498_11_gram4_right_eq : splitChild? row30498Orientation.signs box30498_11_gram4_run0 0 0 5 10 (61815291021350) true = box30498_11_gram4_right := by decide +kernel

theorem box30498_11_gram28_run : box30498_11_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_11_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_11_gram4_right

def box30498_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_right 0 0 2 10 (-92663385251509) false).map Grid.toRows)
def box30498_11_gram28_left : Option (Grid 12) := box30498_11_gram28_leftRows.map Grid.ofRows
theorem box30498_11_gram28_left_eq : splitChild? row30498Orientation.signs box30498_11_gram4_right 0 0 2 10 (-92663385251509) false = box30498_11_gram28_left := by decide +kernel

def box30498_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_right 0 0 2 10 (-92663385251509) true).map Grid.toRows)
def box30498_11_gram28_right : Option (Grid 12) := box30498_11_gram28_rightRows.map Grid.ofRows
theorem box30498_11_gram28_right_eq : splitChild? row30498Orientation.signs box30498_11_gram4_right 0 0 2 10 (-92663385251509) true = box30498_11_gram28_right := by decide +kernel

def box30498_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram28_right.bind (run row30498Orientation.signs 3 0x70a676a2a072))).map Grid.toRows)
def box30498_11_gram42_run0 : Option (Grid 12) := box30498_11_gram42_run0Rows.map Grid.ofRows
theorem box30498_11_gram42_run0_eq : (box30498_11_gram28_right.bind (run row30498Orientation.signs 3 0x70a676a2a072)) = box30498_11_gram42_run0 := by decide +kernel

theorem box30498_11_gram42_run : box30498_11_gram28_right.bind (run row30498Orientation.signs 3 0x70a676a2a072) = box30498_11_gram42_run0 :=
  box30498_11_gram42_run0_eq

def box30498_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram42_run0 0 0 5 10 (79974951329476) false).map Grid.toRows)
def box30498_11_gram42_left : Option (Grid 12) := box30498_11_gram42_leftRows.map Grid.ofRows
theorem box30498_11_gram42_left_eq : splitChild? row30498Orientation.signs box30498_11_gram42_run0 0 0 5 10 (79974951329476) false = box30498_11_gram42_left := by decide +kernel

def box30498_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram42_run0 0 0 5 10 (79974951329476) true).map Grid.toRows)
def box30498_11_gram42_right : Option (Grid 12) := box30498_11_gram42_rightRows.map Grid.ofRows
theorem box30498_11_gram42_right_eq : splitChild? row30498Orientation.signs box30498_11_gram42_run0 0 0 5 10 (79974951329476) true = box30498_11_gram42_right := by decide +kernel

def box30498_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram42_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5))).map Grid.toRows)
def box30498_11_gram56_run0 : Option (Grid 12) := box30498_11_gram56_run0Rows.map Grid.ofRows
theorem box30498_11_gram56_run0_eq : (box30498_11_gram42_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5)) = box30498_11_gram56_run0 := by decide +kernel

theorem box30498_11_gram56_run : box30498_11_gram42_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5) = box30498_11_gram56_run0 :=
  box30498_11_gram56_run0_eq

def box30498_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram56_run0 0 0 2 10 (-81468816110441) false).map Grid.toRows)
def box30498_11_gram56_left : Option (Grid 12) := box30498_11_gram56_leftRows.map Grid.ofRows
theorem box30498_11_gram56_left_eq : splitChild? row30498Orientation.signs box30498_11_gram56_run0 0 0 2 10 (-81468816110441) false = box30498_11_gram56_left := by decide +kernel

def box30498_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram56_run0 0 0 2 10 (-81468816110441) true).map Grid.toRows)
def box30498_11_gram56_right : Option (Grid 12) := box30498_11_gram56_rightRows.map Grid.ofRows
theorem box30498_11_gram56_right_eq : splitChild? row30498Orientation.signs box30498_11_gram56_run0 0 0 2 10 (-81468816110441) true = box30498_11_gram56_right := by decide +kernel

def box30498_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram56_right.bind (run row30498Orientation.signs 6 0xa120215065a775a250a2a072))).map Grid.toRows)
def box30498_11_gram68_run0 : Option (Grid 12) := box30498_11_gram68_run0Rows.map Grid.ofRows
theorem box30498_11_gram68_run0_eq : (box30498_11_gram56_right.bind (run row30498Orientation.signs 6 0xa120215065a775a250a2a072)) = box30498_11_gram68_run0 := by decide +kernel

theorem box30498_11_gram68_run : box30498_11_gram56_right.bind (run row30498Orientation.signs 6 0xa120215065a775a250a2a072) = box30498_11_gram68_run0 :=
  box30498_11_gram68_run0_eq

def box30498_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram68_run0 0 0 5 10 (89054781483539) false).map Grid.toRows)
def box30498_11_gram68_left : Option (Grid 12) := box30498_11_gram68_leftRows.map Grid.ofRows
theorem box30498_11_gram68_left_eq : splitChild? row30498Orientation.signs box30498_11_gram68_run0 0 0 5 10 (89054781483539) false = box30498_11_gram68_left := by decide +kernel

def box30498_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram68_run0 0 0 5 10 (89054781483539) true).map Grid.toRows)
def box30498_11_gram68_right : Option (Grid 12) := box30498_11_gram68_rightRows.map Grid.ofRows
theorem box30498_11_gram68_right_eq : splitChild? row30498Orientation.signs box30498_11_gram68_run0 0 0 5 10 (89054781483539) true = box30498_11_gram68_right := by decide +kernel

def box30498_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
def box30498_11_gram86_run0 : Option (Grid 12) := box30498_11_gram86_run0Rows.map Grid.ofRows
theorem box30498_11_gram86_run0_eq : (box30498_11_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_11_gram86_run0 := by decide +kernel

theorem box30498_11_gram86_run : box30498_11_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_11_gram86_run0 :=
  box30498_11_gram86_run0_eq

def box30498_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram86_run0 0 0 2 10 (-70274246969372) false).map Grid.toRows)
def box30498_11_gram86_left : Option (Grid 12) := box30498_11_gram86_leftRows.map Grid.ofRows
theorem box30498_11_gram86_left_eq : splitChild? row30498Orientation.signs box30498_11_gram86_run0 0 0 2 10 (-70274246969372) false = box30498_11_gram86_left := by decide +kernel

def box30498_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram86_run0 0 0 2 10 (-70274246969372) true).map Grid.toRows)
def box30498_11_gram86_right : Option (Grid 12) := box30498_11_gram86_rightRows.map Grid.ofRows
theorem box30498_11_gram86_right_eq : splitChild? row30498Orientation.signs box30498_11_gram86_run0 0 0 2 10 (-70274246969372) true = box30498_11_gram86_right := by decide +kernel

def box30498_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram86_left.bind (run row30498Orientation.signs 2 0x703232a7))).map Grid.toRows)
def box30498_11_gram87_run0 : Option (Grid 12) := box30498_11_gram87_run0Rows.map Grid.ofRows
theorem box30498_11_gram87_run0_eq : (box30498_11_gram86_left.bind (run row30498Orientation.signs 2 0x703232a7)) = box30498_11_gram87_run0 := by decide +kernel

theorem box30498_11_gram87_run : box30498_11_gram86_left.bind (run row30498Orientation.signs 2 0x703232a7) = box30498_11_gram87_run0 :=
  box30498_11_gram87_run0_eq

def box30498_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram87_run0 0 0 5 10 (129761257222526) false).map Grid.toRows)
def box30498_11_gram87_left : Option (Grid 12) := box30498_11_gram87_leftRows.map Grid.ofRows
theorem box30498_11_gram87_left_eq : splitChild? row30498Orientation.signs box30498_11_gram87_run0 0 0 5 10 (129761257222526) false = box30498_11_gram87_left := by decide +kernel

def box30498_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram87_run0 0 0 5 10 (129761257222526) true).map Grid.toRows)
def box30498_11_gram87_right : Option (Grid 12) := box30498_11_gram87_rightRows.map Grid.ofRows
theorem box30498_11_gram87_right_eq : splitChild? row30498Orientation.signs box30498_11_gram87_run0 0 0 5 10 (129761257222526) true = box30498_11_gram87_right := by decide +kernel

def box30498_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram87_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
def box30498_11_gram88_run0 : Option (Grid 12) := box30498_11_gram88_run0Rows.map Grid.ofRows
theorem box30498_11_gram88_run0_eq : (box30498_11_gram87_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_11_gram88_run0 := by decide +kernel

theorem box30498_11_gram88_run : box30498_11_gram87_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_11_gram88_run0 :=
  box30498_11_gram88_run0_eq

def box30498_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram88_run0 0 0 2 10 (-92663385251509) false).map Grid.toRows)
def box30498_11_gram88_left : Option (Grid 12) := box30498_11_gram88_leftRows.map Grid.ofRows
theorem box30498_11_gram88_left_eq : splitChild? row30498Orientation.signs box30498_11_gram88_run0 0 0 2 10 (-92663385251509) false = box30498_11_gram88_left := by decide +kernel

def box30498_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram88_run0 0 0 2 10 (-92663385251509) true).map Grid.toRows)
def box30498_11_gram88_right : Option (Grid 12) := box30498_11_gram88_rightRows.map Grid.ofRows
theorem box30498_11_gram88_right_eq : splitChild? row30498Orientation.signs box30498_11_gram88_run0 0 0 2 10 (-92663385251509) true = box30498_11_gram88_right := by decide +kernel

def box30498_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram88_right.bind (run row30498Orientation.signs 2 0x76a2a072))).map Grid.toRows)
def box30498_11_gram90_run0 : Option (Grid 12) := box30498_11_gram90_run0Rows.map Grid.ofRows
theorem box30498_11_gram90_run0_eq : (box30498_11_gram88_right.bind (run row30498Orientation.signs 2 0x76a2a072)) = box30498_11_gram90_run0 := by decide +kernel

theorem box30498_11_gram90_run : box30498_11_gram88_right.bind (run row30498Orientation.signs 2 0x76a2a072) = box30498_11_gram90_run0 :=
  box30498_11_gram90_run0_eq

def box30498_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram90_run0 0 0 5 10 (113947934430064) false).map Grid.toRows)
def box30498_11_gram90_left : Option (Grid 12) := box30498_11_gram90_leftRows.map Grid.ofRows
theorem box30498_11_gram90_left_eq : splitChild? row30498Orientation.signs box30498_11_gram90_run0 0 0 5 10 (113947934430064) false = box30498_11_gram90_left := by decide +kernel

def box30498_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram90_run0 0 0 5 10 (113947934430064) true).map Grid.toRows)
def box30498_11_gram90_right : Option (Grid 12) := box30498_11_gram90_rightRows.map Grid.ofRows
theorem box30498_11_gram90_right_eq : splitChild? row30498Orientation.signs box30498_11_gram90_run0 0 0 5 10 (113947934430064) true = box30498_11_gram90_right := by decide +kernel

theorem box30498_11_gram91_run : box30498_11_gram90_left.bind (run row30498Orientation.signs 0 0x0) = box30498_11_gram90_left :=
  run_from_zero row30498Orientation.signs 0 box30498_11_gram90_left

def box30498_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram90_left 0 0 2 10 (-81468816110441) false).map Grid.toRows)
def box30498_11_gram91_left : Option (Grid 12) := box30498_11_gram91_leftRows.map Grid.ofRows
theorem box30498_11_gram91_left_eq : splitChild? row30498Orientation.signs box30498_11_gram90_left 0 0 2 10 (-81468816110441) false = box30498_11_gram91_left := by decide +kernel

def box30498_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram90_left 0 0 2 10 (-81468816110441) true).map Grid.toRows)
def box30498_11_gram91_right : Option (Grid 12) := box30498_11_gram91_rightRows.map Grid.ofRows
theorem box30498_11_gram91_right_eq : splitChild? row30498Orientation.signs box30498_11_gram90_left 0 0 2 10 (-81468816110441) true = box30498_11_gram91_right := by decide +kernel

def box30498_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram91_right.bind (run row30498Orientation.signs 2 0x876292a7))).map Grid.toRows)
def box30498_11_gram101_run0 : Option (Grid 12) := box30498_11_gram101_run0Rows.map Grid.ofRows
theorem box30498_11_gram101_run0_eq : (box30498_11_gram91_right.bind (run row30498Orientation.signs 2 0x876292a7)) = box30498_11_gram101_run0 := by decide +kernel

theorem box30498_11_gram101_run : box30498_11_gram91_right.bind (run row30498Orientation.signs 2 0x876292a7) = box30498_11_gram101_run0 :=
  box30498_11_gram101_run0_eq

def box30498_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram101_run0 0 0 5 10 (106041273033833) false).map Grid.toRows)
def box30498_11_gram101_left : Option (Grid 12) := box30498_11_gram101_leftRows.map Grid.ofRows
theorem box30498_11_gram101_left_eq : splitChild? row30498Orientation.signs box30498_11_gram101_run0 0 0 5 10 (106041273033833) false = box30498_11_gram101_left := by decide +kernel

def box30498_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram101_run0 0 0 5 10 (106041273033833) true).map Grid.toRows)
def box30498_11_gram101_right : Option (Grid 12) := box30498_11_gram101_rightRows.map Grid.ofRows
theorem box30498_11_gram101_right_eq : splitChild? row30498Orientation.signs box30498_11_gram101_run0 0 0 5 10 (106041273033833) true = box30498_11_gram101_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
