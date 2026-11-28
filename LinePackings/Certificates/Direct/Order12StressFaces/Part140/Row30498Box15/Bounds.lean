module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30498_15_start : Option (Grid 12) := box30498_15_startRows.map Grid.ofRows
theorem box30498_15_start_eq : (some (angleStart row30498Pattern row30498Cuts (209329421742506, 209698857649439))) = box30498_15_start := by decide +kernel

def box30498_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_start.bind (run row30498Orientation.signs 3 0x5497a2866082))).map Grid.toRows)
def box30498_15_gram0_run0 : Option (Grid 12) := box30498_15_gram0_run0Rows.map Grid.ofRows
theorem box30498_15_gram0_run0_eq : (box30498_15_start.bind (run row30498Orientation.signs 3 0x5497a2866082)) = box30498_15_gram0_run0 := by decide +kernel

theorem box30498_15_gram0_run : box30498_15_start.bind (run row30498Orientation.signs 3 0x5497a2866082) = box30498_15_gram0_run0 :=
  box30498_15_gram0_run0_eq

def box30498_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram0_run0 0 0 2 10 (-115344141586572) false).map Grid.toRows)
def box30498_15_gram0_left : Option (Grid 12) := box30498_15_gram0_leftRows.map Grid.ofRows
theorem box30498_15_gram0_left_eq : splitChild? row30498Orientation.signs box30498_15_gram0_run0 0 0 2 10 (-115344141586572) false = box30498_15_gram0_left := by decide +kernel

def box30498_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram0_run0 0 0 2 10 (-115344141586572) true).map Grid.toRows)
def box30498_15_gram0_right : Option (Grid 12) := box30498_15_gram0_rightRows.map Grid.ofRows
theorem box30498_15_gram0_right_eq : splitChild? row30498Orientation.signs box30498_15_gram0_run0 0 0 2 10 (-115344141586572) true = box30498_15_gram0_right := by decide +kernel

def box30498_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_15_gram2_run0 : Option (Grid 12) := box30498_15_gram2_run0Rows.map Grid.ofRows
theorem box30498_15_gram2_run0_eq : (box30498_15_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_15_gram2_run0 := by decide +kernel

theorem box30498_15_gram2_run : box30498_15_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_15_gram2_run0 :=
  box30498_15_gram2_run0_eq

def box30498_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram2_run0 0 0 5 10 (95803758826657) false).map Grid.toRows)
def box30498_15_gram2_left : Option (Grid 12) := box30498_15_gram2_leftRows.map Grid.ofRows
theorem box30498_15_gram2_left_eq : splitChild? row30498Orientation.signs box30498_15_gram2_run0 0 0 5 10 (95803758826657) false = box30498_15_gram2_left := by decide +kernel

def box30498_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram2_run0 0 0 5 10 (95803758826657) true).map Grid.toRows)
def box30498_15_gram2_right : Option (Grid 12) := box30498_15_gram2_rightRows.map Grid.ofRows
theorem box30498_15_gram2_right_eq : splitChild? row30498Orientation.signs box30498_15_gram2_run0 0 0 5 10 (95803758826657) true = box30498_15_gram2_right := by decide +kernel

theorem box30498_15_gram3_run : box30498_15_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram2_left

def box30498_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram2_left 0 0 2 10 (-72610256770087) false).map Grid.toRows)
def box30498_15_gram3_left : Option (Grid 12) := box30498_15_gram3_leftRows.map Grid.ofRows
theorem box30498_15_gram3_left_eq : splitChild? row30498Orientation.signs box30498_15_gram2_left 0 0 2 10 (-72610256770087) false = box30498_15_gram3_left := by decide +kernel

def box30498_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram2_left 0 0 2 10 (-72610256770087) true).map Grid.toRows)
def box30498_15_gram3_right : Option (Grid 12) := box30498_15_gram3_rightRows.map Grid.ofRows
theorem box30498_15_gram3_right_eq : splitChild? row30498Orientation.signs box30498_15_gram2_left 0 0 2 10 (-72610256770087) true = box30498_15_gram3_right := by decide +kernel

def box30498_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_15_gram4_run0 : Option (Grid 12) := box30498_15_gram4_run0Rows.map Grid.ofRows
theorem box30498_15_gram4_run0_eq : (box30498_15_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_15_gram4_run0 := by decide +kernel

theorem box30498_15_gram4_run : box30498_15_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_15_gram4_run0 :=
  box30498_15_gram4_run0_eq

def box30498_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_run0 0 0 5 10 (62840065390129) false).map Grid.toRows)
def box30498_15_gram4_left : Option (Grid 12) := box30498_15_gram4_leftRows.map Grid.ofRows
theorem box30498_15_gram4_left_eq : splitChild? row30498Orientation.signs box30498_15_gram4_run0 0 0 5 10 (62840065390129) false = box30498_15_gram4_left := by decide +kernel

def box30498_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_run0 0 0 5 10 (62840065390129) true).map Grid.toRows)
def box30498_15_gram4_right : Option (Grid 12) := box30498_15_gram4_rightRows.map Grid.ofRows
theorem box30498_15_gram4_right_eq : splitChild? row30498Orientation.signs box30498_15_gram4_run0 0 0 5 10 (62840065390129) true = box30498_15_gram4_right := by decide +kernel

theorem box30498_15_gram5_run : box30498_15_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram4_left

def box30498_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_left 0 0 2 10 (-93977199178330) false).map Grid.toRows)
def box30498_15_gram5_left : Option (Grid 12) := box30498_15_gram5_leftRows.map Grid.ofRows
theorem box30498_15_gram5_left_eq : splitChild? row30498Orientation.signs box30498_15_gram4_left 0 0 2 10 (-93977199178330) false = box30498_15_gram5_left := by decide +kernel

def box30498_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_left 0 0 2 10 (-93977199178330) true).map Grid.toRows)
def box30498_15_gram5_right : Option (Grid 12) := box30498_15_gram5_rightRows.map Grid.ofRows
theorem box30498_15_gram5_right_eq : splitChild? row30498Orientation.signs box30498_15_gram4_left 0 0 2 10 (-93977199178330) true = box30498_15_gram5_right := by decide +kernel

def box30498_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram5_right.bind (run row30498Orientation.signs 4 0x65a070a250a2a072))).map Grid.toRows)
def box30498_15_gram15_run0 : Option (Grid 12) := box30498_15_gram15_run0Rows.map Grid.ofRows
theorem box30498_15_gram15_run0_eq : (box30498_15_gram5_right.bind (run row30498Orientation.signs 4 0x65a070a250a2a072)) = box30498_15_gram15_run0 := by decide +kernel

theorem box30498_15_gram15_run : box30498_15_gram5_right.bind (run row30498Orientation.signs 4 0x65a070a250a2a072) = box30498_15_gram15_run0 :=
  box30498_15_gram15_run0_eq

def box30498_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram15_run0 0 0 5 10 (46358218671865) false).map Grid.toRows)
def box30498_15_gram15_left : Option (Grid 12) := box30498_15_gram15_leftRows.map Grid.ofRows
theorem box30498_15_gram15_left_eq : splitChild? row30498Orientation.signs box30498_15_gram15_run0 0 0 5 10 (46358218671865) false = box30498_15_gram15_left := by decide +kernel

def box30498_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram15_run0 0 0 5 10 (46358218671865) true).map Grid.toRows)
def box30498_15_gram15_right : Option (Grid 12) := box30498_15_gram15_rightRows.map Grid.ofRows
theorem box30498_15_gram15_right_eq : splitChild? row30498Orientation.signs box30498_15_gram15_run0 0 0 5 10 (46358218671865) true = box30498_15_gram15_right := by decide +kernel

def box30498_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram15_right.bind (run row30498Orientation.signs 2 0xb762b2a5))).map Grid.toRows)
def box30498_15_gram23_run0 : Option (Grid 12) := box30498_15_gram23_run0Rows.map Grid.ofRows
theorem box30498_15_gram23_run0_eq : (box30498_15_gram15_right.bind (run row30498Orientation.signs 2 0xb762b2a5)) = box30498_15_gram23_run0 := by decide +kernel

theorem box30498_15_gram23_run : box30498_15_gram15_right.bind (run row30498Orientation.signs 2 0xb762b2a5) = box30498_15_gram23_run0 :=
  box30498_15_gram23_run0_eq

def box30498_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram23_run0 0 0 2 10 (-83293727974209) false).map Grid.toRows)
def box30498_15_gram23_left : Option (Grid 12) := box30498_15_gram23_leftRows.map Grid.ofRows
theorem box30498_15_gram23_left_eq : splitChild? row30498Orientation.signs box30498_15_gram23_run0 0 0 2 10 (-83293727974209) false = box30498_15_gram23_left := by decide +kernel

def box30498_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram23_run0 0 0 2 10 (-83293727974209) true).map Grid.toRows)
def box30498_15_gram23_right : Option (Grid 12) := box30498_15_gram23_rightRows.map Grid.ofRows
theorem box30498_15_gram23_right_eq : splitChild? row30498Orientation.signs box30498_15_gram23_run0 0 0 2 10 (-83293727974209) true = box30498_15_gram23_right := by decide +kernel

theorem box30498_15_gram46_run : box30498_15_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram4_right

def box30498_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_right 0 0 2 10 (-93977199178330) false).map Grid.toRows)
def box30498_15_gram46_left : Option (Grid 12) := box30498_15_gram46_leftRows.map Grid.ofRows
theorem box30498_15_gram46_left_eq : splitChild? row30498Orientation.signs box30498_15_gram4_right 0 0 2 10 (-93977199178330) false = box30498_15_gram46_left := by decide +kernel

def box30498_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram4_right 0 0 2 10 (-93977199178330) true).map Grid.toRows)
def box30498_15_gram46_right : Option (Grid 12) := box30498_15_gram46_rightRows.map Grid.ofRows
theorem box30498_15_gram46_right_eq : splitChild? row30498Orientation.signs box30498_15_gram4_right 0 0 2 10 (-93977199178330) true = box30498_15_gram46_right := by decide +kernel

def box30498_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram46_left.bind (run row30498Orientation.signs 5 0xa38232a0a382a082a072))).map Grid.toRows)
def box30498_15_gram47_run0 : Option (Grid 12) := box30498_15_gram47_run0Rows.map Grid.ofRows
theorem box30498_15_gram47_run0_eq : (box30498_15_gram46_left.bind (run row30498Orientation.signs 5 0xa38232a0a382a082a072)) = box30498_15_gram47_run0 := by decide +kernel

theorem box30498_15_gram47_run : box30498_15_gram46_left.bind (run row30498Orientation.signs 5 0xa38232a0a382a082a072) = box30498_15_gram47_run0 :=
  box30498_15_gram47_run0_eq

def box30498_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram47_run0 0 0 5 10 (79321912108393) false).map Grid.toRows)
def box30498_15_gram47_left : Option (Grid 12) := box30498_15_gram47_leftRows.map Grid.ofRows
theorem box30498_15_gram47_left_eq : splitChild? row30498Orientation.signs box30498_15_gram47_run0 0 0 5 10 (79321912108393) false = box30498_15_gram47_left := by decide +kernel

def box30498_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram47_run0 0 0 5 10 (79321912108393) true).map Grid.toRows)
def box30498_15_gram47_right : Option (Grid 12) := box30498_15_gram47_rightRows.map Grid.ofRows
theorem box30498_15_gram47_right_eq : splitChild? row30498Orientation.signs box30498_15_gram47_run0 0 0 5 10 (79321912108393) true = box30498_15_gram47_right := by decide +kernel

def box30498_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram46_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
def box30498_15_gram68_run0 : Option (Grid 12) := box30498_15_gram68_run0Rows.map Grid.ofRows
theorem box30498_15_gram68_run0_eq : (box30498_15_gram46_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_15_gram68_run0 := by decide +kernel

theorem box30498_15_gram68_run : box30498_15_gram46_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_15_gram68_run0 :=
  box30498_15_gram68_run0_eq

def box30498_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram68_run0 0 0 5 10 (79321912108393) false).map Grid.toRows)
def box30498_15_gram68_left : Option (Grid 12) := box30498_15_gram68_leftRows.map Grid.ofRows
theorem box30498_15_gram68_left_eq : splitChild? row30498Orientation.signs box30498_15_gram68_run0 0 0 5 10 (79321912108393) false = box30498_15_gram68_left := by decide +kernel

def box30498_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram68_run0 0 0 5 10 (79321912108393) true).map Grid.toRows)
def box30498_15_gram68_right : Option (Grid 12) := box30498_15_gram68_rightRows.map Grid.ofRows
theorem box30498_15_gram68_right_eq : splitChild? row30498Orientation.signs box30498_15_gram68_run0 0 0 5 10 (79321912108393) true = box30498_15_gram68_right := by decide +kernel

def box30498_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram68_left.bind (run row30498Orientation.signs 3 0x876265a775a2))).map Grid.toRows)
def box30498_15_gram69_run0 : Option (Grid 12) := box30498_15_gram69_run0Rows.map Grid.ofRows
theorem box30498_15_gram69_run0_eq : (box30498_15_gram68_left.bind (run row30498Orientation.signs 3 0x876265a775a2)) = box30498_15_gram69_run0 := by decide +kernel

theorem box30498_15_gram69_run : box30498_15_gram68_left.bind (run row30498Orientation.signs 3 0x876265a775a2) = box30498_15_gram69_run0 :=
  box30498_15_gram69_run0_eq

def box30498_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram69_run0 0 0 2 10 (-83293727974209) false).map Grid.toRows)
def box30498_15_gram69_left : Option (Grid 12) := box30498_15_gram69_leftRows.map Grid.ofRows
theorem box30498_15_gram69_left_eq : splitChild? row30498Orientation.signs box30498_15_gram69_run0 0 0 2 10 (-83293727974209) false = box30498_15_gram69_left := by decide +kernel

def box30498_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram69_run0 0 0 2 10 (-83293727974209) true).map Grid.toRows)
def box30498_15_gram69_right : Option (Grid 12) := box30498_15_gram69_rightRows.map Grid.ofRows
theorem box30498_15_gram69_right_eq : splitChild? row30498Orientation.signs box30498_15_gram69_run0 0 0 2 10 (-83293727974209) true = box30498_15_gram69_right := by decide +kernel

def box30498_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram69_right.bind (run row30498Orientation.signs 2 0x42a7a072))).map Grid.toRows)
def box30498_15_gram87_run0 : Option (Grid 12) := box30498_15_gram87_run0Rows.map Grid.ofRows
theorem box30498_15_gram87_run0_eq : (box30498_15_gram69_right.bind (run row30498Orientation.signs 2 0x42a7a072)) = box30498_15_gram87_run0 := by decide +kernel

theorem box30498_15_gram87_run : box30498_15_gram69_right.bind (run row30498Orientation.signs 2 0x42a7a072) = box30498_15_gram87_run0 :=
  box30498_15_gram87_run0_eq

def box30498_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram87_run0 0 0 5 10 (71080988749261) false).map Grid.toRows)
def box30498_15_gram87_left : Option (Grid 12) := box30498_15_gram87_leftRows.map Grid.ofRows
theorem box30498_15_gram87_left_eq : splitChild? row30498Orientation.signs box30498_15_gram87_run0 0 0 5 10 (71080988749261) false = box30498_15_gram87_left := by decide +kernel

def box30498_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram87_run0 0 0 5 10 (71080988749261) true).map Grid.toRows)
def box30498_15_gram87_right : Option (Grid 12) := box30498_15_gram87_rightRows.map Grid.ofRows
theorem box30498_15_gram87_right_eq : splitChild? row30498Orientation.signs box30498_15_gram87_run0 0 0 5 10 (71080988749261) true = box30498_15_gram87_right := by decide +kernel

theorem box30498_15_gram103_run : box30498_15_gram87_right.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram87_right :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram87_right

def box30498_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram87_right 0 0 2 10 (-77951992372148) false).map Grid.toRows)
def box30498_15_gram103_left : Option (Grid 12) := box30498_15_gram103_leftRows.map Grid.ofRows
theorem box30498_15_gram103_left_eq : splitChild? row30498Orientation.signs box30498_15_gram87_right 0 0 2 10 (-77951992372148) false = box30498_15_gram103_left := by decide +kernel

def box30498_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram87_right 0 0 2 10 (-77951992372148) true).map Grid.toRows)
def box30498_15_gram103_right : Option (Grid 12) := box30498_15_gram103_rightRows.map Grid.ofRows
theorem box30498_15_gram103_right_eq : splitChild? row30498Orientation.signs box30498_15_gram87_right 0 0 2 10 (-77951992372148) true = box30498_15_gram103_right := by decide +kernel

def box30498_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram68_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5))).map Grid.toRows)
def box30498_15_gram118_run0 : Option (Grid 12) := box30498_15_gram118_run0Rows.map Grid.ofRows
theorem box30498_15_gram118_run0_eq : (box30498_15_gram68_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5)) = box30498_15_gram118_run0 := by decide +kernel

theorem box30498_15_gram118_run : box30498_15_gram68_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5) = box30498_15_gram118_run0 :=
  box30498_15_gram118_run0_eq

def box30498_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram118_run0 0 0 2 10 (-83293727974209) false).map Grid.toRows)
def box30498_15_gram118_left : Option (Grid 12) := box30498_15_gram118_leftRows.map Grid.ofRows
theorem box30498_15_gram118_left_eq : splitChild? row30498Orientation.signs box30498_15_gram118_run0 0 0 2 10 (-83293727974209) false = box30498_15_gram118_left := by decide +kernel

def box30498_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram118_run0 0 0 2 10 (-83293727974209) true).map Grid.toRows)
def box30498_15_gram118_right : Option (Grid 12) := box30498_15_gram118_rightRows.map Grid.ofRows
theorem box30498_15_gram118_right_eq : splitChild? row30498Orientation.signs box30498_15_gram118_run0 0 0 2 10 (-83293727974209) true = box30498_15_gram118_right := by decide +kernel

def box30498_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram118_left.bind (run row30498Orientation.signs 3 0x50a8a082a072))).map Grid.toRows)
def box30498_15_gram119_run0 : Option (Grid 12) := box30498_15_gram119_run0Rows.map Grid.ofRows
theorem box30498_15_gram119_run0_eq : (box30498_15_gram118_left.bind (run row30498Orientation.signs 3 0x50a8a082a072)) = box30498_15_gram119_run0 := by decide +kernel

theorem box30498_15_gram119_run : box30498_15_gram118_left.bind (run row30498Orientation.signs 3 0x50a8a082a072) = box30498_15_gram119_run0 :=
  box30498_15_gram119_run0_eq

def box30498_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram119_run0 0 0 5 10 (87562835467525) false).map Grid.toRows)
def box30498_15_gram119_left : Option (Grid 12) := box30498_15_gram119_leftRows.map Grid.ofRows
theorem box30498_15_gram119_left_eq : splitChild? row30498Orientation.signs box30498_15_gram119_run0 0 0 5 10 (87562835467525) false = box30498_15_gram119_left := by decide +kernel

def box30498_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram119_run0 0 0 5 10 (87562835467525) true).map Grid.toRows)
def box30498_15_gram119_right : Option (Grid 12) := box30498_15_gram119_rightRows.map Grid.ofRows
theorem box30498_15_gram119_right_eq : splitChild? row30498Orientation.signs box30498_15_gram119_run0 0 0 5 10 (87562835467525) true = box30498_15_gram119_right := by decide +kernel

def box30498_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram119_right.bind (run row30498Orientation.signs 7 0x5471712070a2215065a775a250a2))).map Grid.toRows)
def box30498_15_gram133_run0 : Option (Grid 12) := box30498_15_gram133_run0Rows.map Grid.ofRows
theorem box30498_15_gram133_run0_eq : (box30498_15_gram119_right.bind (run row30498Orientation.signs 7 0x5471712070a2215065a775a250a2)) = box30498_15_gram133_run0 := by decide +kernel

theorem box30498_15_gram133_run : box30498_15_gram119_right.bind (run row30498Orientation.signs 7 0x5471712070a2215065a775a250a2) = box30498_15_gram133_run0 :=
  box30498_15_gram133_run0_eq

def box30498_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram133_run0 0 0 2 10 (-88635463576270) false).map Grid.toRows)
def box30498_15_gram133_left : Option (Grid 12) := box30498_15_gram133_leftRows.map Grid.ofRows
theorem box30498_15_gram133_left_eq : splitChild? row30498Orientation.signs box30498_15_gram133_run0 0 0 2 10 (-88635463576270) false = box30498_15_gram133_left := by decide +kernel

def box30498_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram133_run0 0 0 2 10 (-88635463576270) true).map Grid.toRows)
def box30498_15_gram133_right : Option (Grid 12) := box30498_15_gram133_rightRows.map Grid.ofRows
theorem box30498_15_gram133_right_eq : splitChild? row30498Orientation.signs box30498_15_gram133_run0 0 0 2 10 (-88635463576270) true = box30498_15_gram133_right := by decide +kernel

def box30498_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram118_right.bind (run row30498Orientation.signs 3 0x65a742a775a2))).map Grid.toRows)
def box30498_15_gram150_run0 : Option (Grid 12) := box30498_15_gram150_run0Rows.map Grid.ofRows
theorem box30498_15_gram150_run0_eq : (box30498_15_gram118_right.bind (run row30498Orientation.signs 3 0x65a742a775a2)) = box30498_15_gram150_run0 := by decide +kernel

theorem box30498_15_gram150_run : box30498_15_gram118_right.bind (run row30498Orientation.signs 3 0x65a742a775a2) = box30498_15_gram150_run0 :=
  box30498_15_gram150_run0_eq

def box30498_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_run0 0 0 5 10 (87562835467525) false).map Grid.toRows)
def box30498_15_gram150_left : Option (Grid 12) := box30498_15_gram150_leftRows.map Grid.ofRows
theorem box30498_15_gram150_left_eq : splitChild? row30498Orientation.signs box30498_15_gram150_run0 0 0 5 10 (87562835467525) false = box30498_15_gram150_left := by decide +kernel

def box30498_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_run0 0 0 5 10 (87562835467525) true).map Grid.toRows)
def box30498_15_gram150_right : Option (Grid 12) := box30498_15_gram150_rightRows.map Grid.ofRows
theorem box30498_15_gram150_right_eq : splitChild? row30498Orientation.signs box30498_15_gram150_run0 0 0 5 10 (87562835467525) true = box30498_15_gram150_right := by decide +kernel

theorem box30498_15_gram151_run : box30498_15_gram150_left.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram150_left :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram150_left

def box30498_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_left 0 0 2 10 (-77951992372148) false).map Grid.toRows)
def box30498_15_gram151_left : Option (Grid 12) := box30498_15_gram151_leftRows.map Grid.ofRows
theorem box30498_15_gram151_left_eq : splitChild? row30498Orientation.signs box30498_15_gram150_left 0 0 2 10 (-77951992372148) false = box30498_15_gram151_left := by decide +kernel

def box30498_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_left 0 0 2 10 (-77951992372148) true).map Grid.toRows)
def box30498_15_gram151_right : Option (Grid 12) := box30498_15_gram151_rightRows.map Grid.ofRows
theorem box30498_15_gram151_right_eq : splitChild? row30498Orientation.signs box30498_15_gram150_left 0 0 2 10 (-77951992372148) true = box30498_15_gram151_right := by decide +kernel

theorem box30498_15_gram176_run : box30498_15_gram150_right.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram150_right :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram150_right

def box30498_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_right 0 0 2 10 (-77951992372148) false).map Grid.toRows)
def box30498_15_gram176_left : Option (Grid 12) := box30498_15_gram176_leftRows.map Grid.ofRows
theorem box30498_15_gram176_left_eq : splitChild? row30498Orientation.signs box30498_15_gram150_right 0 0 2 10 (-77951992372148) false = box30498_15_gram176_left := by decide +kernel

def box30498_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram150_right 0 0 2 10 (-77951992372148) true).map Grid.toRows)
def box30498_15_gram176_right : Option (Grid 12) := box30498_15_gram176_rightRows.map Grid.ofRows
theorem box30498_15_gram176_right_eq : splitChild? row30498Orientation.signs box30498_15_gram150_right 0 0 2 10 (-77951992372148) true = box30498_15_gram176_right := by decide +kernel

def box30498_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram176_left.bind (run row30498Orientation.signs 6 0x54717120215070a250a2a072))).map Grid.toRows)
def box30498_15_gram177_run0 : Option (Grid 12) := box30498_15_gram177_run0Rows.map Grid.ofRows
theorem box30498_15_gram177_run0_eq : (box30498_15_gram176_left.bind (run row30498Orientation.signs 6 0x54717120215070a250a2a072)) = box30498_15_gram177_run0 := by decide +kernel

theorem box30498_15_gram177_run : box30498_15_gram176_left.bind (run row30498Orientation.signs 6 0x54717120215070a250a2a072) = box30498_15_gram177_run0 :=
  box30498_15_gram177_run0_eq

def box30498_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram177_run0 0 0 5 10 (91683297147091) false).map Grid.toRows)
def box30498_15_gram177_left : Option (Grid 12) := box30498_15_gram177_leftRows.map Grid.ofRows
theorem box30498_15_gram177_left_eq : splitChild? row30498Orientation.signs box30498_15_gram177_run0 0 0 5 10 (91683297147091) false = box30498_15_gram177_left := by decide +kernel

def box30498_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram177_run0 0 0 5 10 (91683297147091) true).map Grid.toRows)
def box30498_15_gram177_right : Option (Grid 12) := box30498_15_gram177_rightRows.map Grid.ofRows
theorem box30498_15_gram177_right_eq : splitChild? row30498Orientation.signs box30498_15_gram177_run0 0 0 5 10 (91683297147091) true = box30498_15_gram177_right := by decide +kernel

def box30498_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
def box30498_15_gram204_run0 : Option (Grid 12) := box30498_15_gram204_run0Rows.map Grid.ofRows
theorem box30498_15_gram204_run0_eq : (box30498_15_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_15_gram204_run0 := by decide +kernel

theorem box30498_15_gram204_run : box30498_15_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_15_gram204_run0 :=
  box30498_15_gram204_run0_eq

def box30498_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram204_run0 0 0 2 10 (-72610256770087) false).map Grid.toRows)
def box30498_15_gram204_left : Option (Grid 12) := box30498_15_gram204_leftRows.map Grid.ofRows
theorem box30498_15_gram204_left_eq : splitChild? row30498Orientation.signs box30498_15_gram204_run0 0 0 2 10 (-72610256770087) false = box30498_15_gram204_left := by decide +kernel

def box30498_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram204_run0 0 0 2 10 (-72610256770087) true).map Grid.toRows)
def box30498_15_gram204_right : Option (Grid 12) := box30498_15_gram204_rightRows.map Grid.ofRows
theorem box30498_15_gram204_right_eq : splitChild? row30498Orientation.signs box30498_15_gram204_run0 0 0 2 10 (-72610256770087) true = box30498_15_gram204_right := by decide +kernel

def box30498_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram204_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_15_gram205_run0 : Option (Grid 12) := box30498_15_gram205_run0Rows.map Grid.ofRows
theorem box30498_15_gram205_run0_eq : (box30498_15_gram204_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_15_gram205_run0 := by decide +kernel

theorem box30498_15_gram205_run : box30498_15_gram204_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_15_gram205_run0 :=
  box30498_15_gram205_run0_eq

def box30498_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram205_run0 0 0 5 10 (124493684901745) false).map Grid.toRows)
def box30498_15_gram205_left : Option (Grid 12) := box30498_15_gram205_leftRows.map Grid.ofRows
theorem box30498_15_gram205_left_eq : splitChild? row30498Orientation.signs box30498_15_gram205_run0 0 0 5 10 (124493684901745) false = box30498_15_gram205_left := by decide +kernel

def box30498_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram205_run0 0 0 5 10 (124493684901745) true).map Grid.toRows)
def box30498_15_gram205_right : Option (Grid 12) := box30498_15_gram205_rightRows.map Grid.ofRows
theorem box30498_15_gram205_right_eq : splitChild? row30498Orientation.signs box30498_15_gram205_run0 0 0 5 10 (124493684901745) true = box30498_15_gram205_right := by decide +kernel

theorem box30498_15_gram206_run : box30498_15_gram205_left.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram205_left :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram205_left

def box30498_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram205_left 0 0 2 10 (-93977199178330) false).map Grid.toRows)
def box30498_15_gram206_left : Option (Grid 12) := box30498_15_gram206_leftRows.map Grid.ofRows
theorem box30498_15_gram206_left_eq : splitChild? row30498Orientation.signs box30498_15_gram205_left 0 0 2 10 (-93977199178330) false = box30498_15_gram206_left := by decide +kernel

def box30498_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram205_left 0 0 2 10 (-93977199178330) true).map Grid.toRows)
def box30498_15_gram206_right : Option (Grid 12) := box30498_15_gram206_rightRows.map Grid.ofRows
theorem box30498_15_gram206_right_eq : splitChild? row30498Orientation.signs box30498_15_gram205_left 0 0 2 10 (-93977199178330) true = box30498_15_gram206_right := by decide +kernel

theorem box30498_15_gram208_run : box30498_15_gram206_right.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram206_right :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram206_right

def box30498_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram206_right 0 0 5 10 (110148721864201) false).map Grid.toRows)
def box30498_15_gram208_left : Option (Grid 12) := box30498_15_gram208_leftRows.map Grid.ofRows
theorem box30498_15_gram208_left_eq : splitChild? row30498Orientation.signs box30498_15_gram206_right 0 0 5 10 (110148721864201) false = box30498_15_gram208_left := by decide +kernel

def box30498_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram206_right 0 0 5 10 (110148721864201) true).map Grid.toRows)
def box30498_15_gram208_right : Option (Grid 12) := box30498_15_gram208_rightRows.map Grid.ofRows
theorem box30498_15_gram208_right_eq : splitChild? row30498Orientation.signs box30498_15_gram206_right 0 0 5 10 (110148721864201) true = box30498_15_gram208_right := by decide +kernel

theorem box30498_15_gram209_run : box30498_15_gram208_left.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram208_left :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram208_left

def box30498_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram208_left 0 0 2 10 (-83293727974209) false).map Grid.toRows)
def box30498_15_gram209_left : Option (Grid 12) := box30498_15_gram209_leftRows.map Grid.ofRows
theorem box30498_15_gram209_left_eq : splitChild? row30498Orientation.signs box30498_15_gram208_left 0 0 2 10 (-83293727974209) false = box30498_15_gram209_left := by decide +kernel

def box30498_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram208_left 0 0 2 10 (-83293727974209) true).map Grid.toRows)
def box30498_15_gram209_right : Option (Grid 12) := box30498_15_gram209_rightRows.map Grid.ofRows
theorem box30498_15_gram209_right_eq : splitChild? row30498Orientation.signs box30498_15_gram208_left 0 0 2 10 (-83293727974209) true = box30498_15_gram209_right := by decide +kernel

def box30498_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram209_right.bind (run row30498Orientation.signs 2 0x876276a2))).map Grid.toRows)
def box30498_15_gram223_run0 : Option (Grid 12) := box30498_15_gram223_run0Rows.map Grid.ofRows
theorem box30498_15_gram223_run0_eq : (box30498_15_gram209_right.bind (run row30498Orientation.signs 2 0x876276a2)) = box30498_15_gram223_run0 := by decide +kernel

theorem box30498_15_gram223_run : box30498_15_gram209_right.bind (run row30498Orientation.signs 2 0x876276a2) = box30498_15_gram223_run0 :=
  box30498_15_gram223_run0_eq

def box30498_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram223_run0 0 0 5 10 (102976240345429) false).map Grid.toRows)
def box30498_15_gram223_left : Option (Grid 12) := box30498_15_gram223_leftRows.map Grid.ofRows
theorem box30498_15_gram223_left_eq : splitChild? row30498Orientation.signs box30498_15_gram223_run0 0 0 5 10 (102976240345429) false = box30498_15_gram223_left := by decide +kernel

def box30498_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram223_run0 0 0 5 10 (102976240345429) true).map Grid.toRows)
def box30498_15_gram223_right : Option (Grid 12) := box30498_15_gram223_rightRows.map Grid.ofRows
theorem box30498_15_gram223_right_eq : splitChild? row30498Orientation.signs box30498_15_gram223_run0 0 0 5 10 (102976240345429) true = box30498_15_gram223_right := by decide +kernel

def box30498_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram223_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2))).map Grid.toRows)
def box30498_15_gram224_run0 : Option (Grid 12) := box30498_15_gram224_run0Rows.map Grid.ofRows
theorem box30498_15_gram224_run0_eq : (box30498_15_gram223_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2)) = box30498_15_gram224_run0 := by decide +kernel

theorem box30498_15_gram224_run : box30498_15_gram223_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2) = box30498_15_gram224_run0 :=
  box30498_15_gram224_run0_eq

def box30498_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram224_run0 0 0 2 10 (-77951992372148) false).map Grid.toRows)
def box30498_15_gram224_left : Option (Grid 12) := box30498_15_gram224_leftRows.map Grid.ofRows
theorem box30498_15_gram224_left_eq : splitChild? row30498Orientation.signs box30498_15_gram224_run0 0 0 2 10 (-77951992372148) false = box30498_15_gram224_left := by decide +kernel

def box30498_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram224_run0 0 0 2 10 (-77951992372148) true).map Grid.toRows)
def box30498_15_gram224_right : Option (Grid 12) := box30498_15_gram224_rightRows.map Grid.ofRows
theorem box30498_15_gram224_right_eq : splitChild? row30498Orientation.signs box30498_15_gram224_run0 0 0 2 10 (-77951992372148) true = box30498_15_gram224_right := by decide +kernel

def box30498_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram223_right.bind (run row30498Orientation.signs 4 0xb862b762b2a582a5))).map Grid.toRows)
def box30498_15_gram239_run0 : Option (Grid 12) := box30498_15_gram239_run0Rows.map Grid.ofRows
theorem box30498_15_gram239_run0_eq : (box30498_15_gram223_right.bind (run row30498Orientation.signs 4 0xb862b762b2a582a5)) = box30498_15_gram239_run0 := by decide +kernel

theorem box30498_15_gram239_run : box30498_15_gram223_right.bind (run row30498Orientation.signs 4 0xb862b762b2a582a5) = box30498_15_gram239_run0 :=
  box30498_15_gram239_run0_eq

def box30498_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram239_run0 0 0 2 10 (-77951992372148) false).map Grid.toRows)
def box30498_15_gram239_left : Option (Grid 12) := box30498_15_gram239_leftRows.map Grid.ofRows
theorem box30498_15_gram239_left_eq : splitChild? row30498Orientation.signs box30498_15_gram239_run0 0 0 2 10 (-77951992372148) false = box30498_15_gram239_left := by decide +kernel

def box30498_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram239_run0 0 0 2 10 (-77951992372148) true).map Grid.toRows)
def box30498_15_gram239_right : Option (Grid 12) := box30498_15_gram239_rightRows.map Grid.ofRows
theorem box30498_15_gram239_right_eq : splitChild? row30498Orientation.signs box30498_15_gram239_run0 0 0 2 10 (-77951992372148) true = box30498_15_gram239_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
