module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30498_14_start : Option (Grid 12) := box30498_14_startRows.map Grid.ofRows
theorem box30498_14_start_eq : (some (angleStart row30498Pattern row30498Cuts (208959985835573, 209329421742506))) = box30498_14_start := by decide +kernel

def box30498_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082))).map Grid.toRows)
def box30498_14_gram0_run0 : Option (Grid 12) := box30498_14_gram0_run0Rows.map Grid.ofRows
theorem box30498_14_gram0_run0_eq : (box30498_14_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082)) = box30498_14_gram0_run0 := by decide +kernel

theorem box30498_14_gram0_run : box30498_14_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082) = box30498_14_gram0_run0 :=
  box30498_14_gram0_run0_eq

def box30498_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram0_run0 0 0 2 10 (-115280204358798) false).map Grid.toRows)
def box30498_14_gram0_left : Option (Grid 12) := box30498_14_gram0_leftRows.map Grid.ofRows
theorem box30498_14_gram0_left_eq : splitChild? row30498Orientation.signs box30498_14_gram0_run0 0 0 2 10 (-115280204358798) false = box30498_14_gram0_left := by decide +kernel

def box30498_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram0_run0 0 0 2 10 (-115280204358798) true).map Grid.toRows)
def box30498_14_gram0_right : Option (Grid 12) := box30498_14_gram0_rightRows.map Grid.ofRows
theorem box30498_14_gram0_right_eq : splitChild? row30498Orientation.signs box30498_14_gram0_run0 0 0 2 10 (-115280204358798) true = box30498_14_gram0_right := by decide +kernel

def box30498_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_14_gram2_run0 : Option (Grid 12) := box30498_14_gram2_run0Rows.map Grid.ofRows
theorem box30498_14_gram2_run0_eq : (box30498_14_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_14_gram2_run0 := by decide +kernel

theorem box30498_14_gram2_run : box30498_14_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_14_gram2_run0 :=
  box30498_14_gram2_run0_eq

def box30498_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram2_run0 0 0 5 10 (96436964145976) false).map Grid.toRows)
def box30498_14_gram2_left : Option (Grid 12) := box30498_14_gram2_leftRows.map Grid.ofRows
theorem box30498_14_gram2_left_eq : splitChild? row30498Orientation.signs box30498_14_gram2_run0 0 0 5 10 (96436964145976) false = box30498_14_gram2_left := by decide +kernel

def box30498_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram2_run0 0 0 5 10 (96436964145976) true).map Grid.toRows)
def box30498_14_gram2_right : Option (Grid 12) := box30498_14_gram2_rightRows.map Grid.ofRows
theorem box30498_14_gram2_right_eq : splitChild? row30498Orientation.signs box30498_14_gram2_run0 0 0 5 10 (96436964145976) true = box30498_14_gram2_right := by decide +kernel

theorem box30498_14_gram3_run : box30498_14_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram2_left

def box30498_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram2_left 0 0 2 10 (-72029283308754) false).map Grid.toRows)
def box30498_14_gram3_left : Option (Grid 12) := box30498_14_gram3_leftRows.map Grid.ofRows
theorem box30498_14_gram3_left_eq : splitChild? row30498Orientation.signs box30498_14_gram2_left 0 0 2 10 (-72029283308754) false = box30498_14_gram3_left := by decide +kernel

def box30498_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram2_left 0 0 2 10 (-72029283308754) true).map Grid.toRows)
def box30498_14_gram3_right : Option (Grid 12) := box30498_14_gram3_rightRows.map Grid.ofRows
theorem box30498_14_gram3_right_eq : splitChild? row30498Orientation.signs box30498_14_gram2_left 0 0 2 10 (-72029283308754) true = box30498_14_gram3_right := by decide +kernel

def box30498_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_14_gram4_run0 : Option (Grid 12) := box30498_14_gram4_run0Rows.map Grid.ofRows
theorem box30498_14_gram4_run0_eq : (box30498_14_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_14_gram4_run0 := by decide +kernel

theorem box30498_14_gram4_run : box30498_14_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_14_gram4_run0 :=
  box30498_14_gram4_run0_eq

def box30498_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_run0 0 0 5 10 (62607663202343) false).map Grid.toRows)
def box30498_14_gram4_left : Option (Grid 12) := box30498_14_gram4_leftRows.map Grid.ofRows
theorem box30498_14_gram4_left_eq : splitChild? row30498Orientation.signs box30498_14_gram4_run0 0 0 5 10 (62607663202343) false = box30498_14_gram4_left := by decide +kernel

def box30498_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_run0 0 0 5 10 (62607663202343) true).map Grid.toRows)
def box30498_14_gram4_right : Option (Grid 12) := box30498_14_gram4_rightRows.map Grid.ofRows
theorem box30498_14_gram4_right_eq : splitChild? row30498Orientation.signs box30498_14_gram4_run0 0 0 5 10 (62607663202343) true = box30498_14_gram4_right := by decide +kernel

theorem box30498_14_gram5_run : box30498_14_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram4_left

def box30498_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_left 0 0 2 10 (-93654743833776) false).map Grid.toRows)
def box30498_14_gram5_left : Option (Grid 12) := box30498_14_gram5_leftRows.map Grid.ofRows
theorem box30498_14_gram5_left_eq : splitChild? row30498Orientation.signs box30498_14_gram4_left 0 0 2 10 (-93654743833776) false = box30498_14_gram5_left := by decide +kernel

def box30498_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_left 0 0 2 10 (-93654743833776) true).map Grid.toRows)
def box30498_14_gram5_right : Option (Grid 12) := box30498_14_gram5_rightRows.map Grid.ofRows
theorem box30498_14_gram5_right_eq : splitChild? row30498Orientation.signs box30498_14_gram4_left 0 0 2 10 (-93654743833776) true = box30498_14_gram5_right := by decide +kernel

def box30498_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2))).map Grid.toRows)
def box30498_14_gram15_run0 : Option (Grid 12) := box30498_14_gram15_run0Rows.map Grid.ofRows
theorem box30498_14_gram15_run0_eq : (box30498_14_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2)) = box30498_14_gram15_run0 := by decide +kernel

theorem box30498_14_gram15_run : box30498_14_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2) = box30498_14_gram15_run0 :=
  box30498_14_gram15_run0_eq

def box30498_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram15_run0 0 0 5 10 (45693012730526) false).map Grid.toRows)
def box30498_14_gram15_left : Option (Grid 12) := box30498_14_gram15_leftRows.map Grid.ofRows
theorem box30498_14_gram15_left_eq : splitChild? row30498Orientation.signs box30498_14_gram15_run0 0 0 5 10 (45693012730526) false = box30498_14_gram15_left := by decide +kernel

def box30498_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram15_run0 0 0 5 10 (45693012730526) true).map Grid.toRows)
def box30498_14_gram15_right : Option (Grid 12) := box30498_14_gram15_rightRows.map Grid.ofRows
theorem box30498_14_gram15_right_eq : splitChild? row30498Orientation.signs box30498_14_gram15_run0 0 0 5 10 (45693012730526) true = box30498_14_gram15_right := by decide +kernel

theorem box30498_14_gram40_run : box30498_14_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram4_right

def box30498_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_right 0 0 2 10 (-93654743833776) false).map Grid.toRows)
def box30498_14_gram40_left : Option (Grid 12) := box30498_14_gram40_leftRows.map Grid.ofRows
theorem box30498_14_gram40_left_eq : splitChild? row30498Orientation.signs box30498_14_gram4_right 0 0 2 10 (-93654743833776) false = box30498_14_gram40_left := by decide +kernel

def box30498_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram4_right 0 0 2 10 (-93654743833776) true).map Grid.toRows)
def box30498_14_gram40_right : Option (Grid 12) := box30498_14_gram40_rightRows.map Grid.ofRows
theorem box30498_14_gram40_right_eq : splitChild? row30498Orientation.signs box30498_14_gram4_right 0 0 2 10 (-93654743833776) true = box30498_14_gram40_right := by decide +kernel

def box30498_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram40_left.bind (run row30498Orientation.signs 4 0xa38232a0a382a072))).map Grid.toRows)
def box30498_14_gram41_run0 : Option (Grid 12) := box30498_14_gram41_run0Rows.map Grid.ofRows
theorem box30498_14_gram41_run0_eq : (box30498_14_gram40_left.bind (run row30498Orientation.signs 4 0xa38232a0a382a072)) = box30498_14_gram41_run0 := by decide +kernel

theorem box30498_14_gram41_run : box30498_14_gram40_left.bind (run row30498Orientation.signs 4 0xa38232a0a382a072) = box30498_14_gram41_run0 :=
  box30498_14_gram41_run0_eq

def box30498_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram41_run0 0 0 5 10 (79522313674159) false).map Grid.toRows)
def box30498_14_gram41_left : Option (Grid 12) := box30498_14_gram41_leftRows.map Grid.ofRows
theorem box30498_14_gram41_left_eq : splitChild? row30498Orientation.signs box30498_14_gram41_run0 0 0 5 10 (79522313674159) false = box30498_14_gram41_left := by decide +kernel

def box30498_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram41_run0 0 0 5 10 (79522313674159) true).map Grid.toRows)
def box30498_14_gram41_right : Option (Grid 12) := box30498_14_gram41_rightRows.map Grid.ofRows
theorem box30498_14_gram41_right_eq : splitChild? row30498Orientation.signs box30498_14_gram41_run0 0 0 5 10 (79522313674159) true = box30498_14_gram41_right := by decide +kernel

def box30498_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram40_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
def box30498_14_gram62_run0 : Option (Grid 12) := box30498_14_gram62_run0Rows.map Grid.ofRows
theorem box30498_14_gram62_run0_eq : (box30498_14_gram40_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_14_gram62_run0 := by decide +kernel

theorem box30498_14_gram62_run : box30498_14_gram40_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_14_gram62_run0 :=
  box30498_14_gram62_run0_eq

def box30498_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram62_run0 0 0 5 10 (79522313674159) false).map Grid.toRows)
def box30498_14_gram62_left : Option (Grid 12) := box30498_14_gram62_leftRows.map Grid.ofRows
theorem box30498_14_gram62_left_eq : splitChild? row30498Orientation.signs box30498_14_gram62_run0 0 0 5 10 (79522313674159) false = box30498_14_gram62_left := by decide +kernel

def box30498_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram62_run0 0 0 5 10 (79522313674159) true).map Grid.toRows)
def box30498_14_gram62_right : Option (Grid 12) := box30498_14_gram62_rightRows.map Grid.ofRows
theorem box30498_14_gram62_right_eq : splitChild? row30498Orientation.signs box30498_14_gram62_run0 0 0 5 10 (79522313674159) true = box30498_14_gram62_right := by decide +kernel

def box30498_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram62_left.bind (run row30498Orientation.signs 4 0x876265a782a575a2))).map Grid.toRows)
def box30498_14_gram63_run0 : Option (Grid 12) := box30498_14_gram63_run0Rows.map Grid.ofRows
theorem box30498_14_gram63_run0_eq : (box30498_14_gram62_left.bind (run row30498Orientation.signs 4 0x876265a782a575a2)) = box30498_14_gram63_run0 := by decide +kernel

theorem box30498_14_gram63_run : box30498_14_gram62_left.bind (run row30498Orientation.signs 4 0x876265a782a575a2) = box30498_14_gram63_run0 :=
  box30498_14_gram63_run0_eq

def box30498_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram63_run0 0 0 2 10 (-82842013571265) false).map Grid.toRows)
def box30498_14_gram63_left : Option (Grid 12) := box30498_14_gram63_leftRows.map Grid.ofRows
theorem box30498_14_gram63_left_eq : splitChild? row30498Orientation.signs box30498_14_gram63_run0 0 0 2 10 (-82842013571265) false = box30498_14_gram63_left := by decide +kernel

def box30498_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram63_run0 0 0 2 10 (-82842013571265) true).map Grid.toRows)
def box30498_14_gram63_right : Option (Grid 12) := box30498_14_gram63_rightRows.map Grid.ofRows
theorem box30498_14_gram63_right_eq : splitChild? row30498Orientation.signs box30498_14_gram63_run0 0 0 2 10 (-82842013571265) true = box30498_14_gram63_right := by decide +kernel

theorem box30498_14_gram75_run : box30498_14_gram63_right.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram63_right :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram63_right

def box30498_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram63_right 0 0 5 10 (71064988438251) false).map Grid.toRows)
def box30498_14_gram75_left : Option (Grid 12) := box30498_14_gram75_leftRows.map Grid.ofRows
theorem box30498_14_gram75_left_eq : splitChild? row30498Orientation.signs box30498_14_gram63_right 0 0 5 10 (71064988438251) false = box30498_14_gram75_left := by decide +kernel

def box30498_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram63_right 0 0 5 10 (71064988438251) true).map Grid.toRows)
def box30498_14_gram75_right : Option (Grid 12) := box30498_14_gram75_rightRows.map Grid.ofRows
theorem box30498_14_gram75_right_eq : splitChild? row30498Orientation.signs box30498_14_gram63_right 0 0 5 10 (71064988438251) true = box30498_14_gram75_right := by decide +kernel

def box30498_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram62_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5))).map Grid.toRows)
def box30498_14_gram98_run0 : Option (Grid 12) := box30498_14_gram98_run0Rows.map Grid.ofRows
theorem box30498_14_gram98_run0_eq : (box30498_14_gram62_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5)) = box30498_14_gram98_run0 := by decide +kernel

theorem box30498_14_gram98_run : box30498_14_gram62_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5) = box30498_14_gram98_run0 :=
  box30498_14_gram98_run0_eq

def box30498_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram98_run0 0 0 2 10 (-82842013571265) false).map Grid.toRows)
def box30498_14_gram98_left : Option (Grid 12) := box30498_14_gram98_leftRows.map Grid.ofRows
theorem box30498_14_gram98_left_eq : splitChild? row30498Orientation.signs box30498_14_gram98_run0 0 0 2 10 (-82842013571265) false = box30498_14_gram98_left := by decide +kernel

def box30498_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram98_run0 0 0 2 10 (-82842013571265) true).map Grid.toRows)
def box30498_14_gram98_right : Option (Grid 12) := box30498_14_gram98_rightRows.map Grid.ofRows
theorem box30498_14_gram98_right_eq : splitChild? row30498Orientation.signs box30498_14_gram98_run0 0 0 2 10 (-82842013571265) true = box30498_14_gram98_right := by decide +kernel

def box30498_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram98_left.bind (run row30498Orientation.signs 3 0x50a850a2a072))).map Grid.toRows)
def box30498_14_gram99_run0 : Option (Grid 12) := box30498_14_gram99_run0Rows.map Grid.ofRows
theorem box30498_14_gram99_run0_eq : (box30498_14_gram98_left.bind (run row30498Orientation.signs 3 0x50a850a2a072)) = box30498_14_gram99_run0 := by decide +kernel

theorem box30498_14_gram99_run : box30498_14_gram98_left.bind (run row30498Orientation.signs 3 0x50a850a2a072) = box30498_14_gram99_run0 :=
  box30498_14_gram99_run0_eq

def box30498_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram99_run0 0 0 5 10 (87979638910067) false).map Grid.toRows)
def box30498_14_gram99_left : Option (Grid 12) := box30498_14_gram99_leftRows.map Grid.ofRows
theorem box30498_14_gram99_left_eq : splitChild? row30498Orientation.signs box30498_14_gram99_run0 0 0 5 10 (87979638910067) false = box30498_14_gram99_left := by decide +kernel

def box30498_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram99_run0 0 0 5 10 (87979638910067) true).map Grid.toRows)
def box30498_14_gram99_right : Option (Grid 12) := box30498_14_gram99_rightRows.map Grid.ofRows
theorem box30498_14_gram99_right_eq : splitChild? row30498Orientation.signs box30498_14_gram99_run0 0 0 5 10 (87979638910067) true = box30498_14_gram99_right := by decide +kernel

def box30498_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram98_right.bind (run row30498Orientation.signs 3 0x65a742a775a2))).map Grid.toRows)
def box30498_14_gram126_run0 : Option (Grid 12) := box30498_14_gram126_run0Rows.map Grid.ofRows
theorem box30498_14_gram126_run0_eq : (box30498_14_gram98_right.bind (run row30498Orientation.signs 3 0x65a742a775a2)) = box30498_14_gram126_run0 := by decide +kernel

theorem box30498_14_gram126_run : box30498_14_gram98_right.bind (run row30498Orientation.signs 3 0x65a742a775a2) = box30498_14_gram126_run0 :=
  box30498_14_gram126_run0_eq

def box30498_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_run0 0 0 5 10 (87979638910067) false).map Grid.toRows)
def box30498_14_gram126_left : Option (Grid 12) := box30498_14_gram126_leftRows.map Grid.ofRows
theorem box30498_14_gram126_left_eq : splitChild? row30498Orientation.signs box30498_14_gram126_run0 0 0 5 10 (87979638910067) false = box30498_14_gram126_left := by decide +kernel

def box30498_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_run0 0 0 5 10 (87979638910067) true).map Grid.toRows)
def box30498_14_gram126_right : Option (Grid 12) := box30498_14_gram126_rightRows.map Grid.ofRows
theorem box30498_14_gram126_right_eq : splitChild? row30498Orientation.signs box30498_14_gram126_run0 0 0 5 10 (87979638910067) true = box30498_14_gram126_right := by decide +kernel

theorem box30498_14_gram142_run : box30498_14_gram126_right.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram126_right :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram126_right

def box30498_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_right 0 0 2 10 (-77435648440010) false).map Grid.toRows)
def box30498_14_gram142_left : Option (Grid 12) := box30498_14_gram142_leftRows.map Grid.ofRows
theorem box30498_14_gram142_left_eq : splitChild? row30498Orientation.signs box30498_14_gram126_right 0 0 2 10 (-77435648440010) false = box30498_14_gram142_left := by decide +kernel

def box30498_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_right 0 0 2 10 (-77435648440010) true).map Grid.toRows)
def box30498_14_gram142_right : Option (Grid 12) := box30498_14_gram142_rightRows.map Grid.ofRows
theorem box30498_14_gram142_right_eq : splitChild? row30498Orientation.signs box30498_14_gram126_right 0 0 2 10 (-77435648440010) true = box30498_14_gram142_right := by decide +kernel

def box30498_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
def box30498_14_gram158_run0 : Option (Grid 12) := box30498_14_gram158_run0Rows.map Grid.ofRows
theorem box30498_14_gram158_run0_eq : (box30498_14_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_14_gram158_run0 := by decide +kernel

theorem box30498_14_gram158_run : box30498_14_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_14_gram158_run0 :=
  box30498_14_gram158_run0_eq

def box30498_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram158_run0 0 0 2 10 (-72029283308754) false).map Grid.toRows)
def box30498_14_gram158_left : Option (Grid 12) := box30498_14_gram158_leftRows.map Grid.ofRows
theorem box30498_14_gram158_left_eq : splitChild? row30498Orientation.signs box30498_14_gram158_run0 0 0 2 10 (-72029283308754) false = box30498_14_gram158_left := by decide +kernel

def box30498_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram158_run0 0 0 2 10 (-72029283308754) true).map Grid.toRows)
def box30498_14_gram158_right : Option (Grid 12) := box30498_14_gram158_rightRows.map Grid.ofRows
theorem box30498_14_gram158_right_eq : splitChild? row30498Orientation.signs box30498_14_gram158_run0 0 0 2 10 (-72029283308754) true = box30498_14_gram158_right := by decide +kernel

def box30498_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram158_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_14_gram159_run0 : Option (Grid 12) := box30498_14_gram159_run0Rows.map Grid.ofRows
theorem box30498_14_gram159_run0_eq : (box30498_14_gram158_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_14_gram159_run0 := by decide +kernel

theorem box30498_14_gram159_run : box30498_14_gram158_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_14_gram159_run0 :=
  box30498_14_gram159_run0_eq

def box30498_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram159_run0 0 0 5 10 (125822904785007) false).map Grid.toRows)
def box30498_14_gram159_left : Option (Grid 12) := box30498_14_gram159_leftRows.map Grid.ofRows
theorem box30498_14_gram159_left_eq : splitChild? row30498Orientation.signs box30498_14_gram159_run0 0 0 5 10 (125822904785007) false = box30498_14_gram159_left := by decide +kernel

def box30498_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram159_run0 0 0 5 10 (125822904785007) true).map Grid.toRows)
def box30498_14_gram159_right : Option (Grid 12) := box30498_14_gram159_rightRows.map Grid.ofRows
theorem box30498_14_gram159_right_eq : splitChild? row30498Orientation.signs box30498_14_gram159_run0 0 0 5 10 (125822904785007) true = box30498_14_gram159_right := by decide +kernel

theorem box30498_14_gram160_run : box30498_14_gram159_left.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram159_left :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram159_left

def box30498_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram159_left 0 0 2 10 (-93654743833776) false).map Grid.toRows)
def box30498_14_gram160_left : Option (Grid 12) := box30498_14_gram160_leftRows.map Grid.ofRows
theorem box30498_14_gram160_left_eq : splitChild? row30498Orientation.signs box30498_14_gram159_left 0 0 2 10 (-93654743833776) false = box30498_14_gram160_left := by decide +kernel

def box30498_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram159_left 0 0 2 10 (-93654743833776) true).map Grid.toRows)
def box30498_14_gram160_right : Option (Grid 12) := box30498_14_gram160_rightRows.map Grid.ofRows
theorem box30498_14_gram160_right_eq : splitChild? row30498Orientation.signs box30498_14_gram159_left 0 0 2 10 (-93654743833776) true = box30498_14_gram160_right := by decide +kernel

def box30498_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram160_right.bind (run row30498Orientation.signs 1 0x92a7))).map Grid.toRows)
def box30498_14_gram162_run0 : Option (Grid 12) := box30498_14_gram162_run0Rows.map Grid.ofRows
theorem box30498_14_gram162_run0_eq : (box30498_14_gram160_right.bind (run row30498Orientation.signs 1 0x92a7)) = box30498_14_gram162_run0 := by decide +kernel

theorem box30498_14_gram162_run : box30498_14_gram160_right.bind (run row30498Orientation.signs 1 0x92a7) = box30498_14_gram162_run0 :=
  box30498_14_gram162_run0_eq

def box30498_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram162_run0 0 0 5 10 (111129934465491) false).map Grid.toRows)
def box30498_14_gram162_left : Option (Grid 12) := box30498_14_gram162_leftRows.map Grid.ofRows
theorem box30498_14_gram162_left_eq : splitChild? row30498Orientation.signs box30498_14_gram162_run0 0 0 5 10 (111129934465491) false = box30498_14_gram162_left := by decide +kernel

def box30498_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram162_run0 0 0 5 10 (111129934465491) true).map Grid.toRows)
def box30498_14_gram162_right : Option (Grid 12) := box30498_14_gram162_rightRows.map Grid.ofRows
theorem box30498_14_gram162_right_eq : splitChild? row30498Orientation.signs box30498_14_gram162_run0 0 0 5 10 (111129934465491) true = box30498_14_gram162_right := by decide +kernel

theorem box30498_14_gram163_run : box30498_14_gram162_left.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram162_left :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram162_left

def box30498_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram162_left 0 0 2 10 (-82842013571265) false).map Grid.toRows)
def box30498_14_gram163_left : Option (Grid 12) := box30498_14_gram163_leftRows.map Grid.ofRows
theorem box30498_14_gram163_left_eq : splitChild? row30498Orientation.signs box30498_14_gram162_left 0 0 2 10 (-82842013571265) false = box30498_14_gram163_left := by decide +kernel

def box30498_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram162_left 0 0 2 10 (-82842013571265) true).map Grid.toRows)
def box30498_14_gram163_right : Option (Grid 12) := box30498_14_gram163_rightRows.map Grid.ofRows
theorem box30498_14_gram163_right_eq : splitChild? row30498Orientation.signs box30498_14_gram162_left 0 0 2 10 (-82842013571265) true = box30498_14_gram163_right := by decide +kernel

def box30498_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram163_right.bind (run row30498Orientation.signs 2 0x876276a2))).map Grid.toRows)
def box30498_14_gram177_run0 : Option (Grid 12) := box30498_14_gram177_run0Rows.map Grid.ofRows
theorem box30498_14_gram177_run0_eq : (box30498_14_gram163_right.bind (run row30498Orientation.signs 2 0x876276a2)) = box30498_14_gram177_run0 := by decide +kernel

theorem box30498_14_gram177_run : box30498_14_gram163_right.bind (run row30498Orientation.signs 2 0x876276a2) = box30498_14_gram177_run0 :=
  box30498_14_gram177_run0_eq

def box30498_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram177_run0 0 0 5 10 (103783449305733) false).map Grid.toRows)
def box30498_14_gram177_left : Option (Grid 12) := box30498_14_gram177_leftRows.map Grid.ofRows
theorem box30498_14_gram177_left_eq : splitChild? row30498Orientation.signs box30498_14_gram177_run0 0 0 5 10 (103783449305733) false = box30498_14_gram177_left := by decide +kernel

def box30498_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram177_run0 0 0 5 10 (103783449305733) true).map Grid.toRows)
def box30498_14_gram177_right : Option (Grid 12) := box30498_14_gram177_rightRows.map Grid.ofRows
theorem box30498_14_gram177_right_eq : splitChild? row30498Orientation.signs box30498_14_gram177_run0 0 0 5 10 (103783449305733) true = box30498_14_gram177_right := by decide +kernel

def box30498_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram177_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2))).map Grid.toRows)
def box30498_14_gram178_run0 : Option (Grid 12) := box30498_14_gram178_run0Rows.map Grid.ofRows
theorem box30498_14_gram178_run0_eq : (box30498_14_gram177_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2)) = box30498_14_gram178_run0 := by decide +kernel

theorem box30498_14_gram178_run : box30498_14_gram177_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2) = box30498_14_gram178_run0 :=
  box30498_14_gram178_run0_eq

def box30498_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram178_run0 0 0 2 10 (-77435648440010) false).map Grid.toRows)
def box30498_14_gram178_left : Option (Grid 12) := box30498_14_gram178_leftRows.map Grid.ofRows
theorem box30498_14_gram178_left_eq : splitChild? row30498Orientation.signs box30498_14_gram178_run0 0 0 2 10 (-77435648440010) false = box30498_14_gram178_left := by decide +kernel

def box30498_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram178_run0 0 0 2 10 (-77435648440010) true).map Grid.toRows)
def box30498_14_gram178_right : Option (Grid 12) := box30498_14_gram178_rightRows.map Grid.ofRows
theorem box30498_14_gram178_right_eq : splitChild? row30498Orientation.signs box30498_14_gram178_run0 0 0 2 10 (-77435648440010) true = box30498_14_gram178_right := by decide +kernel

def box30498_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram177_right.bind (run row30498Orientation.signs 5 0xb862b762b7a5b2a582a5))).map Grid.toRows)
def box30498_14_gram193_run0 : Option (Grid 12) := box30498_14_gram193_run0Rows.map Grid.ofRows
theorem box30498_14_gram193_run0_eq : (box30498_14_gram177_right.bind (run row30498Orientation.signs 5 0xb862b762b7a5b2a582a5)) = box30498_14_gram193_run0 := by decide +kernel

theorem box30498_14_gram193_run : box30498_14_gram177_right.bind (run row30498Orientation.signs 5 0xb862b762b7a5b2a582a5) = box30498_14_gram193_run0 :=
  box30498_14_gram193_run0_eq

def box30498_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram193_run0 0 0 2 10 (-77435648440010) false).map Grid.toRows)
def box30498_14_gram193_left : Option (Grid 12) := box30498_14_gram193_leftRows.map Grid.ofRows
theorem box30498_14_gram193_left_eq : splitChild? row30498Orientation.signs box30498_14_gram193_run0 0 0 2 10 (-77435648440010) false = box30498_14_gram193_left := by decide +kernel

def box30498_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram193_run0 0 0 2 10 (-77435648440010) true).map Grid.toRows)
def box30498_14_gram193_right : Option (Grid 12) := box30498_14_gram193_rightRows.map Grid.ofRows
theorem box30498_14_gram193_right_eq : splitChild? row30498Orientation.signs box30498_14_gram193_run0 0 0 2 10 (-77435648440010) true = box30498_14_gram193_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
