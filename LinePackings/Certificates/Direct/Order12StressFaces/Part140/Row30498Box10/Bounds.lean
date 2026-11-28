module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30498_10_start : Option (Grid 12) := box30498_10_startRows.map Grid.ofRows
theorem box30498_10_start_eq : (some (angleStart row30498Pattern row30498Cuts (207482242207841, 207851678114774))) = box30498_10_start := by decide +kernel

def box30498_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_start.bind (run row30498Orientation.signs 4 0x5497a397a2869574))).map Grid.toRows)
def box30498_10_gram0_run0 : Option (Grid 12) := box30498_10_gram0_run0Rows.map Grid.ofRows
theorem box30498_10_gram0_run0_eq : (box30498_10_start.bind (run row30498Orientation.signs 4 0x5497a397a2869574)) = box30498_10_gram0_run0 := by decide +kernel

theorem box30498_10_gram0_run : box30498_10_start.bind (run row30498Orientation.signs 4 0x5497a397a2869574) = box30498_10_gram0_run0 :=
  box30498_10_gram0_run0_eq

def box30498_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram0_run0 0 0 2 10 (-114965182942013) false).map Grid.toRows)
def box30498_10_gram0_left : Option (Grid 12) := box30498_10_gram0_leftRows.map Grid.ofRows
theorem box30498_10_gram0_left_eq : splitChild? row30498Orientation.signs box30498_10_gram0_run0 0 0 2 10 (-114965182942013) false = box30498_10_gram0_left := by decide +kernel

def box30498_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram0_run0 0 0 2 10 (-114965182942013) true).map Grid.toRows)
def box30498_10_gram0_right : Option (Grid 12) := box30498_10_gram0_rightRows.map Grid.ofRows
theorem box30498_10_gram0_right_eq : splitChild? row30498Orientation.signs box30498_10_gram0_run0 0 0 2 10 (-114965182942013) true = box30498_10_gram0_right := by decide +kernel

def box30498_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_10_gram2_run0 : Option (Grid 12) := box30498_10_gram2_run0Rows.map Grid.ofRows
theorem box30498_10_gram2_run0_eq : (box30498_10_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_10_gram2_run0 := by decide +kernel

theorem box30498_10_gram2_run : box30498_10_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_10_gram2_run0 :=
  box30498_10_gram2_run0_eq

def box30498_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram2_run0 0 0 5 10 (98635533798481) false).map Grid.toRows)
def box30498_10_gram2_left : Option (Grid 12) := box30498_10_gram2_leftRows.map Grid.ofRows
theorem box30498_10_gram2_left_eq : splitChild? row30498Orientation.signs box30498_10_gram2_run0 0 0 5 10 (98635533798481) false = box30498_10_gram2_left := by decide +kernel

def box30498_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram2_run0 0 0 5 10 (98635533798481) true).map Grid.toRows)
def box30498_10_gram2_right : Option (Grid 12) := box30498_10_gram2_rightRows.map Grid.ofRows
theorem box30498_10_gram2_right_eq : splitChild? row30498Orientation.signs box30498_10_gram2_run0 0 0 5 10 (98635533798481) true = box30498_10_gram2_right := by decide +kernel

theorem box30498_10_gram3_run : box30498_10_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_10_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_10_gram2_left

def box30498_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram2_left 0 0 2 10 (-69685450903132) false).map Grid.toRows)
def box30498_10_gram3_left : Option (Grid 12) := box30498_10_gram3_leftRows.map Grid.ofRows
theorem box30498_10_gram3_left_eq : splitChild? row30498Orientation.signs box30498_10_gram2_left 0 0 2 10 (-69685450903132) false = box30498_10_gram3_left := by decide +kernel

def box30498_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram2_left 0 0 2 10 (-69685450903132) true).map Grid.toRows)
def box30498_10_gram3_right : Option (Grid 12) := box30498_10_gram3_rightRows.map Grid.ofRows
theorem box30498_10_gram3_right_eq : splitChild? row30498Orientation.signs box30498_10_gram2_left 0 0 2 10 (-69685450903132) true = box30498_10_gram3_right := by decide +kernel

def box30498_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_10_gram4_run0 : Option (Grid 12) := box30498_10_gram4_run0Rows.map Grid.ofRows
theorem box30498_10_gram4_run0_eq : (box30498_10_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_10_gram4_run0 := by decide +kernel

theorem box30498_10_gram4_run : box30498_10_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_10_gram4_run0 :=
  box30498_10_gram4_run0_eq

def box30498_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_run0 0 0 5 10 (61520626331365) false).map Grid.toRows)
def box30498_10_gram4_left : Option (Grid 12) := box30498_10_gram4_leftRows.map Grid.ofRows
theorem box30498_10_gram4_left_eq : splitChild? row30498Orientation.signs box30498_10_gram4_run0 0 0 5 10 (61520626331365) false = box30498_10_gram4_left := by decide +kernel

def box30498_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_run0 0 0 5 10 (61520626331365) true).map Grid.toRows)
def box30498_10_gram4_right : Option (Grid 12) := box30498_10_gram4_rightRows.map Grid.ofRows
theorem box30498_10_gram4_right_eq : splitChild? row30498Orientation.signs box30498_10_gram4_run0 0 0 5 10 (61520626331365) true = box30498_10_gram4_right := by decide +kernel

theorem box30498_10_gram24_run : box30498_10_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_10_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_10_gram4_right

def box30498_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_right 0 0 2 10 (-92325316922573) false).map Grid.toRows)
def box30498_10_gram24_left : Option (Grid 12) := box30498_10_gram24_leftRows.map Grid.ofRows
theorem box30498_10_gram24_left_eq : splitChild? row30498Orientation.signs box30498_10_gram4_right 0 0 2 10 (-92325316922573) false = box30498_10_gram24_left := by decide +kernel

def box30498_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_right 0 0 2 10 (-92325316922573) true).map Grid.toRows)
def box30498_10_gram24_right : Option (Grid 12) := box30498_10_gram24_rightRows.map Grid.ofRows
theorem box30498_10_gram24_right_eq : splitChild? row30498Orientation.signs box30498_10_gram4_right 0 0 2 10 (-92325316922573) true = box30498_10_gram24_right := by decide +kernel

def box30498_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram24_right.bind (run row30498Orientation.signs 2 0x70a676a2))).map Grid.toRows)
def box30498_10_gram38_run0 : Option (Grid 12) := box30498_10_gram38_run0Rows.map Grid.ofRows
theorem box30498_10_gram38_run0_eq : (box30498_10_gram24_right.bind (run row30498Orientation.signs 2 0x70a676a2)) = box30498_10_gram38_run0 := by decide +kernel

theorem box30498_10_gram38_run : box30498_10_gram24_right.bind (run row30498Orientation.signs 2 0x70a676a2) = box30498_10_gram38_run0 :=
  box30498_10_gram38_run0_eq

def box30498_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram38_run0 0 0 5 10 (80078080064923) false).map Grid.toRows)
def box30498_10_gram38_left : Option (Grid 12) := box30498_10_gram38_leftRows.map Grid.ofRows
theorem box30498_10_gram38_left_eq : splitChild? row30498Orientation.signs box30498_10_gram38_run0 0 0 5 10 (80078080064923) false = box30498_10_gram38_left := by decide +kernel

def box30498_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram38_run0 0 0 5 10 (80078080064923) true).map Grid.toRows)
def box30498_10_gram38_right : Option (Grid 12) := box30498_10_gram38_rightRows.map Grid.ofRows
theorem box30498_10_gram38_right_eq : splitChild? row30498Orientation.signs box30498_10_gram38_run0 0 0 5 10 (80078080064923) true = box30498_10_gram38_right := by decide +kernel

def box30498_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
def box30498_10_gram72_run0 : Option (Grid 12) := box30498_10_gram72_run0Rows.map Grid.ofRows
theorem box30498_10_gram72_run0_eq : (box30498_10_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_10_gram72_run0 := by decide +kernel

theorem box30498_10_gram72_run : box30498_10_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_10_gram72_run0 :=
  box30498_10_gram72_run0_eq

def box30498_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram72_run0 0 0 2 10 (-69685450903132) false).map Grid.toRows)
def box30498_10_gram72_left : Option (Grid 12) := box30498_10_gram72_leftRows.map Grid.ofRows
theorem box30498_10_gram72_left_eq : splitChild? row30498Orientation.signs box30498_10_gram72_run0 0 0 2 10 (-69685450903132) false = box30498_10_gram72_left := by decide +kernel

def box30498_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram72_run0 0 0 2 10 (-69685450903132) true).map Grid.toRows)
def box30498_10_gram72_right : Option (Grid 12) := box30498_10_gram72_rightRows.map Grid.ofRows
theorem box30498_10_gram72_right_eq : splitChild? row30498Orientation.signs box30498_10_gram72_run0 0 0 2 10 (-69685450903132) true = box30498_10_gram72_right := by decide +kernel

def box30498_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram72_left.bind (run row30498Orientation.signs 2 0x703232a7))).map Grid.toRows)
def box30498_10_gram73_run0 : Option (Grid 12) := box30498_10_gram73_run0Rows.map Grid.ofRows
theorem box30498_10_gram73_run0_eq : (box30498_10_gram72_left.bind (run row30498Orientation.signs 2 0x703232a7)) = box30498_10_gram73_run0 := by decide +kernel

theorem box30498_10_gram73_run : box30498_10_gram72_left.bind (run row30498Orientation.signs 2 0x703232a7) = box30498_10_gram73_run0 :=
  box30498_10_gram73_run0_eq

def box30498_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram73_run0 0 0 5 10 (131047039642224) false).map Grid.toRows)
def box30498_10_gram73_left : Option (Grid 12) := box30498_10_gram73_leftRows.map Grid.ofRows
theorem box30498_10_gram73_left_eq : splitChild? row30498Orientation.signs box30498_10_gram73_run0 0 0 5 10 (131047039642224) false = box30498_10_gram73_left := by decide +kernel

def box30498_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram73_run0 0 0 5 10 (131047039642224) true).map Grid.toRows)
def box30498_10_gram73_right : Option (Grid 12) := box30498_10_gram73_rightRows.map Grid.ofRows
theorem box30498_10_gram73_right_eq : splitChild? row30498Orientation.signs box30498_10_gram73_run0 0 0 5 10 (131047039642224) true = box30498_10_gram73_right := by decide +kernel

def box30498_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram73_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
def box30498_10_gram74_run0 : Option (Grid 12) := box30498_10_gram74_run0Rows.map Grid.ofRows
theorem box30498_10_gram74_run0_eq : (box30498_10_gram73_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_10_gram74_run0 := by decide +kernel

theorem box30498_10_gram74_run : box30498_10_gram73_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_10_gram74_run0 :=
  box30498_10_gram74_run0_eq

def box30498_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram74_run0 0 0 2 10 (-92325316922573) false).map Grid.toRows)
def box30498_10_gram74_left : Option (Grid 12) := box30498_10_gram74_leftRows.map Grid.ofRows
theorem box30498_10_gram74_left_eq : splitChild? row30498Orientation.signs box30498_10_gram74_run0 0 0 2 10 (-92325316922573) false = box30498_10_gram74_left := by decide +kernel

def box30498_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram74_run0 0 0 2 10 (-92325316922573) true).map Grid.toRows)
def box30498_10_gram74_right : Option (Grid 12) := box30498_10_gram74_rightRows.map Grid.ofRows
theorem box30498_10_gram74_right_eq : splitChild? row30498Orientation.signs box30498_10_gram74_run0 0 0 2 10 (-92325316922573) true = box30498_10_gram74_right := by decide +kernel

def box30498_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram74_right.bind (run row30498Orientation.signs 2 0x876276a2))).map Grid.toRows)
def box30498_10_gram76_run0 : Option (Grid 12) := box30498_10_gram76_run0Rows.map Grid.ofRows
theorem box30498_10_gram76_run0_eq : (box30498_10_gram74_right.bind (run row30498Orientation.signs 2 0x876276a2)) = box30498_10_gram76_run0 := by decide +kernel

theorem box30498_10_gram76_run : box30498_10_gram74_right.bind (run row30498Orientation.signs 2 0x876276a2) = box30498_10_gram76_run0 :=
  box30498_10_gram76_run0_eq

def box30498_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram76_run0 0 0 5 10 (114841286720352) false).map Grid.toRows)
def box30498_10_gram76_left : Option (Grid 12) := box30498_10_gram76_leftRows.map Grid.ofRows
theorem box30498_10_gram76_left_eq : splitChild? row30498Orientation.signs box30498_10_gram76_run0 0 0 5 10 (114841286720352) false = box30498_10_gram76_left := by decide +kernel

def box30498_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram76_run0 0 0 5 10 (114841286720352) true).map Grid.toRows)
def box30498_10_gram76_right : Option (Grid 12) := box30498_10_gram76_rightRows.map Grid.ofRows
theorem box30498_10_gram76_right_eq : splitChild? row30498Orientation.signs box30498_10_gram76_run0 0 0 5 10 (114841286720352) true = box30498_10_gram76_right := by decide +kernel

theorem box30498_10_gram77_run : box30498_10_gram76_left.bind (run row30498Orientation.signs 0 0x0) = box30498_10_gram76_left :=
  run_from_zero row30498Orientation.signs 0 box30498_10_gram76_left

def box30498_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram76_left 0 0 2 10 (-81005383912853) false).map Grid.toRows)
def box30498_10_gram77_left : Option (Grid 12) := box30498_10_gram77_leftRows.map Grid.ofRows
theorem box30498_10_gram77_left_eq : splitChild? row30498Orientation.signs box30498_10_gram76_left 0 0 2 10 (-81005383912853) false = box30498_10_gram77_left := by decide +kernel

def box30498_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram76_left 0 0 2 10 (-81005383912853) true).map Grid.toRows)
def box30498_10_gram77_right : Option (Grid 12) := box30498_10_gram77_rightRows.map Grid.ofRows
theorem box30498_10_gram77_right_eq : splitChild? row30498Orientation.signs box30498_10_gram76_left 0 0 2 10 (-81005383912853) true = box30498_10_gram77_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
