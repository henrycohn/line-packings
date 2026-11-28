module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box23068_10_start : Option (Grid 12) := box23068_10_startRows.map Grid.ofRows
theorem box23068_10_start_eq : (some (angleStart row23068Pattern row23068Cuts (207482242207841, 207851678114774))) = box23068_10_start := by decide +kernel

def box23068_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_start.bind (run row23068Orientation.signs 4 0x8273a581b4814390))).map Grid.toRows)
def box23068_10_gram0_run0 : Option (Grid 12) := box23068_10_gram0_run0Rows.map Grid.ofRows
theorem box23068_10_gram0_run0_eq : (box23068_10_start.bind (run row23068Orientation.signs 4 0x8273a581b4814390)) = box23068_10_gram0_run0 := by decide +kernel

theorem box23068_10_gram0_run : box23068_10_start.bind (run row23068Orientation.signs 4 0x8273a581b4814390) = box23068_10_gram0_run0 :=
  box23068_10_gram0_run0_eq

def box23068_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram0_run0 0 0 1 11 (82887904143793) false).map Grid.toRows)
def box23068_10_gram0_left : Option (Grid 12) := box23068_10_gram0_leftRows.map Grid.ofRows
theorem box23068_10_gram0_left_eq : splitChild? row23068Orientation.signs box23068_10_gram0_run0 0 0 1 11 (82887904143793) false = box23068_10_gram0_left := by decide +kernel

def box23068_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram0_run0 0 0 1 11 (82887904143793) true).map Grid.toRows)
def box23068_10_gram0_right : Option (Grid 12) := box23068_10_gram0_rightRows.map Grid.ofRows
theorem box23068_10_gram0_right_eq : splitChild? row23068Orientation.signs box23068_10_gram0_run0 0 0 1 11 (82887904143793) true = box23068_10_gram0_right := by decide +kernel

def box23068_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram0_left.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box23068_10_gram1_run0 : Option (Grid 12) := box23068_10_gram1_run0Rows.map Grid.ofRows
theorem box23068_10_gram1_run0_eq : (box23068_10_gram0_left.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210)) = box23068_10_gram1_run0 := by decide +kernel

theorem box23068_10_gram1_run : box23068_10_gram0_left.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210) = box23068_10_gram1_run0 :=
  box23068_10_gram1_run0_eq

def box23068_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram1_run0 0 0 0 5 (164877039309284) false).map Grid.toRows)
def box23068_10_gram1_left : Option (Grid 12) := box23068_10_gram1_leftRows.map Grid.ofRows
theorem box23068_10_gram1_left_eq : splitChild? row23068Orientation.signs box23068_10_gram1_run0 0 0 0 5 (164877039309284) false = box23068_10_gram1_left := by decide +kernel

def box23068_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram1_run0 0 0 0 5 (164877039309284) true).map Grid.toRows)
def box23068_10_gram1_right : Option (Grid 12) := box23068_10_gram1_rightRows.map Grid.ofRows
theorem box23068_10_gram1_right_eq : splitChild? row23068Orientation.signs box23068_10_gram1_run0 0 0 0 5 (164877039309284) true = box23068_10_gram1_right := by decide +kernel

def box23068_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram1_right.bind (run row23068Orientation.signs 1 0x7032))).map Grid.toRows)
def box23068_10_gram3_run0 : Option (Grid 12) := box23068_10_gram3_run0Rows.map Grid.ofRows
theorem box23068_10_gram3_run0_eq : (box23068_10_gram1_right.bind (run row23068Orientation.signs 1 0x7032)) = box23068_10_gram3_run0 := by decide +kernel

theorem box23068_10_gram3_run : box23068_10_gram1_right.bind (run row23068Orientation.signs 1 0x7032) = box23068_10_gram3_run0 :=
  box23068_10_gram3_run0_eq

def box23068_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram3_run0 0 0 1 11 (53646811504021) false).map Grid.toRows)
def box23068_10_gram3_left : Option (Grid 12) := box23068_10_gram3_leftRows.map Grid.ofRows
theorem box23068_10_gram3_left_eq : splitChild? row23068Orientation.signs box23068_10_gram3_run0 0 0 1 11 (53646811504021) false = box23068_10_gram3_left := by decide +kernel

def box23068_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram3_run0 0 0 1 11 (53646811504021) true).map Grid.toRows)
def box23068_10_gram3_right : Option (Grid 12) := box23068_10_gram3_rightRows.map Grid.ofRows
theorem box23068_10_gram3_right_eq : splitChild? row23068Orientation.signs box23068_10_gram3_run0 0 0 1 11 (53646811504021) true = box23068_10_gram3_right := by decide +kernel

def box23068_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b46071204210b051))).map Grid.toRows)
def box23068_10_gram4_run0 : Option (Grid 12) := box23068_10_gram4_run0Rows.map Grid.ofRows
theorem box23068_10_gram4_run0_eq : (box23068_10_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b46071204210b051)) = box23068_10_gram4_run0 := by decide +kernel

theorem box23068_10_gram4_run : box23068_10_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b46071204210b051) = box23068_10_gram4_run0 :=
  box23068_10_gram4_run0_eq

def box23068_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram4_run0 0 0 0 5 (186364358712029) false).map Grid.toRows)
def box23068_10_gram4_left : Option (Grid 12) := box23068_10_gram4_leftRows.map Grid.ofRows
theorem box23068_10_gram4_left_eq : splitChild? row23068Orientation.signs box23068_10_gram4_run0 0 0 0 5 (186364358712029) false = box23068_10_gram4_left := by decide +kernel

def box23068_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram4_run0 0 0 0 5 (186364358712029) true).map Grid.toRows)
def box23068_10_gram4_right : Option (Grid 12) := box23068_10_gram4_rightRows.map Grid.ofRows
theorem box23068_10_gram4_right_eq : splitChild? row23068Orientation.signs box23068_10_gram4_run0 0 0 0 5 (186364358712029) true = box23068_10_gram4_right := by decide +kernel

def box23068_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram3_right.bind (run row23068Orientation.signs 4 0x8051712061b585b1))).map Grid.toRows)
def box23068_10_gram21_run0 : Option (Grid 12) := box23068_10_gram21_run0Rows.map Grid.ofRows
theorem box23068_10_gram21_run0_eq : (box23068_10_gram3_right.bind (run row23068Orientation.signs 4 0x8051712061b585b1)) = box23068_10_gram21_run0 := by decide +kernel

theorem box23068_10_gram21_run : box23068_10_gram3_right.bind (run row23068Orientation.signs 4 0x8051712061b585b1) = box23068_10_gram21_run0 :=
  box23068_10_gram21_run0_eq

def box23068_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram21_run0 0 0 0 5 (186364358712029) false).map Grid.toRows)
def box23068_10_gram21_left : Option (Grid 12) := box23068_10_gram21_leftRows.map Grid.ofRows
theorem box23068_10_gram21_left_eq : splitChild? row23068Orientation.signs box23068_10_gram21_run0 0 0 0 5 (186364358712029) false = box23068_10_gram21_left := by decide +kernel

def box23068_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram21_run0 0 0 0 5 (186364358712029) true).map Grid.toRows)
def box23068_10_gram21_right : Option (Grid 12) := box23068_10_gram21_rightRows.map Grid.ofRows
theorem box23068_10_gram21_right_eq : splitChild? row23068Orientation.signs box23068_10_gram21_run0 0 0 0 5 (186364358712029) true = box23068_10_gram21_right := by decide +kernel

def box23068_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram21_left.bind (run row23068Orientation.signs 1 0x8051))).map Grid.toRows)
def box23068_10_gram22_run0 : Option (Grid 12) := box23068_10_gram22_run0Rows.map Grid.ofRows
theorem box23068_10_gram22_run0_eq : (box23068_10_gram21_left.bind (run row23068Orientation.signs 1 0x8051)) = box23068_10_gram22_run0 := by decide +kernel

theorem box23068_10_gram22_run : box23068_10_gram21_left.bind (run row23068Orientation.signs 1 0x8051) = box23068_10_gram22_run0 :=
  box23068_10_gram22_run0_eq

def box23068_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram22_run0 0 0 1 11 (68267357823907) false).map Grid.toRows)
def box23068_10_gram22_left : Option (Grid 12) := box23068_10_gram22_leftRows.map Grid.ofRows
theorem box23068_10_gram22_left_eq : splitChild? row23068Orientation.signs box23068_10_gram22_run0 0 0 1 11 (68267357823907) false = box23068_10_gram22_left := by decide +kernel

def box23068_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram22_run0 0 0 1 11 (68267357823907) true).map Grid.toRows)
def box23068_10_gram22_right : Option (Grid 12) := box23068_10_gram22_rightRows.map Grid.ofRows
theorem box23068_10_gram22_right_eq : splitChild? row23068Orientation.signs box23068_10_gram22_run0 0 0 1 11 (68267357823907) true = box23068_10_gram22_right := by decide +kernel

theorem box23068_10_gram41_run : box23068_10_gram21_right.bind (run row23068Orientation.signs 0 0x0) = box23068_10_gram21_right :=
  run_from_zero row23068Orientation.signs 0 box23068_10_gram21_right

def box23068_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram21_right 0 0 1 11 (68267357823907) false).map Grid.toRows)
def box23068_10_gram41_left : Option (Grid 12) := box23068_10_gram41_leftRows.map Grid.ofRows
theorem box23068_10_gram41_left_eq : splitChild? row23068Orientation.signs box23068_10_gram21_right 0 0 1 11 (68267357823907) false = box23068_10_gram41_left := by decide +kernel

def box23068_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram21_right 0 0 1 11 (68267357823907) true).map Grid.toRows)
def box23068_10_gram41_right : Option (Grid 12) := box23068_10_gram41_rightRows.map Grid.ofRows
theorem box23068_10_gram41_right_eq : splitChild? row23068Orientation.signs box23068_10_gram21_right 0 0 1 11 (68267357823907) true = box23068_10_gram41_right := by decide +kernel

def box23068_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram0_right.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box23068_10_gram58_run0 : Option (Grid 12) := box23068_10_gram58_run0Rows.map Grid.ofRows
theorem box23068_10_gram58_run0_eq : (box23068_10_gram0_right.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210)) = box23068_10_gram58_run0 := by decide +kernel

theorem box23068_10_gram58_run : box23068_10_gram0_right.bind (run row23068Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210) = box23068_10_gram58_run0 :=
  box23068_10_gram58_run0_eq

def box23068_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram58_run0 0 0 0 5 (164877039309284) false).map Grid.toRows)
def box23068_10_gram58_left : Option (Grid 12) := box23068_10_gram58_leftRows.map Grid.ofRows
theorem box23068_10_gram58_left_eq : splitChild? row23068Orientation.signs box23068_10_gram58_run0 0 0 0 5 (164877039309284) false = box23068_10_gram58_left := by decide +kernel

def box23068_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram58_run0 0 0 0 5 (164877039309284) true).map Grid.toRows)
def box23068_10_gram58_right : Option (Grid 12) := box23068_10_gram58_rightRows.map Grid.ofRows
theorem box23068_10_gram58_right_eq : splitChild? row23068Orientation.signs box23068_10_gram58_run0 0 0 0 5 (164877039309284) true = box23068_10_gram58_right := by decide +kernel

def box23068_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram58_right.bind (run row23068Orientation.signs 1 0x7032))).map Grid.toRows)
def box23068_10_gram60_run0 : Option (Grid 12) := box23068_10_gram60_run0Rows.map Grid.ofRows
theorem box23068_10_gram60_run0_eq : (box23068_10_gram58_right.bind (run row23068Orientation.signs 1 0x7032)) = box23068_10_gram60_run0 := by decide +kernel

theorem box23068_10_gram60_run : box23068_10_gram58_right.bind (run row23068Orientation.signs 1 0x7032) = box23068_10_gram60_run0 :=
  box23068_10_gram60_run0_eq

def box23068_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram60_run0 0 0 1 11 (110819753928896) false).map Grid.toRows)
def box23068_10_gram60_left : Option (Grid 12) := box23068_10_gram60_leftRows.map Grid.ofRows
theorem box23068_10_gram60_left_eq : splitChild? row23068Orientation.signs box23068_10_gram60_run0 0 0 1 11 (110819753928896) false = box23068_10_gram60_left := by decide +kernel

def box23068_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram60_run0 0 0 1 11 (110819753928896) true).map Grid.toRows)
def box23068_10_gram60_right : Option (Grid 12) := box23068_10_gram60_rightRows.map Grid.ofRows
theorem box23068_10_gram60_right_eq : splitChild? row23068Orientation.signs box23068_10_gram60_run0 0 0 1 11 (110819753928896) true = box23068_10_gram60_right := by decide +kernel

def box23068_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram60_left.bind (run row23068Orientation.signs 1 0x7120))).map Grid.toRows)
def box23068_10_gram61_run0 : Option (Grid 12) := box23068_10_gram61_run0Rows.map Grid.ofRows
theorem box23068_10_gram61_run0_eq : (box23068_10_gram60_left.bind (run row23068Orientation.signs 1 0x7120)) = box23068_10_gram61_run0 := by decide +kernel

theorem box23068_10_gram61_run : box23068_10_gram60_left.bind (run row23068Orientation.signs 1 0x7120) = box23068_10_gram61_run0 :=
  box23068_10_gram61_run0_eq

def box23068_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram61_run0 0 0 0 5 (186364358712029) false).map Grid.toRows)
def box23068_10_gram61_left : Option (Grid 12) := box23068_10_gram61_leftRows.map Grid.ofRows
theorem box23068_10_gram61_left_eq : splitChild? row23068Orientation.signs box23068_10_gram61_run0 0 0 0 5 (186364358712029) false = box23068_10_gram61_left := by decide +kernel

def box23068_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram61_run0 0 0 0 5 (186364358712029) true).map Grid.toRows)
def box23068_10_gram61_right : Option (Grid 12) := box23068_10_gram61_rightRows.map Grid.ofRows
theorem box23068_10_gram61_right_eq : splitChild? row23068Orientation.signs box23068_10_gram61_run0 0 0 0 5 (186364358712029) true = box23068_10_gram61_right := by decide +kernel

def box23068_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram61_right.bind (run row23068Orientation.signs 3 0x715371505310))).map Grid.toRows)
def box23068_10_gram73_run0 : Option (Grid 12) := box23068_10_gram73_run0Rows.map Grid.ofRows
theorem box23068_10_gram73_run0_eq : (box23068_10_gram61_right.bind (run row23068Orientation.signs 3 0x715371505310)) = box23068_10_gram73_run0 := by decide +kernel

theorem box23068_10_gram73_run : box23068_10_gram61_right.bind (run row23068Orientation.signs 3 0x715371505310) = box23068_10_gram73_run0 :=
  box23068_10_gram73_run0_eq

def box23068_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram73_run0 0 0 1 11 (96853829036344) false).map Grid.toRows)
def box23068_10_gram73_left : Option (Grid 12) := box23068_10_gram73_leftRows.map Grid.ofRows
theorem box23068_10_gram73_left_eq : splitChild? row23068Orientation.signs box23068_10_gram73_run0 0 0 1 11 (96853829036344) false = box23068_10_gram73_left := by decide +kernel

def box23068_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram73_run0 0 0 1 11 (96853829036344) true).map Grid.toRows)
def box23068_10_gram73_right : Option (Grid 12) := box23068_10_gram73_rightRows.map Grid.ofRows
theorem box23068_10_gram73_right_eq : splitChild? row23068Orientation.signs box23068_10_gram73_run0 0 0 1 11 (96853829036344) true = box23068_10_gram73_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
