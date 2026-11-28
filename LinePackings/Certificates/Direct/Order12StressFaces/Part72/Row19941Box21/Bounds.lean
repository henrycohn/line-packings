module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_21_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (207666960161307, 207851678114774)))).map Grid.toRows)
def box19941_21_start : Option (Grid 12) := box19941_21_startRows.map Grid.ofRows
theorem box19941_21_start_eq : (some (angleStart row19941Pattern row19941Cuts (207666960161307, 207851678114774))) = box19941_21_start := by decide +kernel

def box19941_21_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_start.bind (run row19941Orientation.signs 20 0x21302153321021532130321021532130321021532130321021533210215343713251753121303210))).map Grid.toRows)
def box19941_21_gram0_run0 : Option (Grid 12) := box19941_21_gram0_run0Rows.map Grid.ofRows
theorem box19941_21_gram0_run0_eq : (box19941_21_start.bind (run row19941Orientation.signs 20 0x21302153321021532130321021532130321021532130321021533210215343713251753121303210)) = box19941_21_gram0_run0 := by decide +kernel

theorem box19941_21_gram0_run : box19941_21_start.bind (run row19941Orientation.signs 20 0x21302153321021532130321021532130321021532130321021533210215343713251753121303210) = box19941_21_gram0_run0 :=
  box19941_21_gram0_run0_eq

def box19941_21_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram0_run0 0 0 1 11 (116401140153567) false).map Grid.toRows)
def box19941_21_gram0_left : Option (Grid 12) := box19941_21_gram0_leftRows.map Grid.ofRows
theorem box19941_21_gram0_left_eq : splitChild? row19941Orientation.signs box19941_21_gram0_run0 0 0 1 11 (116401140153567) false = box19941_21_gram0_left := by decide +kernel

def box19941_21_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram0_run0 0 0 1 11 (116401140153567) true).map Grid.toRows)
def box19941_21_gram0_right : Option (Grid 12) := box19941_21_gram0_rightRows.map Grid.ofRows
theorem box19941_21_gram0_right_eq : splitChild? row19941Orientation.signs box19941_21_gram0_run0 0 0 1 11 (116401140153567) true = box19941_21_gram0_right := by decide +kernel

def box19941_21_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram0_left.bind (run row19941Orientation.signs 20 0x42106052657150218230213063206120321061532153605275326032502121303210215321303210))).map Grid.toRows)
def box19941_21_gram1_run0 : Option (Grid 12) := box19941_21_gram1_run0Rows.map Grid.ofRows
theorem box19941_21_gram1_run0_eq : (box19941_21_gram0_left.bind (run row19941Orientation.signs 20 0x42106052657150218230213063206120321061532153605275326032502121303210215321303210)) = box19941_21_gram1_run0 := by decide +kernel

theorem box19941_21_gram1_run : box19941_21_gram0_left.bind (run row19941Orientation.signs 20 0x42106052657150218230213063206120321061532153605275326032502121303210215321303210) = box19941_21_gram1_run0 :=
  box19941_21_gram1_run0_eq

def box19941_21_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram1_run0 0 0 3 11 (-116401140153567) false).map Grid.toRows)
def box19941_21_gram1_left : Option (Grid 12) := box19941_21_gram1_leftRows.map Grid.ofRows
theorem box19941_21_gram1_left_eq : splitChild? row19941Orientation.signs box19941_21_gram1_run0 0 0 3 11 (-116401140153567) false = box19941_21_gram1_left := by decide +kernel

def box19941_21_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram1_run0 0 0 3 11 (-116401140153567) true).map Grid.toRows)
def box19941_21_gram1_right : Option (Grid 12) := box19941_21_gram1_rightRows.map Grid.ofRows
theorem box19941_21_gram1_right_eq : splitChild? row19941Orientation.signs box19941_21_gram1_run0 0 0 3 11 (-116401140153567) true = box19941_21_gram1_right := by decide +kernel

theorem box19941_21_gram2_run : box19941_21_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram1_left

def box19941_21_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram1_left 0 0 4 11 (116401140153567) false).map Grid.toRows)
def box19941_21_gram2_left : Option (Grid 12) := box19941_21_gram2_leftRows.map Grid.ofRows
theorem box19941_21_gram2_left_eq : splitChild? row19941Orientation.signs box19941_21_gram1_left 0 0 4 11 (116401140153567) false = box19941_21_gram2_left := by decide +kernel

def box19941_21_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram1_left 0 0 4 11 (116401140153567) true).map Grid.toRows)
def box19941_21_gram2_right : Option (Grid 12) := box19941_21_gram2_rightRows.map Grid.ofRows
theorem box19941_21_gram2_right_eq : splitChild? row19941Orientation.signs box19941_21_gram1_left 0 0 4 11 (116401140153567) true = box19941_21_gram2_right := by decide +kernel

theorem box19941_21_gram3_run : box19941_21_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram2_left

def box19941_21_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram2_left 0 0 1 11 (70675871172963) false).map Grid.toRows)
def box19941_21_gram3_left : Option (Grid 12) := box19941_21_gram3_leftRows.map Grid.ofRows
theorem box19941_21_gram3_left_eq : splitChild? row19941Orientation.signs box19941_21_gram2_left 0 0 1 11 (70675871172963) false = box19941_21_gram3_left := by decide +kernel

def box19941_21_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram2_left 0 0 1 11 (70675871172963) true).map Grid.toRows)
def box19941_21_gram3_right : Option (Grid 12) := box19941_21_gram3_rightRows.map Grid.ofRows
theorem box19941_21_gram3_right_eq : splitChild? row19941Orientation.signs box19941_21_gram2_left 0 0 1 11 (70675871172963) true = box19941_21_gram3_right := by decide +kernel

def box19941_21_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram3_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_21_gram4_run0 : Option (Grid 12) := box19941_21_gram4_run0Rows.map Grid.ofRows
theorem box19941_21_gram4_run0_eq : (box19941_21_gram3_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_21_gram4_run0 := by decide +kernel

theorem box19941_21_gram4_run : box19941_21_gram3_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_21_gram4_run0 :=
  box19941_21_gram4_run0_eq

def box19941_21_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram4_run0 0 0 3 11 (-162126409134171) false).map Grid.toRows)
def box19941_21_gram4_left : Option (Grid 12) := box19941_21_gram4_leftRows.map Grid.ofRows
theorem box19941_21_gram4_left_eq : splitChild? row19941Orientation.signs box19941_21_gram4_run0 0 0 3 11 (-162126409134171) false = box19941_21_gram4_left := by decide +kernel

def box19941_21_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram4_run0 0 0 3 11 (-162126409134171) true).map Grid.toRows)
def box19941_21_gram4_right : Option (Grid 12) := box19941_21_gram4_rightRows.map Grid.ofRows
theorem box19941_21_gram4_right_eq : splitChild? row19941Orientation.signs box19941_21_gram4_run0 0 0 3 11 (-162126409134171) true = box19941_21_gram4_right := by decide +kernel

theorem box19941_21_gram10_run : box19941_21_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram4_right

def box19941_21_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram4_right 0 0 4 11 (70675871172963) false).map Grid.toRows)
def box19941_21_gram10_left : Option (Grid 12) := box19941_21_gram10_leftRows.map Grid.ofRows
theorem box19941_21_gram10_left_eq : splitChild? row19941Orientation.signs box19941_21_gram4_right 0 0 4 11 (70675871172963) false = box19941_21_gram10_left := by decide +kernel

def box19941_21_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram4_right 0 0 4 11 (70675871172963) true).map Grid.toRows)
def box19941_21_gram10_right : Option (Grid 12) := box19941_21_gram10_rightRows.map Grid.ofRows
theorem box19941_21_gram10_right_eq : splitChild? row19941Orientation.signs box19941_21_gram4_right 0 0 4 11 (70675871172963) true = box19941_21_gram10_right := by decide +kernel

theorem box19941_21_gram11_run : box19941_21_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram10_left

def box19941_21_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram10_left 0 0 3 11 (-139263774643869) false).map Grid.toRows)
def box19941_21_gram11_left : Option (Grid 12) := box19941_21_gram11_leftRows.map Grid.ofRows
theorem box19941_21_gram11_left_eq : splitChild? row19941Orientation.signs box19941_21_gram10_left 0 0 3 11 (-139263774643869) false = box19941_21_gram11_left := by decide +kernel

def box19941_21_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram10_left 0 0 3 11 (-139263774643869) true).map Grid.toRows)
def box19941_21_gram11_right : Option (Grid 12) := box19941_21_gram11_rightRows.map Grid.ofRows
theorem box19941_21_gram11_right_eq : splitChild? row19941Orientation.signs box19941_21_gram10_left 0 0 3 11 (-139263774643869) true = box19941_21_gram11_right := by decide +kernel

def box19941_21_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3))).map Grid.toRows)
def box19941_21_gram12_run0 : Option (Grid 12) := box19941_21_gram12_run0Rows.map Grid.ofRows
theorem box19941_21_gram12_run0_eq : (box19941_21_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3)) = box19941_21_gram12_run0 := by decide +kernel

theorem box19941_21_gram12_run : box19941_21_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3) = box19941_21_gram12_run0 :=
  box19941_21_gram12_run0_eq

def box19941_21_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram12_run0 0 0 1 11 (47813236682661) false).map Grid.toRows)
def box19941_21_gram12_left : Option (Grid 12) := box19941_21_gram12_leftRows.map Grid.ofRows
theorem box19941_21_gram12_left_eq : splitChild? row19941Orientation.signs box19941_21_gram12_run0 0 0 1 11 (47813236682661) false = box19941_21_gram12_left := by decide +kernel

def box19941_21_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram12_run0 0 0 1 11 (47813236682661) true).map Grid.toRows)
def box19941_21_gram12_right : Option (Grid 12) := box19941_21_gram12_rightRows.map Grid.ofRows
theorem box19941_21_gram12_right_eq : splitChild? row19941Orientation.signs box19941_21_gram12_run0 0 0 1 11 (47813236682661) true = box19941_21_gram12_right := by decide +kernel

def box19941_21_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram11_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
def box19941_21_gram57_run0 : Option (Grid 12) := box19941_21_gram57_run0Rows.map Grid.ofRows
theorem box19941_21_gram57_run0_eq : (box19941_21_gram11_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_21_gram57_run0 := by decide +kernel

theorem box19941_21_gram57_run : box19941_21_gram11_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_21_gram57_run0 :=
  box19941_21_gram57_run0_eq

def box19941_21_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram57_run0 0 0 1 11 (47813236682661) false).map Grid.toRows)
def box19941_21_gram57_left : Option (Grid 12) := box19941_21_gram57_leftRows.map Grid.ofRows
theorem box19941_21_gram57_left_eq : splitChild? row19941Orientation.signs box19941_21_gram57_run0 0 0 1 11 (47813236682661) false = box19941_21_gram57_left := by decide +kernel

def box19941_21_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram57_run0 0 0 1 11 (47813236682661) true).map Grid.toRows)
def box19941_21_gram57_right : Option (Grid 12) := box19941_21_gram57_rightRows.map Grid.ofRows
theorem box19941_21_gram57_right_eq : splitChild? row19941Orientation.signs box19941_21_gram57_run0 0 0 1 11 (47813236682661) true = box19941_21_gram57_right := by decide +kernel

theorem box19941_21_gram81_run : box19941_21_gram57_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram57_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram57_right

def box19941_21_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram57_right 0 0 4 11 (47813236682661) false).map Grid.toRows)
def box19941_21_gram81_left : Option (Grid 12) := box19941_21_gram81_leftRows.map Grid.ofRows
theorem box19941_21_gram81_left_eq : splitChild? row19941Orientation.signs box19941_21_gram57_right 0 0 4 11 (47813236682661) false = box19941_21_gram81_left := by decide +kernel

def box19941_21_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram57_right 0 0 4 11 (47813236682661) true).map Grid.toRows)
def box19941_21_gram81_right : Option (Grid 12) := box19941_21_gram81_rightRows.map Grid.ofRows
theorem box19941_21_gram81_right_eq : splitChild? row19941Orientation.signs box19941_21_gram57_right 0 0 4 11 (47813236682661) true = box19941_21_gram81_right := by decide +kernel

def box19941_21_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_21_gram137_run0 : Option (Grid 12) := box19941_21_gram137_run0Rows.map Grid.ofRows
theorem box19941_21_gram137_run0_eq : (box19941_21_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_21_gram137_run0 := by decide +kernel

theorem box19941_21_gram137_run : box19941_21_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_21_gram137_run0 :=
  box19941_21_gram137_run0_eq

def box19941_21_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram137_run0 0 0 4 11 (70675871172963) false).map Grid.toRows)
def box19941_21_gram137_left : Option (Grid 12) := box19941_21_gram137_leftRows.map Grid.ofRows
theorem box19941_21_gram137_left_eq : splitChild? row19941Orientation.signs box19941_21_gram137_run0 0 0 4 11 (70675871172963) false = box19941_21_gram137_left := by decide +kernel

def box19941_21_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram137_run0 0 0 4 11 (70675871172963) true).map Grid.toRows)
def box19941_21_gram137_right : Option (Grid 12) := box19941_21_gram137_rightRows.map Grid.ofRows
theorem box19941_21_gram137_right_eq : splitChild? row19941Orientation.signs box19941_21_gram137_run0 0 0 4 11 (70675871172963) true = box19941_21_gram137_right := by decide +kernel

def box19941_21_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_21_gram181_run0 : Option (Grid 12) := box19941_21_gram181_run0Rows.map Grid.ofRows
theorem box19941_21_gram181_run0_eq : (box19941_21_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_21_gram181_run0 := by decide +kernel

theorem box19941_21_gram181_run : box19941_21_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_21_gram181_run0 :=
  box19941_21_gram181_run0_eq

def box19941_21_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_run0 0 0 4 11 (116401140153567) false).map Grid.toRows)
def box19941_21_gram181_left : Option (Grid 12) := box19941_21_gram181_leftRows.map Grid.ofRows
theorem box19941_21_gram181_left_eq : splitChild? row19941Orientation.signs box19941_21_gram181_run0 0 0 4 11 (116401140153567) false = box19941_21_gram181_left := by decide +kernel

def box19941_21_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_run0 0 0 4 11 (116401140153567) true).map Grid.toRows)
def box19941_21_gram181_right : Option (Grid 12) := box19941_21_gram181_rightRows.map Grid.ofRows
theorem box19941_21_gram181_right_eq : splitChild? row19941Orientation.signs box19941_21_gram181_run0 0 0 4 11 (116401140153567) true = box19941_21_gram181_right := by decide +kernel

theorem box19941_21_gram182_run : box19941_21_gram181_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram181_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram181_left

def box19941_21_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_left 0 0 1 11 (70675871172963) false).map Grid.toRows)
def box19941_21_gram182_left : Option (Grid 12) := box19941_21_gram182_leftRows.map Grid.ofRows
theorem box19941_21_gram182_left_eq : splitChild? row19941Orientation.signs box19941_21_gram181_left 0 0 1 11 (70675871172963) false = box19941_21_gram182_left := by decide +kernel

def box19941_21_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_left 0 0 1 11 (70675871172963) true).map Grid.toRows)
def box19941_21_gram182_right : Option (Grid 12) := box19941_21_gram182_rightRows.map Grid.ofRows
theorem box19941_21_gram182_right_eq : splitChild? row19941Orientation.signs box19941_21_gram181_left 0 0 1 11 (70675871172963) true = box19941_21_gram182_right := by decide +kernel

theorem box19941_21_gram240_run : box19941_21_gram182_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram182_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram182_right

def box19941_21_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram182_right 0 0 3 11 (-70675871172964) false).map Grid.toRows)
def box19941_21_gram240_left : Option (Grid 12) := box19941_21_gram240_leftRows.map Grid.ofRows
theorem box19941_21_gram240_left_eq : splitChild? row19941Orientation.signs box19941_21_gram182_right 0 0 3 11 (-70675871172964) false = box19941_21_gram240_left := by decide +kernel

def box19941_21_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram182_right 0 0 3 11 (-70675871172964) true).map Grid.toRows)
def box19941_21_gram240_right : Option (Grid 12) := box19941_21_gram240_rightRows.map Grid.ofRows
theorem box19941_21_gram240_right_eq : splitChild? row19941Orientation.signs box19941_21_gram182_right 0 0 3 11 (-70675871172964) true = box19941_21_gram240_right := by decide +kernel

theorem box19941_21_gram241_run : box19941_21_gram240_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram240_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram240_left

def box19941_21_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram240_left 0 0 4 11 (70675871172963) false).map Grid.toRows)
def box19941_21_gram241_left : Option (Grid 12) := box19941_21_gram241_leftRows.map Grid.ofRows
theorem box19941_21_gram241_left_eq : splitChild? row19941Orientation.signs box19941_21_gram240_left 0 0 4 11 (70675871172963) false = box19941_21_gram241_left := by decide +kernel

def box19941_21_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram240_left 0 0 4 11 (70675871172963) true).map Grid.toRows)
def box19941_21_gram241_right : Option (Grid 12) := box19941_21_gram241_rightRows.map Grid.ofRows
theorem box19941_21_gram241_right_eq : splitChild? row19941Orientation.signs box19941_21_gram240_left 0 0 4 11 (70675871172963) true = box19941_21_gram241_right := by decide +kernel

theorem box19941_21_gram242_run : box19941_21_gram241_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram241_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram241_left

def box19941_21_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram241_left 0 0 1 11 (93538505663265) false).map Grid.toRows)
def box19941_21_gram242_left : Option (Grid 12) := box19941_21_gram242_leftRows.map Grid.ofRows
theorem box19941_21_gram242_left_eq : splitChild? row19941Orientation.signs box19941_21_gram241_left 0 0 1 11 (93538505663265) false = box19941_21_gram242_left := by decide +kernel

def box19941_21_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram241_left 0 0 1 11 (93538505663265) true).map Grid.toRows)
def box19941_21_gram242_right : Option (Grid 12) := box19941_21_gram242_rightRows.map Grid.ofRows
theorem box19941_21_gram242_right_eq : splitChild? row19941Orientation.signs box19941_21_gram241_left 0 0 1 11 (93538505663265) true = box19941_21_gram242_right := by decide +kernel

def box19941_21_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram0_right.bind (run row19941Orientation.signs 28 0x321072536153215360326571b25121306120421032102153213032102153213032102153605275322130321021536032b351502121303210))).map Grid.toRows)
def box19941_21_gram342_run0 : Option (Grid 12) := box19941_21_gram342_run0Rows.map Grid.ofRows
theorem box19941_21_gram342_run0_eq : (box19941_21_gram0_right.bind (run row19941Orientation.signs 28 0x321072536153215360326571b25121306120421032102153213032102153213032102153605275322130321021536032b351502121303210)) = box19941_21_gram342_run0 := by decide +kernel

theorem box19941_21_gram342_run : box19941_21_gram0_right.bind (run row19941Orientation.signs 28 0x321072536153215360326571b25121306120421032102153213032102153213032102153605275322130321021536032b351502121303210) = box19941_21_gram342_run0 :=
  box19941_21_gram342_run0_eq

def box19941_21_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_run0 0 0 4 11 (116401140153567) false).map Grid.toRows)
def box19941_21_gram342_left : Option (Grid 12) := box19941_21_gram342_leftRows.map Grid.ofRows
theorem box19941_21_gram342_left_eq : splitChild? row19941Orientation.signs box19941_21_gram342_run0 0 0 4 11 (116401140153567) false = box19941_21_gram342_left := by decide +kernel

def box19941_21_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_run0 0 0 4 11 (116401140153567) true).map Grid.toRows)
def box19941_21_gram342_right : Option (Grid 12) := box19941_21_gram342_rightRows.map Grid.ofRows
theorem box19941_21_gram342_right_eq : splitChild? row19941Orientation.signs box19941_21_gram342_run0 0 0 4 11 (116401140153567) true = box19941_21_gram342_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
