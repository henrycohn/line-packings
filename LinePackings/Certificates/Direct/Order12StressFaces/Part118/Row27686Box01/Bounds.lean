module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (203972601091980, 204157319045446)))).map Grid.toRows)
def box27686_1_start : Option (Grid 12) := box27686_1_startRows.map Grid.ofRows
theorem box27686_1_start_eq : (some (angleStart row27686Pattern row27686Cuts (203972601091980, 204157319045446))) = box27686_1_start := by decide +kernel

def box27686_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140))).map Grid.toRows)
def box27686_1_gram0_run0 : Option (Grid 12) := box27686_1_gram0_run0Rows.map Grid.ofRows
theorem box27686_1_gram0_run0_eq : (box27686_1_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140)) = box27686_1_gram0_run0 := by decide +kernel

theorem box27686_1_gram0_run : box27686_1_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140) = box27686_1_gram0_run0 :=
  box27686_1_gram0_run0_eq

def box27686_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_run0 0 0 3 7 (9860981572617) false).map Grid.toRows)
def box27686_1_gram0_left : Option (Grid 12) := box27686_1_gram0_leftRows.map Grid.ofRows
theorem box27686_1_gram0_left_eq : splitChild? row27686Orientation.signs box27686_1_gram0_run0 0 0 3 7 (9860981572617) false = box27686_1_gram0_left := by decide +kernel

def box27686_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_run0 0 0 3 7 (9860981572617) true).map Grid.toRows)
def box27686_1_gram0_right : Option (Grid 12) := box27686_1_gram0_rightRows.map Grid.ofRows
theorem box27686_1_gram0_right_eq : splitChild? row27686Orientation.signs box27686_1_gram0_run0 0 0 3 7 (9860981572617) true = box27686_1_gram0_right := by decide +kernel

theorem box27686_1_gram1_run : box27686_1_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram0_left

def box27686_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_left 0 0 3 7 (-87287187163798) false).map Grid.toRows)
def box27686_1_gram1_left : Option (Grid 12) := box27686_1_gram1_leftRows.map Grid.ofRows
theorem box27686_1_gram1_left_eq : splitChild? row27686Orientation.signs box27686_1_gram0_left 0 0 3 7 (-87287187163798) false = box27686_1_gram1_left := by decide +kernel

def box27686_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_left 0 0 3 7 (-87287187163798) true).map Grid.toRows)
def box27686_1_gram1_right : Option (Grid 12) := box27686_1_gram1_rightRows.map Grid.ofRows
theorem box27686_1_gram1_right_eq : splitChild? row27686Orientation.signs box27686_1_gram0_left 0 0 3 7 (-87287187163798) true = box27686_1_gram1_right := by decide +kernel

theorem box27686_1_gram15_run : box27686_1_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram1_right

def box27686_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram1_right 0 0 1 7 (-109151191377454) false).map Grid.toRows)
def box27686_1_gram15_left : Option (Grid 12) := box27686_1_gram15_leftRows.map Grid.ofRows
theorem box27686_1_gram15_left_eq : splitChild? row27686Orientation.signs box27686_1_gram1_right 0 0 1 7 (-109151191377454) false = box27686_1_gram15_left := by decide +kernel

def box27686_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram1_right 0 0 1 7 (-109151191377454) true).map Grid.toRows)
def box27686_1_gram15_right : Option (Grid 12) := box27686_1_gram15_rightRows.map Grid.ofRows
theorem box27686_1_gram15_right_eq : splitChild? row27686Orientation.signs box27686_1_gram1_right 0 0 1 7 (-109151191377454) true = box27686_1_gram15_right := by decide +kernel

def box27686_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram15_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_1_gram16_run0 : Option (Grid 12) := box27686_1_gram16_run0Rows.map Grid.ofRows
theorem box27686_1_gram16_run0_eq : (box27686_1_gram15_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_1_gram16_run0 := by decide +kernel

theorem box27686_1_gram16_run : box27686_1_gram15_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_1_gram16_run0 :=
  box27686_1_gram16_run0_eq

def box27686_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_run0 0 0 1 10 (109151191377454) false).map Grid.toRows)
def box27686_1_gram16_left : Option (Grid 12) := box27686_1_gram16_leftRows.map Grid.ofRows
theorem box27686_1_gram16_left_eq : splitChild? row27686Orientation.signs box27686_1_gram16_run0 0 0 1 10 (109151191377454) false = box27686_1_gram16_left := by decide +kernel

def box27686_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_run0 0 0 1 10 (109151191377454) true).map Grid.toRows)
def box27686_1_gram16_right : Option (Grid 12) := box27686_1_gram16_rightRows.map Grid.ofRows
theorem box27686_1_gram16_right_eq : splitChild? row27686Orientation.signs box27686_1_gram16_run0 0 0 1 10 (109151191377454) true = box27686_1_gram16_right := by decide +kernel

theorem box27686_1_gram68_run : box27686_1_gram16_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram16_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram16_right

def box27686_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_right 0 0 3 7 (-38713102795591) false).map Grid.toRows)
def box27686_1_gram68_left : Option (Grid 12) := box27686_1_gram68_leftRows.map Grid.ofRows
theorem box27686_1_gram68_left_eq : splitChild? row27686Orientation.signs box27686_1_gram16_right 0 0 3 7 (-38713102795591) false = box27686_1_gram68_left := by decide +kernel

def box27686_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_right 0 0 3 7 (-38713102795591) true).map Grid.toRows)
def box27686_1_gram68_right : Option (Grid 12) := box27686_1_gram68_rightRows.map Grid.ofRows
theorem box27686_1_gram68_right_eq : splitChild? row27686Orientation.signs box27686_1_gram16_right 0 0 3 7 (-38713102795591) true = box27686_1_gram68_right := by decide +kernel

theorem box27686_1_gram78_run : box27686_1_gram68_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram68_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram68_right

def box27686_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram68_right 0 0 1 7 (-156654255211450) false).map Grid.toRows)
def box27686_1_gram78_left : Option (Grid 12) := box27686_1_gram78_leftRows.map Grid.ofRows
theorem box27686_1_gram78_left_eq : splitChild? row27686Orientation.signs box27686_1_gram68_right 0 0 1 7 (-156654255211450) false = box27686_1_gram78_left := by decide +kernel

def box27686_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram68_right 0 0 1 7 (-156654255211450) true).map Grid.toRows)
def box27686_1_gram78_right : Option (Grid 12) := box27686_1_gram78_rightRows.map Grid.ofRows
theorem box27686_1_gram78_right_eq : splitChild? row27686Orientation.signs box27686_1_gram68_right 0 0 1 7 (-156654255211450) true = box27686_1_gram78_right := by decide +kernel

theorem box27686_1_gram96_run : box27686_1_gram78_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram78_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram78_right

def box27686_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram78_right 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram96_left : Option (Grid 12) := box27686_1_gram96_leftRows.map Grid.ofRows
theorem box27686_1_gram96_left_eq : splitChild? row27686Orientation.signs box27686_1_gram78_right 0 0 1 10 (156654255211450) false = box27686_1_gram96_left := by decide +kernel

def box27686_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram78_right 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram96_right : Option (Grid 12) := box27686_1_gram96_rightRows.map Grid.ofRows
theorem box27686_1_gram96_right_eq : splitChild? row27686Orientation.signs box27686_1_gram78_right 0 0 1 10 (156654255211450) true = box27686_1_gram96_right := by decide +kernel

theorem box27686_1_gram137_run : box27686_1_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram15_right

def box27686_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram15_right 0 0 1 10 (109151191377454) false).map Grid.toRows)
def box27686_1_gram137_left : Option (Grid 12) := box27686_1_gram137_leftRows.map Grid.ofRows
theorem box27686_1_gram137_left_eq : splitChild? row27686Orientation.signs box27686_1_gram15_right 0 0 1 10 (109151191377454) false = box27686_1_gram137_left := by decide +kernel

def box27686_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram15_right 0 0 1 10 (109151191377454) true).map Grid.toRows)
def box27686_1_gram137_right : Option (Grid 12) := box27686_1_gram137_rightRows.map Grid.ofRows
theorem box27686_1_gram137_right_eq : splitChild? row27686Orientation.signs box27686_1_gram15_right 0 0 1 10 (109151191377454) true = box27686_1_gram137_right := by decide +kernel

theorem box27686_1_gram171_run : box27686_1_gram137_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram137_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram137_right

def box27686_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram137_right 0 0 3 7 (-38713102795591) false).map Grid.toRows)
def box27686_1_gram171_left : Option (Grid 12) := box27686_1_gram171_leftRows.map Grid.ofRows
theorem box27686_1_gram171_left_eq : splitChild? row27686Orientation.signs box27686_1_gram137_right 0 0 3 7 (-38713102795591) false = box27686_1_gram171_left := by decide +kernel

def box27686_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram137_right 0 0 3 7 (-38713102795591) true).map Grid.toRows)
def box27686_1_gram171_right : Option (Grid 12) := box27686_1_gram171_rightRows.map Grid.ofRows
theorem box27686_1_gram171_right_eq : splitChild? row27686Orientation.signs box27686_1_gram137_right 0 0 3 7 (-38713102795591) true = box27686_1_gram171_right := by decide +kernel

def box27686_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram171_right.bind (run row27686Orientation.signs 4 0x2130327070327031))).map Grid.toRows)
def box27686_1_gram177_run0 : Option (Grid 12) := box27686_1_gram177_run0Rows.map Grid.ofRows
theorem box27686_1_gram177_run0_eq : (box27686_1_gram171_right.bind (run row27686Orientation.signs 4 0x2130327070327031)) = box27686_1_gram177_run0 := by decide +kernel

theorem box27686_1_gram177_run : box27686_1_gram171_right.bind (run row27686Orientation.signs 4 0x2130327070327031) = box27686_1_gram177_run0 :=
  box27686_1_gram177_run0_eq

def box27686_1_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram177_run0 0 0 1 7 (-61648127543458) false).map Grid.toRows)
def box27686_1_gram177_left : Option (Grid 12) := box27686_1_gram177_leftRows.map Grid.ofRows
theorem box27686_1_gram177_left_eq : splitChild? row27686Orientation.signs box27686_1_gram177_run0 0 0 1 7 (-61648127543458) false = box27686_1_gram177_left := by decide +kernel

def box27686_1_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram177_run0 0 0 1 7 (-61648127543458) true).map Grid.toRows)
def box27686_1_gram177_right : Option (Grid 12) := box27686_1_gram177_rightRows.map Grid.ofRows
theorem box27686_1_gram177_right_eq : splitChild? row27686Orientation.signs box27686_1_gram177_run0 0 0 1 7 (-61648127543458) true = box27686_1_gram177_right := by decide +kernel

theorem box27686_1_gram178_run : box27686_1_gram177_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram177_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram177_left

def box27686_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram177_left 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram178_left : Option (Grid 12) := box27686_1_gram178_leftRows.map Grid.ofRows
theorem box27686_1_gram178_left_eq : splitChild? row27686Orientation.signs box27686_1_gram177_left 0 0 1 10 (156654255211450) false = box27686_1_gram178_left := by decide +kernel

def box27686_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram177_left 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram178_right : Option (Grid 12) := box27686_1_gram178_rightRows.map Grid.ofRows
theorem box27686_1_gram178_right_eq : splitChild? row27686Orientation.signs box27686_1_gram177_left 0 0 1 10 (156654255211450) true = box27686_1_gram178_right := by decide +kernel

def box27686_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram178_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_1_gram179_run0 : Option (Grid 12) := box27686_1_gram179_run0Rows.map Grid.ofRows
theorem box27686_1_gram179_run0_eq : (box27686_1_gram178_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_1_gram179_run0 := by decide +kernel

theorem box27686_1_gram179_run : box27686_1_gram178_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_1_gram179_run0 :=
  box27686_1_gram179_run0_eq

def box27686_1_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram179_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
def box27686_1_gram179_left : Option (Grid 12) := box27686_1_gram179_leftRows.map Grid.ofRows
theorem box27686_1_gram179_left_eq : splitChild? row27686Orientation.signs box27686_1_gram179_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram179_left := by decide +kernel

def box27686_1_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram179_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
def box27686_1_gram179_right : Option (Grid 12) := box27686_1_gram179_rightRows.map Grid.ofRows
theorem box27686_1_gram179_right_eq : splitChild? row27686Orientation.signs box27686_1_gram179_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram179_right := by decide +kernel

theorem box27686_1_gram238_run : box27686_1_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram0_right

def box27686_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_right 0 0 3 7 (107009150309031) false).map Grid.toRows)
def box27686_1_gram238_left : Option (Grid 12) := box27686_1_gram238_leftRows.map Grid.ofRows
theorem box27686_1_gram238_left_eq : splitChild? row27686Orientation.signs box27686_1_gram0_right 0 0 3 7 (107009150309031) false = box27686_1_gram238_left := by decide +kernel

def box27686_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram0_right 0 0 3 7 (107009150309031) true).map Grid.toRows)
def box27686_1_gram238_right : Option (Grid 12) := box27686_1_gram238_rightRows.map Grid.ofRows
theorem box27686_1_gram238_right_eq : splitChild? row27686Orientation.signs box27686_1_gram0_right 0 0 3 7 (107009150309031) true = box27686_1_gram238_right := by decide +kernel

theorem box27686_1_gram239_run : box27686_1_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram238_left

def box27686_1_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram238_left 0 0 1 7 (-109151191377454) false).map Grid.toRows)
def box27686_1_gram239_left : Option (Grid 12) := box27686_1_gram239_leftRows.map Grid.ofRows
theorem box27686_1_gram239_left_eq : splitChild? row27686Orientation.signs box27686_1_gram238_left 0 0 1 7 (-109151191377454) false = box27686_1_gram239_left := by decide +kernel

def box27686_1_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram238_left 0 0 1 7 (-109151191377454) true).map Grid.toRows)
def box27686_1_gram239_right : Option (Grid 12) := box27686_1_gram239_rightRows.map Grid.ofRows
theorem box27686_1_gram239_right_eq : splitChild? row27686Orientation.signs box27686_1_gram238_left 0 0 1 7 (-109151191377454) true = box27686_1_gram239_right := by decide +kernel

def box27686_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram239_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_1_gram240_run0 : Option (Grid 12) := box27686_1_gram240_run0Rows.map Grid.ofRows
theorem box27686_1_gram240_run0_eq : (box27686_1_gram239_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_1_gram240_run0 := by decide +kernel

theorem box27686_1_gram240_run : box27686_1_gram239_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_1_gram240_run0 :=
  box27686_1_gram240_run0_eq

def box27686_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram240_run0 0 0 1 10 (109151191377454) false).map Grid.toRows)
def box27686_1_gram240_left : Option (Grid 12) := box27686_1_gram240_leftRows.map Grid.ofRows
theorem box27686_1_gram240_left_eq : splitChild? row27686Orientation.signs box27686_1_gram240_run0 0 0 1 10 (109151191377454) false = box27686_1_gram240_left := by decide +kernel

def box27686_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram240_run0 0 0 1 10 (109151191377454) true).map Grid.toRows)
def box27686_1_gram240_right : Option (Grid 12) := box27686_1_gram240_rightRows.map Grid.ofRows
theorem box27686_1_gram240_right_eq : splitChild? row27686Orientation.signs box27686_1_gram240_run0 0 0 1 10 (109151191377454) true = box27686_1_gram240_right := by decide +kernel

theorem box27686_1_gram319_run : box27686_1_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram239_right

def box27686_1_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram239_right 0 0 1 10 (109151191377454) false).map Grid.toRows)
def box27686_1_gram319_left : Option (Grid 12) := box27686_1_gram319_leftRows.map Grid.ofRows
theorem box27686_1_gram319_left_eq : splitChild? row27686Orientation.signs box27686_1_gram239_right 0 0 1 10 (109151191377454) false = box27686_1_gram319_left := by decide +kernel

def box27686_1_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram239_right 0 0 1 10 (109151191377454) true).map Grid.toRows)
def box27686_1_gram319_right : Option (Grid 12) := box27686_1_gram319_rightRows.map Grid.ofRows
theorem box27686_1_gram319_right_eq : splitChild? row27686Orientation.signs box27686_1_gram239_right 0 0 1 10 (109151191377454) true = box27686_1_gram319_right := by decide +kernel

theorem box27686_1_gram320_run : box27686_1_gram319_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram319_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram319_left

def box27686_1_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram319_left 0 0 3 7 (58435065940824) false).map Grid.toRows)
def box27686_1_gram320_left : Option (Grid 12) := box27686_1_gram320_leftRows.map Grid.ofRows
theorem box27686_1_gram320_left_eq : splitChild? row27686Orientation.signs box27686_1_gram319_left 0 0 3 7 (58435065940824) false = box27686_1_gram320_left := by decide +kernel

def box27686_1_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram319_left 0 0 3 7 (58435065940824) true).map Grid.toRows)
def box27686_1_gram320_right : Option (Grid 12) := box27686_1_gram320_rightRows.map Grid.ofRows
theorem box27686_1_gram320_right_eq : splitChild? row27686Orientation.signs box27686_1_gram319_left 0 0 3 7 (58435065940824) true = box27686_1_gram320_right := by decide +kernel

theorem box27686_1_gram321_run : box27686_1_gram320_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram320_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram320_left

def box27686_1_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram320_left 0 0 1 7 (-61648127543458) false).map Grid.toRows)
def box27686_1_gram321_left : Option (Grid 12) := box27686_1_gram321_leftRows.map Grid.ofRows
theorem box27686_1_gram321_left_eq : splitChild? row27686Orientation.signs box27686_1_gram320_left 0 0 1 7 (-61648127543458) false = box27686_1_gram321_left := by decide +kernel

def box27686_1_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram320_left 0 0 1 7 (-61648127543458) true).map Grid.toRows)
def box27686_1_gram321_right : Option (Grid 12) := box27686_1_gram321_rightRows.map Grid.ofRows
theorem box27686_1_gram321_right_eq : splitChild? row27686Orientation.signs box27686_1_gram320_left 0 0 1 7 (-61648127543458) true = box27686_1_gram321_right := by decide +kernel

theorem box27686_1_gram370_run : box27686_1_gram320_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram320_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram320_right

def box27686_1_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram320_right 0 0 1 7 (-61648127543458) false).map Grid.toRows)
def box27686_1_gram370_left : Option (Grid 12) := box27686_1_gram370_leftRows.map Grid.ofRows
theorem box27686_1_gram370_left_eq : splitChild? row27686Orientation.signs box27686_1_gram320_right 0 0 1 7 (-61648127543458) false = box27686_1_gram370_left := by decide +kernel

def box27686_1_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram320_right 0 0 1 7 (-61648127543458) true).map Grid.toRows)
def box27686_1_gram370_right : Option (Grid 12) := box27686_1_gram370_rightRows.map Grid.ofRows
theorem box27686_1_gram370_right_eq : splitChild? row27686Orientation.signs box27686_1_gram320_right 0 0 1 7 (-61648127543458) true = box27686_1_gram370_right := by decide +kernel

theorem box27686_1_gram400_run : box27686_1_gram370_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram370_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram370_right

def box27686_1_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram370_right 0 0 1 10 (61648127543458) false).map Grid.toRows)
def box27686_1_gram400_left : Option (Grid 12) := box27686_1_gram400_leftRows.map Grid.ofRows
theorem box27686_1_gram400_left_eq : splitChild? row27686Orientation.signs box27686_1_gram370_right 0 0 1 10 (61648127543458) false = box27686_1_gram400_left := by decide +kernel

def box27686_1_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram370_right 0 0 1 10 (61648127543458) true).map Grid.toRows)
def box27686_1_gram400_right : Option (Grid 12) := box27686_1_gram400_rightRows.map Grid.ofRows
theorem box27686_1_gram400_right_eq : splitChild? row27686Orientation.signs box27686_1_gram370_right 0 0 1 10 (61648127543458) true = box27686_1_gram400_right := by decide +kernel

theorem box27686_1_gram434_run : box27686_1_gram400_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram400_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram400_right

def box27686_1_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram400_right 0 0 3 7 (82722108124927) false).map Grid.toRows)
def box27686_1_gram434_left : Option (Grid 12) := box27686_1_gram434_leftRows.map Grid.ofRows
theorem box27686_1_gram434_left_eq : splitChild? row27686Orientation.signs box27686_1_gram400_right 0 0 3 7 (82722108124927) false = box27686_1_gram434_left := by decide +kernel

def box27686_1_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram400_right 0 0 3 7 (82722108124927) true).map Grid.toRows)
def box27686_1_gram434_right : Option (Grid 12) := box27686_1_gram434_rightRows.map Grid.ofRows
theorem box27686_1_gram434_right_eq : splitChild? row27686Orientation.signs box27686_1_gram400_right 0 0 3 7 (82722108124927) true = box27686_1_gram434_right := by decide +kernel

theorem box27686_1_gram450_run : box27686_1_gram434_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram434_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram434_right

def box27686_1_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram434_right 0 0 1 7 (-37896595626460) false).map Grid.toRows)
def box27686_1_gram450_left : Option (Grid 12) := box27686_1_gram450_leftRows.map Grid.ofRows
theorem box27686_1_gram450_left_eq : splitChild? row27686Orientation.signs box27686_1_gram434_right 0 0 1 7 (-37896595626460) false = box27686_1_gram450_left := by decide +kernel

def box27686_1_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram434_right 0 0 1 7 (-37896595626460) true).map Grid.toRows)
def box27686_1_gram450_right : Option (Grid 12) := box27686_1_gram450_rightRows.map Grid.ofRows
theorem box27686_1_gram450_right_eq : splitChild? row27686Orientation.signs box27686_1_gram434_right 0 0 1 7 (-37896595626460) true = box27686_1_gram450_right := by decide +kernel

theorem box27686_1_gram454_run : box27686_1_gram450_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram450_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram450_right

def box27686_1_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram450_right 0 0 1 10 (85399659460456) false).map Grid.toRows)
def box27686_1_gram454_left : Option (Grid 12) := box27686_1_gram454_leftRows.map Grid.ofRows
theorem box27686_1_gram454_left_eq : splitChild? row27686Orientation.signs box27686_1_gram450_right 0 0 1 10 (85399659460456) false = box27686_1_gram454_left := by decide +kernel

def box27686_1_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram450_right 0 0 1 10 (85399659460456) true).map Grid.toRows)
def box27686_1_gram454_right : Option (Grid 12) := box27686_1_gram454_rightRows.map Grid.ofRows
theorem box27686_1_gram454_right_eq : splitChild? row27686Orientation.signs box27686_1_gram450_right 0 0 1 10 (85399659460456) true = box27686_1_gram454_right := by decide +kernel

theorem box27686_1_gram485_run : box27686_1_gram319_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram319_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram319_right

def box27686_1_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram319_right 0 0 3 7 (58435065940824) false).map Grid.toRows)
def box27686_1_gram485_left : Option (Grid 12) := box27686_1_gram485_leftRows.map Grid.ofRows
theorem box27686_1_gram485_left_eq : splitChild? row27686Orientation.signs box27686_1_gram319_right 0 0 3 7 (58435065940824) false = box27686_1_gram485_left := by decide +kernel

def box27686_1_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram319_right 0 0 3 7 (58435065940824) true).map Grid.toRows)
def box27686_1_gram485_right : Option (Grid 12) := box27686_1_gram485_rightRows.map Grid.ofRows
theorem box27686_1_gram485_right_eq : splitChild? row27686Orientation.signs box27686_1_gram319_right 0 0 3 7 (58435065940824) true = box27686_1_gram485_right := by decide +kernel

theorem box27686_1_gram486_run : box27686_1_gram485_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram485_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram485_left

def box27686_1_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram485_left 0 0 1 7 (-61648127543458) false).map Grid.toRows)
def box27686_1_gram486_left : Option (Grid 12) := box27686_1_gram486_leftRows.map Grid.ofRows
theorem box27686_1_gram486_left_eq : splitChild? row27686Orientation.signs box27686_1_gram485_left 0 0 1 7 (-61648127543458) false = box27686_1_gram486_left := by decide +kernel

def box27686_1_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram485_left 0 0 1 7 (-61648127543458) true).map Grid.toRows)
def box27686_1_gram486_right : Option (Grid 12) := box27686_1_gram486_rightRows.map Grid.ofRows
theorem box27686_1_gram486_right_eq : splitChild? row27686Orientation.signs box27686_1_gram485_left 0 0 1 7 (-61648127543458) true = box27686_1_gram486_right := by decide +kernel

theorem box27686_1_gram487_run : box27686_1_gram486_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram486_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram486_left

def box27686_1_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram486_left 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram487_left : Option (Grid 12) := box27686_1_gram487_leftRows.map Grid.ofRows
theorem box27686_1_gram487_left_eq : splitChild? row27686Orientation.signs box27686_1_gram486_left 0 0 1 10 (156654255211450) false = box27686_1_gram487_left := by decide +kernel

def box27686_1_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram486_left 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram487_right : Option (Grid 12) := box27686_1_gram487_rightRows.map Grid.ofRows
theorem box27686_1_gram487_right_eq : splitChild? row27686Orientation.signs box27686_1_gram486_left 0 0 1 10 (156654255211450) true = box27686_1_gram487_right := by decide +kernel

def box27686_1_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram487_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_1_gram488_run0 : Option (Grid 12) := box27686_1_gram488_run0Rows.map Grid.ofRows
theorem box27686_1_gram488_run0_eq : (box27686_1_gram487_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_1_gram488_run0 := by decide +kernel

theorem box27686_1_gram488_run : box27686_1_gram487_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_1_gram488_run0 :=
  box27686_1_gram488_run0_eq

def box27686_1_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram488_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
def box27686_1_gram488_left : Option (Grid 12) := box27686_1_gram488_leftRows.map Grid.ofRows
theorem box27686_1_gram488_left_eq : splitChild? row27686Orientation.signs box27686_1_gram488_run0 0 0 3 7 (34148023756720) false = box27686_1_gram488_left := by decide +kernel

def box27686_1_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram488_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
def box27686_1_gram488_right : Option (Grid 12) := box27686_1_gram488_rightRows.map Grid.ofRows
theorem box27686_1_gram488_right_eq : splitChild? row27686Orientation.signs box27686_1_gram488_run0 0 0 3 7 (34148023756720) true = box27686_1_gram488_right := by decide +kernel

def box27686_1_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram488_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_1_gram489_run0 : Option (Grid 12) := box27686_1_gram489_run0Rows.map Grid.ofRows
theorem box27686_1_gram489_run0_eq : (box27686_1_gram488_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_1_gram489_run0 := by decide +kernel

theorem box27686_1_gram489_run : box27686_1_gram488_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_1_gram489_run0 :=
  box27686_1_gram489_run0_eq

def box27686_1_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram489_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
def box27686_1_gram489_left : Option (Grid 12) := box27686_1_gram489_leftRows.map Grid.ofRows
theorem box27686_1_gram489_left_eq : splitChild? row27686Orientation.signs box27686_1_gram489_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram489_left := by decide +kernel

def box27686_1_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram489_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
def box27686_1_gram489_right : Option (Grid 12) := box27686_1_gram489_rightRows.map Grid.ofRows
theorem box27686_1_gram489_right_eq : splitChild? row27686Orientation.signs box27686_1_gram489_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram489_right := by decide +kernel

def box27686_1_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram487_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
def box27686_1_gram539_run0 : Option (Grid 12) := box27686_1_gram539_run0Rows.map Grid.ofRows
theorem box27686_1_gram539_run0_eq : (box27686_1_gram487_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_1_gram539_run0 := by decide +kernel

theorem box27686_1_gram539_run : box27686_1_gram487_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_1_gram539_run0 :=
  box27686_1_gram539_run0_eq

def box27686_1_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram539_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
def box27686_1_gram539_left : Option (Grid 12) := box27686_1_gram539_leftRows.map Grid.ofRows
theorem box27686_1_gram539_left_eq : splitChild? row27686Orientation.signs box27686_1_gram539_run0 0 0 3 7 (34148023756720) false = box27686_1_gram539_left := by decide +kernel

def box27686_1_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram539_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
def box27686_1_gram539_right : Option (Grid 12) := box27686_1_gram539_rightRows.map Grid.ofRows
theorem box27686_1_gram539_right_eq : splitChild? row27686Orientation.signs box27686_1_gram539_run0 0 0 3 7 (34148023756720) true = box27686_1_gram539_right := by decide +kernel

def box27686_1_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram486_right.bind (run row27686Orientation.signs 4 0x3270703232707031))).map Grid.toRows)
def box27686_1_gram574_run0 : Option (Grid 12) := box27686_1_gram574_run0Rows.map Grid.ofRows
theorem box27686_1_gram574_run0_eq : (box27686_1_gram486_right.bind (run row27686Orientation.signs 4 0x3270703232707031)) = box27686_1_gram574_run0 := by decide +kernel

theorem box27686_1_gram574_run : box27686_1_gram486_right.bind (run row27686Orientation.signs 4 0x3270703232707031) = box27686_1_gram574_run0 :=
  box27686_1_gram574_run0_eq

def box27686_1_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram574_run0 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram574_left : Option (Grid 12) := box27686_1_gram574_leftRows.map Grid.ofRows
theorem box27686_1_gram574_left_eq : splitChild? row27686Orientation.signs box27686_1_gram574_run0 0 0 1 10 (156654255211450) false = box27686_1_gram574_left := by decide +kernel

def box27686_1_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram574_run0 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram574_right : Option (Grid 12) := box27686_1_gram574_rightRows.map Grid.ofRows
theorem box27686_1_gram574_right_eq : splitChild? row27686Orientation.signs box27686_1_gram574_run0 0 0 1 10 (156654255211450) true = box27686_1_gram574_right := by decide +kernel

theorem box27686_1_gram575_run : box27686_1_gram574_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram574_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram574_left

def box27686_1_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram574_left 0 0 3 7 (34148023756720) false).map Grid.toRows)
def box27686_1_gram575_left : Option (Grid 12) := box27686_1_gram575_leftRows.map Grid.ofRows
theorem box27686_1_gram575_left_eq : splitChild? row27686Orientation.signs box27686_1_gram574_left 0 0 3 7 (34148023756720) false = box27686_1_gram575_left := by decide +kernel

def box27686_1_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram574_left 0 0 3 7 (34148023756720) true).map Grid.toRows)
def box27686_1_gram575_right : Option (Grid 12) := box27686_1_gram575_rightRows.map Grid.ofRows
theorem box27686_1_gram575_right_eq : splitChild? row27686Orientation.signs box27686_1_gram574_left 0 0 3 7 (34148023756720) true = box27686_1_gram575_right := by decide +kernel

theorem box27686_1_gram613_run : box27686_1_gram485_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram485_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram485_right

def box27686_1_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram485_right 0 0 1 7 (-61648127543458) false).map Grid.toRows)
def box27686_1_gram613_left : Option (Grid 12) := box27686_1_gram613_leftRows.map Grid.ofRows
theorem box27686_1_gram613_left_eq : splitChild? row27686Orientation.signs box27686_1_gram485_right 0 0 1 7 (-61648127543458) false = box27686_1_gram613_left := by decide +kernel

def box27686_1_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram485_right 0 0 1 7 (-61648127543458) true).map Grid.toRows)
def box27686_1_gram613_right : Option (Grid 12) := box27686_1_gram613_rightRows.map Grid.ofRows
theorem box27686_1_gram613_right_eq : splitChild? row27686Orientation.signs box27686_1_gram485_right 0 0 1 7 (-61648127543458) true = box27686_1_gram613_right := by decide +kernel

theorem box27686_1_gram614_run : box27686_1_gram613_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram613_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram613_left

def box27686_1_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram613_left 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram614_left : Option (Grid 12) := box27686_1_gram614_leftRows.map Grid.ofRows
theorem box27686_1_gram614_left_eq : splitChild? row27686Orientation.signs box27686_1_gram613_left 0 0 1 10 (156654255211450) false = box27686_1_gram614_left := by decide +kernel

def box27686_1_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram613_left 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram614_right : Option (Grid 12) := box27686_1_gram614_rightRows.map Grid.ofRows
theorem box27686_1_gram614_right_eq : splitChild? row27686Orientation.signs box27686_1_gram613_left 0 0 1 10 (156654255211450) true = box27686_1_gram614_right := by decide +kernel

def box27686_1_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram614_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_1_gram615_run0 : Option (Grid 12) := box27686_1_gram615_run0Rows.map Grid.ofRows
theorem box27686_1_gram615_run0_eq : (box27686_1_gram614_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram615_run0 := by decide +kernel

theorem box27686_1_gram615_run : box27686_1_gram614_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram615_run0 :=
  box27686_1_gram615_run0_eq

def box27686_1_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram615_run0 0 0 3 7 (82722108124927) false).map Grid.toRows)
def box27686_1_gram615_left : Option (Grid 12) := box27686_1_gram615_leftRows.map Grid.ofRows
theorem box27686_1_gram615_left_eq : splitChild? row27686Orientation.signs box27686_1_gram615_run0 0 0 3 7 (82722108124927) false = box27686_1_gram615_left := by decide +kernel

def box27686_1_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram615_run0 0 0 3 7 (82722108124927) true).map Grid.toRows)
def box27686_1_gram615_right : Option (Grid 12) := box27686_1_gram615_rightRows.map Grid.ofRows
theorem box27686_1_gram615_right_eq : splitChild? row27686Orientation.signs box27686_1_gram615_run0 0 0 3 7 (82722108124927) true = box27686_1_gram615_right := by decide +kernel

theorem box27686_1_gram673_run : box27686_1_gram613_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram613_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram613_right

def box27686_1_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram613_right 0 0 1 10 (156654255211450) false).map Grid.toRows)
def box27686_1_gram673_left : Option (Grid 12) := box27686_1_gram673_leftRows.map Grid.ofRows
theorem box27686_1_gram673_left_eq : splitChild? row27686Orientation.signs box27686_1_gram613_right 0 0 1 10 (156654255211450) false = box27686_1_gram673_left := by decide +kernel

def box27686_1_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram613_right 0 0 1 10 (156654255211450) true).map Grid.toRows)
def box27686_1_gram673_right : Option (Grid 12) := box27686_1_gram673_rightRows.map Grid.ofRows
theorem box27686_1_gram673_right_eq : splitChild? row27686Orientation.signs box27686_1_gram613_right 0 0 1 10 (156654255211450) true = box27686_1_gram673_right := by decide +kernel

theorem box27686_1_gram674_run : box27686_1_gram673_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram673_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram673_left

def box27686_1_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram673_left 0 0 3 7 (82722108124927) false).map Grid.toRows)
def box27686_1_gram674_left : Option (Grid 12) := box27686_1_gram674_leftRows.map Grid.ofRows
theorem box27686_1_gram674_left_eq : splitChild? row27686Orientation.signs box27686_1_gram673_left 0 0 3 7 (82722108124927) false = box27686_1_gram674_left := by decide +kernel

def box27686_1_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram673_left 0 0 3 7 (82722108124927) true).map Grid.toRows)
def box27686_1_gram674_right : Option (Grid 12) := box27686_1_gram674_rightRows.map Grid.ofRows
theorem box27686_1_gram674_right_eq : splitChild? row27686Orientation.signs box27686_1_gram673_left 0 0 3 7 (82722108124927) true = box27686_1_gram674_right := by decide +kernel

def box27686_1_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram674_left.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_1_gram675_run0 : Option (Grid 12) := box27686_1_gram675_run0Rows.map Grid.ofRows
theorem box27686_1_gram675_run0_eq : (box27686_1_gram674_left.bind (run row27686Orientation.signs 1 0x2130)) = box27686_1_gram675_run0 := by decide +kernel

theorem box27686_1_gram675_run : box27686_1_gram674_left.bind (run row27686Orientation.signs 1 0x2130) = box27686_1_gram675_run0 :=
  box27686_1_gram675_run0_eq

def box27686_1_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram675_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
def box27686_1_gram675_left : Option (Grid 12) := box27686_1_gram675_leftRows.map Grid.ofRows
theorem box27686_1_gram675_left_eq : splitChild? row27686Orientation.signs box27686_1_gram675_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram675_left := by decide +kernel

def box27686_1_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram675_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
def box27686_1_gram675_right : Option (Grid 12) := box27686_1_gram675_rightRows.map Grid.ofRows
theorem box27686_1_gram675_right_eq : splitChild? row27686Orientation.signs box27686_1_gram675_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram675_right := by decide +kernel

theorem box27686_1_gram736_run : box27686_1_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram238_right

def box27686_1_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram238_right 0 0 1 10 (109151191377454) false).map Grid.toRows)
def box27686_1_gram736_left : Option (Grid 12) := box27686_1_gram736_leftRows.map Grid.ofRows
theorem box27686_1_gram736_left_eq : splitChild? row27686Orientation.signs box27686_1_gram238_right 0 0 1 10 (109151191377454) false = box27686_1_gram736_left := by decide +kernel

def box27686_1_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram238_right 0 0 1 10 (109151191377454) true).map Grid.toRows)
def box27686_1_gram736_right : Option (Grid 12) := box27686_1_gram736_rightRows.map Grid.ofRows
theorem box27686_1_gram736_right_eq : splitChild? row27686Orientation.signs box27686_1_gram238_right 0 0 1 10 (109151191377454) true = box27686_1_gram736_right := by decide +kernel

theorem box27686_1_gram737_run : box27686_1_gram736_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram736_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram736_left

def box27686_1_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram736_left 0 0 1 7 (-90748299523320) false).map Grid.toRows)
def box27686_1_gram737_left : Option (Grid 12) := box27686_1_gram737_leftRows.map Grid.ofRows
theorem box27686_1_gram737_left_eq : splitChild? row27686Orientation.signs box27686_1_gram736_left 0 0 1 7 (-90748299523320) false = box27686_1_gram737_left := by decide +kernel

def box27686_1_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram736_left 0 0 1 7 (-90748299523320) true).map Grid.toRows)
def box27686_1_gram737_right : Option (Grid 12) := box27686_1_gram737_rightRows.map Grid.ofRows
theorem box27686_1_gram737_right_eq : splitChild? row27686Orientation.signs box27686_1_gram736_left 0 0 1 7 (-90748299523320) true = box27686_1_gram737_right := by decide +kernel

theorem box27686_1_gram739_run : box27686_1_gram737_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram737_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram737_right

def box27686_1_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram737_right 0 0 3 7 (155583234677238) false).map Grid.toRows)
def box27686_1_gram739_left : Option (Grid 12) := box27686_1_gram739_leftRows.map Grid.ofRows
theorem box27686_1_gram739_left_eq : splitChild? row27686Orientation.signs box27686_1_gram737_right 0 0 3 7 (155583234677238) false = box27686_1_gram739_left := by decide +kernel

def box27686_1_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram737_right 0 0 3 7 (155583234677238) true).map Grid.toRows)
def box27686_1_gram739_right : Option (Grid 12) := box27686_1_gram739_rightRows.map Grid.ofRows
theorem box27686_1_gram739_right_eq : splitChild? row27686Orientation.signs box27686_1_gram737_right 0 0 3 7 (155583234677238) true = box27686_1_gram739_right := by decide +kernel

theorem box27686_1_gram740_run : box27686_1_gram739_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram739_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram739_left

def box27686_1_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram739_left 0 0 1 10 (61648127543458) false).map Grid.toRows)
def box27686_1_gram740_left : Option (Grid 12) := box27686_1_gram740_leftRows.map Grid.ofRows
theorem box27686_1_gram740_left_eq : splitChild? row27686Orientation.signs box27686_1_gram739_left 0 0 1 10 (61648127543458) false = box27686_1_gram740_left := by decide +kernel

def box27686_1_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram739_left 0 0 1 10 (61648127543458) true).map Grid.toRows)
def box27686_1_gram740_right : Option (Grid 12) := box27686_1_gram740_rightRows.map Grid.ofRows
theorem box27686_1_gram740_right_eq : splitChild? row27686Orientation.signs box27686_1_gram739_left 0 0 1 10 (61648127543458) true = box27686_1_gram740_right := by decide +kernel

theorem box27686_1_gram750_run : box27686_1_gram740_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram740_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram740_right

def box27686_1_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram740_right 0 0 1 7 (-52446681616391) false).map Grid.toRows)
def box27686_1_gram750_left : Option (Grid 12) := box27686_1_gram750_leftRows.map Grid.ofRows
theorem box27686_1_gram750_left_eq : splitChild? row27686Orientation.signs box27686_1_gram740_right 0 0 1 7 (-52446681616391) false = box27686_1_gram750_left := by decide +kernel

def box27686_1_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram740_right 0 0 1 7 (-52446681616391) true).map Grid.toRows)
def box27686_1_gram750_right : Option (Grid 12) := box27686_1_gram750_rightRows.map Grid.ofRows
theorem box27686_1_gram750_right_eq : splitChild? row27686Orientation.signs box27686_1_gram740_right 0 0 1 7 (-52446681616391) true = box27686_1_gram750_right := by decide +kernel

def box27686_1_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram750_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_1_gram756_run0 : Option (Grid 12) := box27686_1_gram756_run0Rows.map Grid.ofRows
theorem box27686_1_gram756_run0_eq : (box27686_1_gram750_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_1_gram756_run0 := by decide +kernel

theorem box27686_1_gram756_run : box27686_1_gram750_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_1_gram756_run0 :=
  box27686_1_gram756_run0_eq

def box27686_1_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram756_run0 0 0 3 7 (131296192493134) false).map Grid.toRows)
def box27686_1_gram756_left : Option (Grid 12) := box27686_1_gram756_leftRows.map Grid.ofRows
theorem box27686_1_gram756_left_eq : splitChild? row27686Orientation.signs box27686_1_gram756_run0 0 0 3 7 (131296192493134) false = box27686_1_gram756_left := by decide +kernel

def box27686_1_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram756_run0 0 0 3 7 (131296192493134) true).map Grid.toRows)
def box27686_1_gram756_right : Option (Grid 12) := box27686_1_gram756_rightRows.map Grid.ofRows
theorem box27686_1_gram756_right_eq : splitChild? row27686Orientation.signs box27686_1_gram756_run0 0 0 3 7 (131296192493134) true = box27686_1_gram756_right := by decide +kernel

def box27686_1_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram756_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_1_gram757_run0 : Option (Grid 12) := box27686_1_gram757_run0Rows.map Grid.ofRows
theorem box27686_1_gram757_run0_eq : (box27686_1_gram756_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_1_gram757_run0 := by decide +kernel

theorem box27686_1_gram757_run : box27686_1_gram756_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_1_gram757_run0 :=
  box27686_1_gram757_run0_eq

def box27686_1_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram757_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
def box27686_1_gram757_left : Option (Grid 12) := box27686_1_gram757_leftRows.map Grid.ofRows
theorem box27686_1_gram757_left_eq : splitChild? row27686Orientation.signs box27686_1_gram757_run0 0 0 1 10 (85399659460456) false = box27686_1_gram757_left := by decide +kernel

def box27686_1_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram757_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
def box27686_1_gram757_right : Option (Grid 12) := box27686_1_gram757_rightRows.map Grid.ofRows
theorem box27686_1_gram757_right_eq : splitChild? row27686Orientation.signs box27686_1_gram757_run0 0 0 1 10 (85399659460456) true = box27686_1_gram757_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
