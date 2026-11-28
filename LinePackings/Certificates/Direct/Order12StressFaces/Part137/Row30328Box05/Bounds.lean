module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (204711472905845, 204896190859312)))).map Grid.toRows)
def box30328_5_start : Option (Grid 12) := box30328_5_startRows.map Grid.ofRows
theorem box30328_5_start_eq : (some (angleStart row30328Pattern row30328Cuts (204711472905845, 204896190859312))) = box30328_5_start := by decide +kernel

def box30328_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_5_gram0_run0 : Option (Grid 12) := box30328_5_gram0_run0Rows.map Grid.ofRows
theorem box30328_5_gram0_run0_eq : (box30328_5_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_5_gram0_run0 := by decide +kernel

theorem box30328_5_gram0_run : box30328_5_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_5_gram0_run0 :=
  box30328_5_gram0_run0_eq

def box30328_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram0_run0 0 0 0 5 (110593422978630) false).map Grid.toRows)
def box30328_5_gram0_left : Option (Grid 12) := box30328_5_gram0_leftRows.map Grid.ofRows
theorem box30328_5_gram0_left_eq : splitChild? row30328Orientation.signs box30328_5_gram0_run0 0 0 0 5 (110593422978630) false = box30328_5_gram0_left := by decide +kernel

def box30328_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram0_run0 0 0 0 5 (110593422978630) true).map Grid.toRows)
def box30328_5_gram0_right : Option (Grid 12) := box30328_5_gram0_rightRows.map Grid.ofRows
theorem box30328_5_gram0_right_eq : splitChild? row30328Orientation.signs box30328_5_gram0_run0 0 0 0 5 (110593422978630) true = box30328_5_gram0_right := by decide +kernel

def box30328_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
def box30328_5_gram1_run0 : Option (Grid 12) := box30328_5_gram1_run0Rows.map Grid.ofRows
theorem box30328_5_gram1_run0_eq : (box30328_5_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_5_gram1_run0 := by decide +kernel

theorem box30328_5_gram1_run : box30328_5_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_5_gram1_run0 :=
  box30328_5_gram1_run0_eq

def box30328_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram1_run0 0 0 0 7 (110593422978630) false).map Grid.toRows)
def box30328_5_gram1_left : Option (Grid 12) := box30328_5_gram1_leftRows.map Grid.ofRows
theorem box30328_5_gram1_left_eq : splitChild? row30328Orientation.signs box30328_5_gram1_run0 0 0 0 7 (110593422978630) false = box30328_5_gram1_left := by decide +kernel

def box30328_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram1_run0 0 0 0 7 (110593422978630) true).map Grid.toRows)
def box30328_5_gram1_right : Option (Grid 12) := box30328_5_gram1_rightRows.map Grid.ofRows
theorem box30328_5_gram1_right_eq : splitChild? row30328Orientation.signs box30328_5_gram1_run0 0 0 0 7 (110593422978630) true = box30328_5_gram1_right := by decide +kernel

theorem box30328_5_gram76_run : box30328_5_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram0_right

def box30328_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram0_right 0 0 0 7 (110593422978630) false).map Grid.toRows)
def box30328_5_gram76_left : Option (Grid 12) := box30328_5_gram76_leftRows.map Grid.ofRows
theorem box30328_5_gram76_left_eq : splitChild? row30328Orientation.signs box30328_5_gram0_right 0 0 0 7 (110593422978630) false = box30328_5_gram76_left := by decide +kernel

def box30328_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram0_right 0 0 0 7 (110593422978630) true).map Grid.toRows)
def box30328_5_gram76_right : Option (Grid 12) := box30328_5_gram76_rightRows.map Grid.ofRows
theorem box30328_5_gram76_right_eq : splitChild? row30328Orientation.signs box30328_5_gram0_right 0 0 0 7 (110593422978630) true = box30328_5_gram76_right := by decide +kernel

theorem box30328_5_gram77_run : box30328_5_gram76_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram76_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram76_left

def box30328_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram76_left 0 0 5 7 (-113907143854859) false).map Grid.toRows)
def box30328_5_gram77_left : Option (Grid 12) := box30328_5_gram77_leftRows.map Grid.ofRows
theorem box30328_5_gram77_left_eq : splitChild? row30328Orientation.signs box30328_5_gram76_left 0 0 5 7 (-113907143854859) false = box30328_5_gram77_left := by decide +kernel

def box30328_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram76_left 0 0 5 7 (-113907143854859) true).map Grid.toRows)
def box30328_5_gram77_right : Option (Grid 12) := box30328_5_gram77_rightRows.map Grid.ofRows
theorem box30328_5_gram77_right_eq : splitChild? row30328Orientation.signs box30328_5_gram76_left 0 0 5 7 (-113907143854859) true = box30328_5_gram77_right := by decide +kernel

theorem box30328_5_gram78_run : box30328_5_gram77_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram77_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram77_left

def box30328_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram77_left 0 0 0 5 (157744806918971) false).map Grid.toRows)
def box30328_5_gram78_left : Option (Grid 12) := box30328_5_gram78_leftRows.map Grid.ofRows
theorem box30328_5_gram78_left_eq : splitChild? row30328Orientation.signs box30328_5_gram77_left 0 0 0 5 (157744806918971) false = box30328_5_gram78_left := by decide +kernel

def box30328_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram77_left 0 0 0 5 (157744806918971) true).map Grid.toRows)
def box30328_5_gram78_right : Option (Grid 12) := box30328_5_gram78_rightRows.map Grid.ofRows
theorem box30328_5_gram78_right_eq : splitChild? row30328Orientation.signs box30328_5_gram77_left 0 0 0 5 (157744806918971) true = box30328_5_gram78_right := by decide +kernel

def box30328_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram78_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_5_gram79_run0 : Option (Grid 12) := box30328_5_gram79_run0Rows.map Grid.ofRows
theorem box30328_5_gram79_run0_eq : (box30328_5_gram78_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_5_gram79_run0 := by decide +kernel

theorem box30328_5_gram79_run : box30328_5_gram78_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_5_gram79_run0 :=
  box30328_5_gram79_run0_eq

def box30328_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_run0 0 0 0 7 (63442039038289) false).map Grid.toRows)
def box30328_5_gram79_left : Option (Grid 12) := box30328_5_gram79_leftRows.map Grid.ofRows
theorem box30328_5_gram79_left_eq : splitChild? row30328Orientation.signs box30328_5_gram79_run0 0 0 0 7 (63442039038289) false = box30328_5_gram79_left := by decide +kernel

def box30328_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_run0 0 0 0 7 (63442039038289) true).map Grid.toRows)
def box30328_5_gram79_right : Option (Grid 12) := box30328_5_gram79_rightRows.map Grid.ofRows
theorem box30328_5_gram79_right_eq : splitChild? row30328Orientation.signs box30328_5_gram79_run0 0 0 0 7 (63442039038289) true = box30328_5_gram79_right := by decide +kernel

theorem box30328_5_gram85_run : box30328_5_gram79_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram79_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram79_right

def box30328_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_right 0 0 5 7 (-159401667357086) false).map Grid.toRows)
def box30328_5_gram85_left : Option (Grid 12) := box30328_5_gram85_leftRows.map Grid.ofRows
theorem box30328_5_gram85_left_eq : splitChild? row30328Orientation.signs box30328_5_gram79_right 0 0 5 7 (-159401667357086) false = box30328_5_gram85_left := by decide +kernel

def box30328_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_right 0 0 5 7 (-159401667357086) true).map Grid.toRows)
def box30328_5_gram85_right : Option (Grid 12) := box30328_5_gram85_rightRows.map Grid.ofRows
theorem box30328_5_gram85_right_eq : splitChild? row30328Orientation.signs box30328_5_gram79_right 0 0 5 7 (-159401667357086) true = box30328_5_gram85_right := by decide +kernel

def box30328_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram78_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_5_gram126_run0 : Option (Grid 12) := box30328_5_gram126_run0Rows.map Grid.ofRows
theorem box30328_5_gram126_run0_eq : (box30328_5_gram78_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_5_gram126_run0 := by decide +kernel

theorem box30328_5_gram126_run : box30328_5_gram78_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_5_gram126_run0 :=
  box30328_5_gram126_run0_eq

def box30328_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram126_run0 0 0 0 7 (63442039038289) false).map Grid.toRows)
def box30328_5_gram126_left : Option (Grid 12) := box30328_5_gram126_leftRows.map Grid.ofRows
theorem box30328_5_gram126_left_eq : splitChild? row30328Orientation.signs box30328_5_gram126_run0 0 0 0 7 (63442039038289) false = box30328_5_gram126_left := by decide +kernel

def box30328_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram126_run0 0 0 0 7 (63442039038289) true).map Grid.toRows)
def box30328_5_gram126_right : Option (Grid 12) := box30328_5_gram126_rightRows.map Grid.ofRows
theorem box30328_5_gram126_right_eq : splitChild? row30328Orientation.signs box30328_5_gram126_run0 0 0 0 7 (63442039038289) true = box30328_5_gram126_right := by decide +kernel

def box30328_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram126_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_5_gram148_run0 : Option (Grid 12) := box30328_5_gram148_run0Rows.map Grid.ofRows
theorem box30328_5_gram148_run0_eq : (box30328_5_gram126_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_5_gram148_run0 := by decide +kernel

theorem box30328_5_gram148_run : box30328_5_gram126_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_5_gram148_run0 :=
  box30328_5_gram148_run0_eq

def box30328_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_run0 0 0 5 7 (-159401667357086) false).map Grid.toRows)
def box30328_5_gram148_left : Option (Grid 12) := box30328_5_gram148_leftRows.map Grid.ofRows
theorem box30328_5_gram148_left_eq : splitChild? row30328Orientation.signs box30328_5_gram148_run0 0 0 5 7 (-159401667357086) false = box30328_5_gram148_left := by decide +kernel

def box30328_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_run0 0 0 5 7 (-159401667357086) true).map Grid.toRows)
def box30328_5_gram148_right : Option (Grid 12) := box30328_5_gram148_rightRows.map Grid.ofRows
theorem box30328_5_gram148_right_eq : splitChild? row30328Orientation.signs box30328_5_gram148_run0 0 0 5 7 (-159401667357086) true = box30328_5_gram148_right := by decide +kernel

theorem box30328_5_gram168_run : box30328_5_gram148_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram148_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram148_right

def box30328_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_right 0 0 0 5 (181320498889141) false).map Grid.toRows)
def box30328_5_gram168_left : Option (Grid 12) := box30328_5_gram168_leftRows.map Grid.ofRows
theorem box30328_5_gram168_left_eq : splitChild? row30328Orientation.signs box30328_5_gram148_right 0 0 0 5 (181320498889141) false = box30328_5_gram168_left := by decide +kernel

def box30328_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_right 0 0 0 5 (181320498889141) true).map Grid.toRows)
def box30328_5_gram168_right : Option (Grid 12) := box30328_5_gram168_rightRows.map Grid.ofRows
theorem box30328_5_gram168_right_eq : splitChild? row30328Orientation.signs box30328_5_gram148_right 0 0 0 5 (181320498889141) true = box30328_5_gram168_right := by decide +kernel

def box30328_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram76_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_5_gram210_run0 : Option (Grid 12) := box30328_5_gram210_run0Rows.map Grid.ofRows
theorem box30328_5_gram210_run0_eq : (box30328_5_gram76_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_5_gram210_run0 := by decide +kernel

theorem box30328_5_gram210_run : box30328_5_gram76_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_5_gram210_run0 :=
  box30328_5_gram210_run0_eq

def box30328_5_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram210_run0 0 0 5 7 (-113907143854859) false).map Grid.toRows)
def box30328_5_gram210_left : Option (Grid 12) := box30328_5_gram210_leftRows.map Grid.ofRows
theorem box30328_5_gram210_left_eq : splitChild? row30328Orientation.signs box30328_5_gram210_run0 0 0 5 7 (-113907143854859) false = box30328_5_gram210_left := by decide +kernel

def box30328_5_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram210_run0 0 0 5 7 (-113907143854859) true).map Grid.toRows)
def box30328_5_gram210_right : Option (Grid 12) := box30328_5_gram210_rightRows.map Grid.ofRows
theorem box30328_5_gram210_right_eq : splitChild? row30328Orientation.signs box30328_5_gram210_run0 0 0 5 7 (-113907143854859) true = box30328_5_gram210_right := by decide +kernel

def box30328_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram210_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_5_gram211_run0 : Option (Grid 12) := box30328_5_gram211_run0Rows.map Grid.ofRows
theorem box30328_5_gram211_run0_eq : (box30328_5_gram210_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_5_gram211_run0 := by decide +kernel

theorem box30328_5_gram211_run : box30328_5_gram210_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_5_gram211_run0 :=
  box30328_5_gram211_run0_eq

def box30328_5_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram211_run0 0 0 0 5 (157744806918971) false).map Grid.toRows)
def box30328_5_gram211_left : Option (Grid 12) := box30328_5_gram211_leftRows.map Grid.ofRows
theorem box30328_5_gram211_left_eq : splitChild? row30328Orientation.signs box30328_5_gram211_run0 0 0 0 5 (157744806918971) false = box30328_5_gram211_left := by decide +kernel

def box30328_5_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram211_run0 0 0 0 5 (157744806918971) true).map Grid.toRows)
def box30328_5_gram211_right : Option (Grid 12) := box30328_5_gram211_rightRows.map Grid.ofRows
theorem box30328_5_gram211_right_eq : splitChild? row30328Orientation.signs box30328_5_gram211_run0 0 0 0 5 (157744806918971) true = box30328_5_gram211_right := by decide +kernel

theorem box30328_5_gram212_run : box30328_5_gram211_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram211_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram211_left

def box30328_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram211_left 0 0 0 7 (157744806918971) false).map Grid.toRows)
def box30328_5_gram212_left : Option (Grid 12) := box30328_5_gram212_leftRows.map Grid.ofRows
theorem box30328_5_gram212_left_eq : splitChild? row30328Orientation.signs box30328_5_gram211_left 0 0 0 7 (157744806918971) false = box30328_5_gram212_left := by decide +kernel

def box30328_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram211_left 0 0 0 7 (157744806918971) true).map Grid.toRows)
def box30328_5_gram212_right : Option (Grid 12) := box30328_5_gram212_rightRows.map Grid.ofRows
theorem box30328_5_gram212_right_eq : splitChild? row30328Orientation.signs box30328_5_gram211_left 0 0 0 7 (157744806918971) true = box30328_5_gram212_right := by decide +kernel

def box30328_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram212_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_5_gram213_run0 : Option (Grid 12) := box30328_5_gram213_run0Rows.map Grid.ofRows
theorem box30328_5_gram213_run0_eq : (box30328_5_gram212_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_5_gram213_run0 := by decide +kernel

theorem box30328_5_gram213_run : box30328_5_gram212_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_5_gram213_run0 :=
  box30328_5_gram213_run0_eq

def box30328_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram213_run0 0 0 5 7 (-159401667357086) false).map Grid.toRows)
def box30328_5_gram213_left : Option (Grid 12) := box30328_5_gram213_leftRows.map Grid.ofRows
theorem box30328_5_gram213_left_eq : splitChild? row30328Orientation.signs box30328_5_gram213_run0 0 0 5 7 (-159401667357086) false = box30328_5_gram213_left := by decide +kernel

def box30328_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram213_run0 0 0 5 7 (-159401667357086) true).map Grid.toRows)
def box30328_5_gram213_right : Option (Grid 12) := box30328_5_gram213_rightRows.map Grid.ofRows
theorem box30328_5_gram213_right_eq : splitChild? row30328Orientation.signs box30328_5_gram213_run0 0 0 5 7 (-159401667357086) true = box30328_5_gram213_right := by decide +kernel

def box30328_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram213_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_5_gram229_run0 : Option (Grid 12) := box30328_5_gram229_run0Rows.map Grid.ofRows
theorem box30328_5_gram229_run0_eq : (box30328_5_gram213_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_5_gram229_run0 := by decide +kernel

theorem box30328_5_gram229_run : box30328_5_gram213_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_5_gram229_run0 :=
  box30328_5_gram229_run0_eq

def box30328_5_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram229_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
def box30328_5_gram229_left : Option (Grid 12) := box30328_5_gram229_leftRows.map Grid.ofRows
theorem box30328_5_gram229_left_eq : splitChild? row30328Orientation.signs box30328_5_gram229_run0 0 0 0 5 (134169114948800) false = box30328_5_gram229_left := by decide +kernel

def box30328_5_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram229_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
def box30328_5_gram229_right : Option (Grid 12) := box30328_5_gram229_rightRows.map Grid.ofRows
theorem box30328_5_gram229_right_eq : splitChild? row30328Orientation.signs box30328_5_gram229_run0 0 0 0 5 (134169114948800) true = box30328_5_gram229_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
