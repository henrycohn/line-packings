module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (203787883138514, 203972601091980)))).map Grid.toRows)
def box30328_0_start : Option (Grid 12) := box30328_0_startRows.map Grid.ofRows
theorem box30328_0_start_eq : (some (angleStart row30328Pattern row30328Cuts (203787883138514, 203972601091980))) = box30328_0_start := by decide +kernel

def box30328_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_0_gram0_run0 : Option (Grid 12) := box30328_0_gram0_run0Rows.map Grid.ofRows
theorem box30328_0_gram0_run0_eq : (box30328_0_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_0_gram0_run0 := by decide +kernel

theorem box30328_0_gram0_run : box30328_0_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_0_gram0_run0 :=
  box30328_0_gram0_run0_eq

def box30328_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram0_run0 0 0 0 5 (108791239582945) false).map Grid.toRows)
def box30328_0_gram0_left : Option (Grid 12) := box30328_0_gram0_leftRows.map Grid.ofRows
theorem box30328_0_gram0_left_eq : splitChild? row30328Orientation.signs box30328_0_gram0_run0 0 0 0 5 (108791239582945) false = box30328_0_gram0_left := by decide +kernel

def box30328_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram0_run0 0 0 0 5 (108791239582945) true).map Grid.toRows)
def box30328_0_gram0_right : Option (Grid 12) := box30328_0_gram0_rightRows.map Grid.ofRows
theorem box30328_0_gram0_right_eq : splitChild? row30328Orientation.signs box30328_0_gram0_run0 0 0 0 5 (108791239582945) true = box30328_0_gram0_right := by decide +kernel

def box30328_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150))).map Grid.toRows)
def box30328_0_gram1_run0 : Option (Grid 12) := box30328_0_gram1_run0Rows.map Grid.ofRows
theorem box30328_0_gram1_run0_eq : (box30328_0_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150)) = box30328_0_gram1_run0 := by decide +kernel

theorem box30328_0_gram1_run : box30328_0_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150) = box30328_0_gram1_run0 :=
  box30328_0_gram1_run0_eq

def box30328_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram1_run0 0 0 0 7 (108791239582945) false).map Grid.toRows)
def box30328_0_gram1_left : Option (Grid 12) := box30328_0_gram1_leftRows.map Grid.ofRows
theorem box30328_0_gram1_left_eq : splitChild? row30328Orientation.signs box30328_0_gram1_run0 0 0 0 7 (108791239582945) false = box30328_0_gram1_left := by decide +kernel

def box30328_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram1_run0 0 0 0 7 (108791239582945) true).map Grid.toRows)
def box30328_0_gram1_right : Option (Grid 12) := box30328_0_gram1_rightRows.map Grid.ofRows
theorem box30328_0_gram1_right_eq : splitChild? row30328Orientation.signs box30328_0_gram1_run0 0 0 0 7 (108791239582945) true = box30328_0_gram1_right := by decide +kernel

def box30328_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_0_gram78_run0 : Option (Grid 12) := box30328_0_gram78_run0Rows.map Grid.ofRows
theorem box30328_0_gram78_run0_eq : (box30328_0_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_0_gram78_run0 := by decide +kernel

theorem box30328_0_gram78_run : box30328_0_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_0_gram78_run0 :=
  box30328_0_gram78_run0_eq

def box30328_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram78_run0 0 0 0 7 (108791239582945) false).map Grid.toRows)
def box30328_0_gram78_left : Option (Grid 12) := box30328_0_gram78_leftRows.map Grid.ofRows
theorem box30328_0_gram78_left_eq : splitChild? row30328Orientation.signs box30328_0_gram78_run0 0 0 0 7 (108791239582945) false = box30328_0_gram78_left := by decide +kernel

def box30328_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram78_run0 0 0 0 7 (108791239582945) true).map Grid.toRows)
def box30328_0_gram78_right : Option (Grid 12) := box30328_0_gram78_rightRows.map Grid.ofRows
theorem box30328_0_gram78_right_eq : splitChild? row30328Orientation.signs box30328_0_gram78_run0 0 0 0 7 (108791239582945) true = box30328_0_gram78_right := by decide +kernel

theorem box30328_0_gram79_run : box30328_0_gram78_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram78_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram78_left

def box30328_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram78_left 0 0 5 7 (-111228342855733) false).map Grid.toRows)
def box30328_0_gram79_left : Option (Grid 12) := box30328_0_gram79_leftRows.map Grid.ofRows
theorem box30328_0_gram79_left_eq : splitChild? row30328Orientation.signs box30328_0_gram78_left 0 0 5 7 (-111228342855733) false = box30328_0_gram79_left := by decide +kernel

def box30328_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram78_left 0 0 5 7 (-111228342855733) true).map Grid.toRows)
def box30328_0_gram79_right : Option (Grid 12) := box30328_0_gram79_rightRows.map Grid.ofRows
theorem box30328_0_gram79_right_eq : splitChild? row30328Orientation.signs box30328_0_gram78_left 0 0 5 7 (-111228342855733) true = box30328_0_gram79_right := by decide +kernel

theorem box30328_0_gram80_run : box30328_0_gram79_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram79_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram79_left

def box30328_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram79_left 0 0 0 5 (156381920337462) false).map Grid.toRows)
def box30328_0_gram80_left : Option (Grid 12) := box30328_0_gram80_leftRows.map Grid.ofRows
theorem box30328_0_gram80_left_eq : splitChild? row30328Orientation.signs box30328_0_gram79_left 0 0 0 5 (156381920337462) false = box30328_0_gram80_left := by decide +kernel

def box30328_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram79_left 0 0 0 5 (156381920337462) true).map Grid.toRows)
def box30328_0_gram80_right : Option (Grid 12) := box30328_0_gram80_rightRows.map Grid.ofRows
theorem box30328_0_gram80_right_eq : splitChild? row30328Orientation.signs box30328_0_gram79_left 0 0 0 5 (156381920337462) true = box30328_0_gram80_right := by decide +kernel

def box30328_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram80_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_0_gram81_run0 : Option (Grid 12) := box30328_0_gram81_run0Rows.map Grid.ofRows
theorem box30328_0_gram81_run0_eq : (box30328_0_gram80_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_0_gram81_run0 := by decide +kernel

theorem box30328_0_gram81_run : box30328_0_gram80_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_0_gram81_run0 :=
  box30328_0_gram81_run0_eq

def box30328_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_run0 0 0 0 7 (61200558828427) false).map Grid.toRows)
def box30328_0_gram81_left : Option (Grid 12) := box30328_0_gram81_leftRows.map Grid.ofRows
theorem box30328_0_gram81_left_eq : splitChild? row30328Orientation.signs box30328_0_gram81_run0 0 0 0 7 (61200558828427) false = box30328_0_gram81_left := by decide +kernel

def box30328_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_run0 0 0 0 7 (61200558828427) true).map Grid.toRows)
def box30328_0_gram81_right : Option (Grid 12) := box30328_0_gram81_rightRows.map Grid.ofRows
theorem box30328_0_gram81_right_eq : splitChild? row30328Orientation.signs box30328_0_gram81_run0 0 0 0 7 (61200558828427) true = box30328_0_gram81_right := by decide +kernel

theorem box30328_0_gram87_run : box30328_0_gram81_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram81_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram81_right

def box30328_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_right 0 0 5 7 (-157600471973857) false).map Grid.toRows)
def box30328_0_gram87_left : Option (Grid 12) := box30328_0_gram87_leftRows.map Grid.ofRows
theorem box30328_0_gram87_left_eq : splitChild? row30328Orientation.signs box30328_0_gram81_right 0 0 5 7 (-157600471973857) false = box30328_0_gram87_left := by decide +kernel

def box30328_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_right 0 0 5 7 (-157600471973857) true).map Grid.toRows)
def box30328_0_gram87_right : Option (Grid 12) := box30328_0_gram87_rightRows.map Grid.ofRows
theorem box30328_0_gram87_right_eq : splitChild? row30328Orientation.signs box30328_0_gram81_right 0 0 5 7 (-157600471973857) true = box30328_0_gram87_right := by decide +kernel

theorem box30328_0_gram116_run : box30328_0_gram80_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram80_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram80_right

def box30328_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram80_right 0 0 0 7 (61200558828427) false).map Grid.toRows)
def box30328_0_gram116_left : Option (Grid 12) := box30328_0_gram116_leftRows.map Grid.ofRows
theorem box30328_0_gram116_left_eq : splitChild? row30328Orientation.signs box30328_0_gram80_right 0 0 0 7 (61200558828427) false = box30328_0_gram116_left := by decide +kernel

def box30328_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram80_right 0 0 0 7 (61200558828427) true).map Grid.toRows)
def box30328_0_gram116_right : Option (Grid 12) := box30328_0_gram116_rightRows.map Grid.ofRows
theorem box30328_0_gram116_right_eq : splitChild? row30328Orientation.signs box30328_0_gram80_right 0 0 0 7 (61200558828427) true = box30328_0_gram116_right := by decide +kernel

def box30328_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram116_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_0_gram132_run0 : Option (Grid 12) := box30328_0_gram132_run0Rows.map Grid.ofRows
theorem box30328_0_gram132_run0_eq : (box30328_0_gram116_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_0_gram132_run0 := by decide +kernel

theorem box30328_0_gram132_run : box30328_0_gram116_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_0_gram132_run0 :=
  box30328_0_gram132_run0_eq

def box30328_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram132_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
def box30328_0_gram132_left : Option (Grid 12) := box30328_0_gram132_leftRows.map Grid.ofRows
theorem box30328_0_gram132_left_eq : splitChild? row30328Orientation.signs box30328_0_gram132_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram132_left := by decide +kernel

def box30328_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram132_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
def box30328_0_gram132_right : Option (Grid 12) := box30328_0_gram132_rightRows.map Grid.ofRows
theorem box30328_0_gram132_right_eq : splitChild? row30328Orientation.signs box30328_0_gram132_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram132_right := by decide +kernel

def box30328_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_0_gram178_run0 : Option (Grid 12) := box30328_0_gram178_run0Rows.map Grid.ofRows
theorem box30328_0_gram178_run0_eq : (box30328_0_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_0_gram178_run0 := by decide +kernel

theorem box30328_0_gram178_run : box30328_0_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_0_gram178_run0 :=
  box30328_0_gram178_run0_eq

def box30328_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram178_run0 0 0 5 7 (-111228342855733) false).map Grid.toRows)
def box30328_0_gram178_left : Option (Grid 12) := box30328_0_gram178_leftRows.map Grid.ofRows
theorem box30328_0_gram178_left_eq : splitChild? row30328Orientation.signs box30328_0_gram178_run0 0 0 5 7 (-111228342855733) false = box30328_0_gram178_left := by decide +kernel

def box30328_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram178_run0 0 0 5 7 (-111228342855733) true).map Grid.toRows)
def box30328_0_gram178_right : Option (Grid 12) := box30328_0_gram178_rightRows.map Grid.ofRows
theorem box30328_0_gram178_right_eq : splitChild? row30328Orientation.signs box30328_0_gram178_run0 0 0 5 7 (-111228342855733) true = box30328_0_gram178_right := by decide +kernel

theorem box30328_0_gram179_run : box30328_0_gram178_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram178_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram178_left

def box30328_0_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram178_left 0 0 0 5 (156381920337462) false).map Grid.toRows)
def box30328_0_gram179_left : Option (Grid 12) := box30328_0_gram179_leftRows.map Grid.ofRows
theorem box30328_0_gram179_left_eq : splitChild? row30328Orientation.signs box30328_0_gram178_left 0 0 0 5 (156381920337462) false = box30328_0_gram179_left := by decide +kernel

def box30328_0_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram178_left 0 0 0 5 (156381920337462) true).map Grid.toRows)
def box30328_0_gram179_right : Option (Grid 12) := box30328_0_gram179_rightRows.map Grid.ofRows
theorem box30328_0_gram179_right_eq : splitChild? row30328Orientation.signs box30328_0_gram178_left 0 0 0 5 (156381920337462) true = box30328_0_gram179_right := by decide +kernel

theorem box30328_0_gram180_run : box30328_0_gram179_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram179_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram179_left

def box30328_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram179_left 0 0 0 7 (156381920337462) false).map Grid.toRows)
def box30328_0_gram180_left : Option (Grid 12) := box30328_0_gram180_leftRows.map Grid.ofRows
theorem box30328_0_gram180_left_eq : splitChild? row30328Orientation.signs box30328_0_gram179_left 0 0 0 7 (156381920337462) false = box30328_0_gram180_left := by decide +kernel

def box30328_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram179_left 0 0 0 7 (156381920337462) true).map Grid.toRows)
def box30328_0_gram180_right : Option (Grid 12) := box30328_0_gram180_rightRows.map Grid.ofRows
theorem box30328_0_gram180_right_eq : splitChild? row30328Orientation.signs box30328_0_gram179_left 0 0 0 7 (156381920337462) true = box30328_0_gram180_right := by decide +kernel

def box30328_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram180_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_0_gram181_run0 : Option (Grid 12) := box30328_0_gram181_run0Rows.map Grid.ofRows
theorem box30328_0_gram181_run0_eq : (box30328_0_gram180_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_0_gram181_run0 := by decide +kernel

theorem box30328_0_gram181_run : box30328_0_gram180_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_0_gram181_run0 :=
  box30328_0_gram181_run0_eq

def box30328_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram181_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
def box30328_0_gram181_left : Option (Grid 12) := box30328_0_gram181_leftRows.map Grid.ofRows
theorem box30328_0_gram181_left_eq : splitChild? row30328Orientation.signs box30328_0_gram181_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram181_left := by decide +kernel

def box30328_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram181_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
def box30328_0_gram181_right : Option (Grid 12) := box30328_0_gram181_rightRows.map Grid.ofRows
theorem box30328_0_gram181_right_eq : splitChild? row30328Orientation.signs box30328_0_gram181_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram181_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
