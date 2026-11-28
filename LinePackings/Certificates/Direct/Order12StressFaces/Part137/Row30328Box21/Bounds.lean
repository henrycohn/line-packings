module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_21_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (207666960161307, 207851678114774)))).map Grid.toRows)
def box30328_21_start : Option (Grid 12) := box30328_21_startRows.map Grid.ofRows
theorem box30328_21_start_eq : (some (angleStart row30328Pattern row30328Cuts (207666960161307, 207851678114774))) = box30328_21_start := by decide +kernel

def box30328_21_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_21_gram0_run0 : Option (Grid 12) := box30328_21_gram0_run0Rows.map Grid.ofRows
theorem box30328_21_gram0_run0_eq : (box30328_21_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_21_gram0_run0 := by decide +kernel

theorem box30328_21_gram0_run : box30328_21_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_21_gram0_run0 :=
  box30328_21_gram0_run0_eq

def box30328_21_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram0_run0 0 0 0 5 (116401140153567) false).map Grid.toRows)
def box30328_21_gram0_left : Option (Grid 12) := box30328_21_gram0_leftRows.map Grid.ofRows
theorem box30328_21_gram0_left_eq : splitChild? row30328Orientation.signs box30328_21_gram0_run0 0 0 0 5 (116401140153567) false = box30328_21_gram0_left := by decide +kernel

def box30328_21_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram0_run0 0 0 0 5 (116401140153567) true).map Grid.toRows)
def box30328_21_gram0_right : Option (Grid 12) := box30328_21_gram0_rightRows.map Grid.ofRows
theorem box30328_21_gram0_right_eq : splitChild? row30328Orientation.signs box30328_21_gram0_run0 0 0 0 5 (116401140153567) true = box30328_21_gram0_right := by decide +kernel

def box30328_21_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_21_gram1_run0 : Option (Grid 12) := box30328_21_gram1_run0Rows.map Grid.ofRows
theorem box30328_21_gram1_run0_eq : (box30328_21_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_21_gram1_run0 := by decide +kernel

theorem box30328_21_gram1_run : box30328_21_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_21_gram1_run0 :=
  box30328_21_gram1_run0_eq

def box30328_21_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram1_run0 0 0 0 7 (116401140153567) false).map Grid.toRows)
def box30328_21_gram1_left : Option (Grid 12) := box30328_21_gram1_leftRows.map Grid.ofRows
theorem box30328_21_gram1_left_eq : splitChild? row30328Orientation.signs box30328_21_gram1_run0 0 0 0 7 (116401140153567) false = box30328_21_gram1_left := by decide +kernel

def box30328_21_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram1_run0 0 0 0 7 (116401140153567) true).map Grid.toRows)
def box30328_21_gram1_right : Option (Grid 12) := box30328_21_gram1_rightRows.map Grid.ofRows
theorem box30328_21_gram1_right_eq : splitChild? row30328Orientation.signs box30328_21_gram1_run0 0 0 0 7 (116401140153567) true = box30328_21_gram1_right := by decide +kernel

theorem box30328_21_gram2_run : box30328_21_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram1_left

def box30328_21_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram1_left 0 0 5 7 (-123795410911621) false).map Grid.toRows)
def box30328_21_gram2_left : Option (Grid 12) := box30328_21_gram2_leftRows.map Grid.ofRows
theorem box30328_21_gram2_left_eq : splitChild? row30328Orientation.signs box30328_21_gram1_left 0 0 5 7 (-123795410911621) false = box30328_21_gram2_left := by decide +kernel

def box30328_21_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram1_left 0 0 5 7 (-123795410911621) true).map Grid.toRows)
def box30328_21_gram2_right : Option (Grid 12) := box30328_21_gram2_rightRows.map Grid.ofRows
theorem box30328_21_gram2_right_eq : splitChild? row30328Orientation.signs box30328_21_gram1_left 0 0 5 7 (-123795410911621) true = box30328_21_gram2_right := by decide +kernel

theorem box30328_21_gram3_run : box30328_21_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram2_left

def box30328_21_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram2_left 0 0 0 5 (70675871172963) false).map Grid.toRows)
def box30328_21_gram3_left : Option (Grid 12) := box30328_21_gram3_leftRows.map Grid.ofRows
theorem box30328_21_gram3_left_eq : splitChild? row30328Orientation.signs box30328_21_gram2_left 0 0 0 5 (70675871172963) false = box30328_21_gram3_left := by decide +kernel

def box30328_21_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram2_left 0 0 0 5 (70675871172963) true).map Grid.toRows)
def box30328_21_gram3_right : Option (Grid 12) := box30328_21_gram3_rightRows.map Grid.ofRows
theorem box30328_21_gram3_right_eq : splitChild? row30328Orientation.signs box30328_21_gram2_left 0 0 0 5 (70675871172963) true = box30328_21_gram3_right := by decide +kernel

def box30328_21_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_21_gram5_run0 : Option (Grid 12) := box30328_21_gram5_run0Rows.map Grid.ofRows
theorem box30328_21_gram5_run0_eq : (box30328_21_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_21_gram5_run0 := by decide +kernel

theorem box30328_21_gram5_run : box30328_21_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_21_gram5_run0 :=
  box30328_21_gram5_run0_eq

def box30328_21_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram5_run0 0 0 0 7 (70675871172963) false).map Grid.toRows)
def box30328_21_gram5_left : Option (Grid 12) := box30328_21_gram5_leftRows.map Grid.ofRows
theorem box30328_21_gram5_left_eq : splitChild? row30328Orientation.signs box30328_21_gram5_run0 0 0 0 7 (70675871172963) false = box30328_21_gram5_left := by decide +kernel

def box30328_21_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram5_run0 0 0 0 7 (70675871172963) true).map Grid.toRows)
def box30328_21_gram5_right : Option (Grid 12) := box30328_21_gram5_rightRows.map Grid.ofRows
theorem box30328_21_gram5_right_eq : splitChild? row30328Orientation.signs box30328_21_gram5_run0 0 0 0 7 (70675871172963) true = box30328_21_gram5_right := by decide +kernel

def box30328_21_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_21_gram11_run0 : Option (Grid 12) := box30328_21_gram11_run0Rows.map Grid.ofRows
theorem box30328_21_gram11_run0_eq : (box30328_21_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_21_gram11_run0 := by decide +kernel

theorem box30328_21_gram11_run : box30328_21_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_21_gram11_run0 :=
  box30328_21_gram11_run0_eq

def box30328_21_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram11_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram11_left : Option (Grid 12) := box30328_21_gram11_leftRows.map Grid.ofRows
theorem box30328_21_gram11_left_eq : splitChild? row30328Orientation.signs box30328_21_gram11_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram11_left := by decide +kernel

def box30328_21_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram11_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram11_right : Option (Grid 12) := box30328_21_gram11_rightRows.map Grid.ofRows
theorem box30328_21_gram11_right_eq : splitChild? row30328Orientation.signs box30328_21_gram11_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram11_right := by decide +kernel

def box30328_21_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram11_left.bind (run row30328Orientation.signs 4 0x3270a1b572a5ba75))).map Grid.toRows)
def box30328_21_gram12_run0 : Option (Grid 12) := box30328_21_gram12_run0Rows.map Grid.ofRows
theorem box30328_21_gram12_run0_eq : (box30328_21_gram11_left.bind (run row30328Orientation.signs 4 0x3270a1b572a5ba75)) = box30328_21_gram12_run0 := by decide +kernel

theorem box30328_21_gram12_run : box30328_21_gram11_left.bind (run row30328Orientation.signs 4 0x3270a1b572a5ba75) = box30328_21_gram12_run0 :=
  box30328_21_gram12_run0_eq

def box30328_21_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram12_run0 0 0 0 5 (93538505663265) false).map Grid.toRows)
def box30328_21_gram12_left : Option (Grid 12) := box30328_21_gram12_leftRows.map Grid.ofRows
theorem box30328_21_gram12_left_eq : splitChild? row30328Orientation.signs box30328_21_gram12_run0 0 0 0 5 (93538505663265) false = box30328_21_gram12_left := by decide +kernel

def box30328_21_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram12_run0 0 0 0 5 (93538505663265) true).map Grid.toRows)
def box30328_21_gram12_right : Option (Grid 12) := box30328_21_gram12_rightRows.map Grid.ofRows
theorem box30328_21_gram12_right_eq : splitChild? row30328Orientation.signs box30328_21_gram12_run0 0 0 0 5 (93538505663265) true = box30328_21_gram12_right := by decide +kernel

def box30328_21_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_21_gram77_run0 : Option (Grid 12) := box30328_21_gram77_run0Rows.map Grid.ofRows
theorem box30328_21_gram77_run0_eq : (box30328_21_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_21_gram77_run0 := by decide +kernel

theorem box30328_21_gram77_run : box30328_21_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_21_gram77_run0 :=
  box30328_21_gram77_run0_eq

def box30328_21_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram77_run0 0 0 5 7 (-123795410911621) false).map Grid.toRows)
def box30328_21_gram77_left : Option (Grid 12) := box30328_21_gram77_leftRows.map Grid.ofRows
theorem box30328_21_gram77_left_eq : splitChild? row30328Orientation.signs box30328_21_gram77_run0 0 0 5 7 (-123795410911621) false = box30328_21_gram77_left := by decide +kernel

def box30328_21_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram77_run0 0 0 5 7 (-123795410911621) true).map Grid.toRows)
def box30328_21_gram77_right : Option (Grid 12) := box30328_21_gram77_rightRows.map Grid.ofRows
theorem box30328_21_gram77_right_eq : splitChild? row30328Orientation.signs box30328_21_gram77_run0 0 0 5 7 (-123795410911621) true = box30328_21_gram77_right := by decide +kernel

theorem box30328_21_gram78_run : box30328_21_gram77_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram77_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram77_left

def box30328_21_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram77_left 0 0 0 5 (70675871172963) false).map Grid.toRows)
def box30328_21_gram78_left : Option (Grid 12) := box30328_21_gram78_leftRows.map Grid.ofRows
theorem box30328_21_gram78_left_eq : splitChild? row30328Orientation.signs box30328_21_gram77_left 0 0 0 5 (70675871172963) false = box30328_21_gram78_left := by decide +kernel

def box30328_21_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram77_left 0 0 0 5 (70675871172963) true).map Grid.toRows)
def box30328_21_gram78_right : Option (Grid 12) := box30328_21_gram78_rightRows.map Grid.ofRows
theorem box30328_21_gram78_right_eq : splitChild? row30328Orientation.signs box30328_21_gram77_left 0 0 0 5 (70675871172963) true = box30328_21_gram78_right := by decide +kernel

theorem box30328_21_gram80_run : box30328_21_gram78_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram78_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram78_right

def box30328_21_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram78_right 0 0 0 7 (162126409134170) false).map Grid.toRows)
def box30328_21_gram80_left : Option (Grid 12) := box30328_21_gram80_leftRows.map Grid.ofRows
theorem box30328_21_gram80_left_eq : splitChild? row30328Orientation.signs box30328_21_gram78_right 0 0 0 7 (162126409134170) false = box30328_21_gram80_left := by decide +kernel

def box30328_21_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram78_right 0 0 0 7 (162126409134170) true).map Grid.toRows)
def box30328_21_gram80_right : Option (Grid 12) := box30328_21_gram80_rightRows.map Grid.ofRows
theorem box30328_21_gram80_right_eq : splitChild? row30328Orientation.signs box30328_21_gram78_right 0 0 0 7 (162126409134170) true = box30328_21_gram80_right := by decide +kernel

def box30328_21_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram80_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_21_gram81_run0 : Option (Grid 12) := box30328_21_gram81_run0Rows.map Grid.ofRows
theorem box30328_21_gram81_run0_eq : (box30328_21_gram80_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_21_gram81_run0 := by decide +kernel

theorem box30328_21_gram81_run : box30328_21_gram80_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_21_gram81_run0 :=
  box30328_21_gram81_run0_eq

def box30328_21_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram81_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram81_left : Option (Grid 12) := box30328_21_gram81_leftRows.map Grid.ofRows
theorem box30328_21_gram81_left_eq : splitChild? row30328Orientation.signs box30328_21_gram81_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram81_left := by decide +kernel

def box30328_21_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram81_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram81_right : Option (Grid 12) := box30328_21_gram81_rightRows.map Grid.ofRows
theorem box30328_21_gram81_right_eq : splitChild? row30328Orientation.signs box30328_21_gram81_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram81_right := by decide +kernel

theorem box30328_21_gram142_run : box30328_21_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram0_right

def box30328_21_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram0_right 0 0 0 7 (116401140153567) false).map Grid.toRows)
def box30328_21_gram142_left : Option (Grid 12) := box30328_21_gram142_leftRows.map Grid.ofRows
theorem box30328_21_gram142_left_eq : splitChild? row30328Orientation.signs box30328_21_gram0_right 0 0 0 7 (116401140153567) false = box30328_21_gram142_left := by decide +kernel

def box30328_21_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram0_right 0 0 0 7 (116401140153567) true).map Grid.toRows)
def box30328_21_gram142_right : Option (Grid 12) := box30328_21_gram142_rightRows.map Grid.ofRows
theorem box30328_21_gram142_right_eq : splitChild? row30328Orientation.signs box30328_21_gram0_right 0 0 0 7 (116401140153567) true = box30328_21_gram142_right := by decide +kernel

theorem box30328_21_gram143_run : box30328_21_gram142_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram142_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram142_left

def box30328_21_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram142_left 0 0 5 7 (-123795410911621) false).map Grid.toRows)
def box30328_21_gram143_left : Option (Grid 12) := box30328_21_gram143_leftRows.map Grid.ofRows
theorem box30328_21_gram143_left_eq : splitChild? row30328Orientation.signs box30328_21_gram142_left 0 0 5 7 (-123795410911621) false = box30328_21_gram143_left := by decide +kernel

def box30328_21_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram142_left 0 0 5 7 (-123795410911621) true).map Grid.toRows)
def box30328_21_gram143_right : Option (Grid 12) := box30328_21_gram143_rightRows.map Grid.ofRows
theorem box30328_21_gram143_right_eq : splitChild? row30328Orientation.signs box30328_21_gram142_left 0 0 5 7 (-123795410911621) true = box30328_21_gram143_right := by decide +kernel

theorem box30328_21_gram144_run : box30328_21_gram143_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram143_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram143_left

def box30328_21_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram143_left 0 0 0 5 (162126409134170) false).map Grid.toRows)
def box30328_21_gram144_left : Option (Grid 12) := box30328_21_gram144_leftRows.map Grid.ofRows
theorem box30328_21_gram144_left_eq : splitChild? row30328Orientation.signs box30328_21_gram143_left 0 0 0 5 (162126409134170) false = box30328_21_gram144_left := by decide +kernel

def box30328_21_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram143_left 0 0 0 5 (162126409134170) true).map Grid.toRows)
def box30328_21_gram144_right : Option (Grid 12) := box30328_21_gram144_rightRows.map Grid.ofRows
theorem box30328_21_gram144_right_eq : splitChild? row30328Orientation.signs box30328_21_gram143_left 0 0 0 5 (162126409134170) true = box30328_21_gram144_right := by decide +kernel

theorem box30328_21_gram145_run : box30328_21_gram144_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram144_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram144_left

def box30328_21_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram144_left 0 0 0 7 (70675871172963) false).map Grid.toRows)
def box30328_21_gram145_left : Option (Grid 12) := box30328_21_gram145_leftRows.map Grid.ofRows
theorem box30328_21_gram145_left_eq : splitChild? row30328Orientation.signs box30328_21_gram144_left 0 0 0 7 (70675871172963) false = box30328_21_gram145_left := by decide +kernel

def box30328_21_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram144_left 0 0 0 7 (70675871172963) true).map Grid.toRows)
def box30328_21_gram145_right : Option (Grid 12) := box30328_21_gram145_rightRows.map Grid.ofRows
theorem box30328_21_gram145_right_eq : splitChild? row30328Orientation.signs box30328_21_gram144_left 0 0 0 7 (70675871172963) true = box30328_21_gram145_right := by decide +kernel

theorem box30328_21_gram165_run : box30328_21_gram145_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram145_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram145_right

def box30328_21_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram145_right 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram165_left : Option (Grid 12) := box30328_21_gram165_leftRows.map Grid.ofRows
theorem box30328_21_gram165_left_eq : splitChild? row30328Orientation.signs box30328_21_gram145_right 0 0 5 7 (-165823544513198) false = box30328_21_gram165_left := by decide +kernel

def box30328_21_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram145_right 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram165_right : Option (Grid 12) := box30328_21_gram165_rightRows.map Grid.ofRows
theorem box30328_21_gram165_right_eq : splitChild? row30328Orientation.signs box30328_21_gram145_right 0 0 5 7 (-165823544513198) true = box30328_21_gram165_right := by decide +kernel

theorem box30328_21_gram166_run : box30328_21_gram165_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram165_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram165_left

def box30328_21_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram165_left 0 0 0 7 (93538505663265) false).map Grid.toRows)
def box30328_21_gram166_left : Option (Grid 12) := box30328_21_gram166_leftRows.map Grid.ofRows
theorem box30328_21_gram166_left_eq : splitChild? row30328Orientation.signs box30328_21_gram165_left 0 0 0 7 (93538505663265) false = box30328_21_gram166_left := by decide +kernel

def box30328_21_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram165_left 0 0 0 7 (93538505663265) true).map Grid.toRows)
def box30328_21_gram166_right : Option (Grid 12) := box30328_21_gram166_rightRows.map Grid.ofRows
theorem box30328_21_gram166_right_eq : splitChild? row30328Orientation.signs box30328_21_gram165_left 0 0 0 7 (93538505663265) true = box30328_21_gram166_right := by decide +kernel

theorem box30328_21_gram167_run : box30328_21_gram166_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram166_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram166_left

def box30328_21_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram166_left 0 0 0 5 (139263774643868) false).map Grid.toRows)
def box30328_21_gram167_left : Option (Grid 12) := box30328_21_gram167_leftRows.map Grid.ofRows
theorem box30328_21_gram167_left_eq : splitChild? row30328Orientation.signs box30328_21_gram166_left 0 0 0 5 (139263774643868) false = box30328_21_gram167_left := by decide +kernel

def box30328_21_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram166_left 0 0 0 5 (139263774643868) true).map Grid.toRows)
def box30328_21_gram167_right : Option (Grid 12) := box30328_21_gram167_rightRows.map Grid.ofRows
theorem box30328_21_gram167_right_eq : splitChild? row30328Orientation.signs box30328_21_gram166_left 0 0 0 5 (139263774643868) true = box30328_21_gram167_right := by decide +kernel

def box30328_21_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram166_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_21_gram198_run0 : Option (Grid 12) := box30328_21_gram198_run0Rows.map Grid.ofRows
theorem box30328_21_gram198_run0_eq : (box30328_21_gram166_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_21_gram198_run0 := by decide +kernel

theorem box30328_21_gram198_run : box30328_21_gram166_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_21_gram198_run0 :=
  box30328_21_gram198_run0_eq

def box30328_21_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram198_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
def box30328_21_gram198_left : Option (Grid 12) := box30328_21_gram198_leftRows.map Grid.ofRows
theorem box30328_21_gram198_left_eq : splitChild? row30328Orientation.signs box30328_21_gram198_run0 0 0 0 5 (139263774643868) false = box30328_21_gram198_left := by decide +kernel

def box30328_21_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram198_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
def box30328_21_gram198_right : Option (Grid 12) := box30328_21_gram198_rightRows.map Grid.ofRows
theorem box30328_21_gram198_right_eq : splitChild? row30328Orientation.signs box30328_21_gram198_run0 0 0 0 5 (139263774643868) true = box30328_21_gram198_right := by decide +kernel

def box30328_21_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram165_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_21_gram237_run0 : Option (Grid 12) := box30328_21_gram237_run0Rows.map Grid.ofRows
theorem box30328_21_gram237_run0_eq : (box30328_21_gram165_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_21_gram237_run0 := by decide +kernel

theorem box30328_21_gram237_run : box30328_21_gram165_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_21_gram237_run0 :=
  box30328_21_gram237_run0_eq

def box30328_21_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram237_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
def box30328_21_gram237_left : Option (Grid 12) := box30328_21_gram237_leftRows.map Grid.ofRows
theorem box30328_21_gram237_left_eq : splitChild? row30328Orientation.signs box30328_21_gram237_run0 0 0 0 7 (93538505663265) false = box30328_21_gram237_left := by decide +kernel

def box30328_21_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram237_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
def box30328_21_gram237_right : Option (Grid 12) := box30328_21_gram237_rightRows.map Grid.ofRows
theorem box30328_21_gram237_right_eq : splitChild? row30328Orientation.signs box30328_21_gram237_run0 0 0 0 7 (93538505663265) true = box30328_21_gram237_right := by decide +kernel

def box30328_21_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram237_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_21_gram245_run0 : Option (Grid 12) := box30328_21_gram245_run0Rows.map Grid.ofRows
theorem box30328_21_gram245_run0_eq : (box30328_21_gram237_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_21_gram245_run0 := by decide +kernel

theorem box30328_21_gram245_run : box30328_21_gram237_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_21_gram245_run0 :=
  box30328_21_gram245_run0_eq

def box30328_21_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram245_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
def box30328_21_gram245_left : Option (Grid 12) := box30328_21_gram245_leftRows.map Grid.ofRows
theorem box30328_21_gram245_left_eq : splitChild? row30328Orientation.signs box30328_21_gram245_run0 0 0 0 5 (139263774643868) false = box30328_21_gram245_left := by decide +kernel

def box30328_21_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram245_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
def box30328_21_gram245_right : Option (Grid 12) := box30328_21_gram245_rightRows.map Grid.ofRows
theorem box30328_21_gram245_right_eq : splitChild? row30328Orientation.signs box30328_21_gram245_run0 0 0 0 5 (139263774643868) true = box30328_21_gram245_right := by decide +kernel

theorem box30328_21_gram270_run : box30328_21_gram144_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram144_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram144_right

def box30328_21_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram144_right 0 0 0 7 (70675871172963) false).map Grid.toRows)
def box30328_21_gram270_left : Option (Grid 12) := box30328_21_gram270_leftRows.map Grid.ofRows
theorem box30328_21_gram270_left_eq : splitChild? row30328Orientation.signs box30328_21_gram144_right 0 0 0 7 (70675871172963) false = box30328_21_gram270_left := by decide +kernel

def box30328_21_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram144_right 0 0 0 7 (70675871172963) true).map Grid.toRows)
def box30328_21_gram270_right : Option (Grid 12) := box30328_21_gram270_rightRows.map Grid.ofRows
theorem box30328_21_gram270_right_eq : splitChild? row30328Orientation.signs box30328_21_gram144_right 0 0 0 7 (70675871172963) true = box30328_21_gram270_right := by decide +kernel

theorem box30328_21_gram271_run : box30328_21_gram270_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram270_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram270_left

def box30328_21_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram270_left 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram271_left : Option (Grid 12) := box30328_21_gram271_leftRows.map Grid.ofRows
theorem box30328_21_gram271_left_eq : splitChild? row30328Orientation.signs box30328_21_gram270_left 0 0 5 7 (-165823544513198) false = box30328_21_gram271_left := by decide +kernel

def box30328_21_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram270_left 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram271_right : Option (Grid 12) := box30328_21_gram271_rightRows.map Grid.ofRows
theorem box30328_21_gram271_right_eq : splitChild? row30328Orientation.signs box30328_21_gram270_left 0 0 5 7 (-165823544513198) true = box30328_21_gram271_right := by decide +kernel

def box30328_21_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram271_left.bind (run row30328Orientation.signs 5 0xa05172b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_21_gram272_run0 : Option (Grid 12) := box30328_21_gram272_run0Rows.map Grid.ofRows
theorem box30328_21_gram272_run0_eq : (box30328_21_gram271_left.bind (run row30328Orientation.signs 5 0xa05172b5a1b5b2a5ba75)) = box30328_21_gram272_run0 := by decide +kernel

theorem box30328_21_gram272_run : box30328_21_gram271_left.bind (run row30328Orientation.signs 5 0xa05172b5a1b5b2a5ba75) = box30328_21_gram272_run0 :=
  box30328_21_gram272_run0_eq

def box30328_21_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram272_run0 0 0 0 5 (184989043624472) false).map Grid.toRows)
def box30328_21_gram272_left : Option (Grid 12) := box30328_21_gram272_leftRows.map Grid.ofRows
theorem box30328_21_gram272_left_eq : splitChild? row30328Orientation.signs box30328_21_gram272_run0 0 0 0 5 (184989043624472) false = box30328_21_gram272_left := by decide +kernel

def box30328_21_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram272_run0 0 0 0 5 (184989043624472) true).map Grid.toRows)
def box30328_21_gram272_right : Option (Grid 12) := box30328_21_gram272_rightRows.map Grid.ofRows
theorem box30328_21_gram272_right_eq : splitChild? row30328Orientation.signs box30328_21_gram272_run0 0 0 0 5 (184989043624472) true = box30328_21_gram272_right := by decide +kernel

theorem box30328_21_gram299_run : box30328_21_gram271_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram271_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram271_right

def box30328_21_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram271_right 0 0 0 5 (184989043624472) false).map Grid.toRows)
def box30328_21_gram299_left : Option (Grid 12) := box30328_21_gram299_leftRows.map Grid.ofRows
theorem box30328_21_gram299_left_eq : splitChild? row30328Orientation.signs box30328_21_gram271_right 0 0 0 5 (184989043624472) false = box30328_21_gram299_left := by decide +kernel

def box30328_21_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram271_right 0 0 0 5 (184989043624472) true).map Grid.toRows)
def box30328_21_gram299_right : Option (Grid 12) := box30328_21_gram299_rightRows.map Grid.ofRows
theorem box30328_21_gram299_right_eq : splitChild? row30328Orientation.signs box30328_21_gram271_right 0 0 0 5 (184989043624472) true = box30328_21_gram299_right := by decide +kernel

def box30328_21_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram299_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
def box30328_21_gram307_run0 : Option (Grid 12) := box30328_21_gram307_run0Rows.map Grid.ofRows
theorem box30328_21_gram307_run0_eq : (box30328_21_gram299_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_21_gram307_run0 := by decide +kernel

theorem box30328_21_gram307_run : box30328_21_gram299_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_21_gram307_run0 :=
  box30328_21_gram307_run0_eq

def box30328_21_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
def box30328_21_gram307_left : Option (Grid 12) := box30328_21_gram307_leftRows.map Grid.ofRows
theorem box30328_21_gram307_left_eq : splitChild? row30328Orientation.signs box30328_21_gram307_run0 0 0 0 7 (47813236682661) false = box30328_21_gram307_left := by decide +kernel

def box30328_21_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
def box30328_21_gram307_right : Option (Grid 12) := box30328_21_gram307_rightRows.map Grid.ofRows
theorem box30328_21_gram307_right_eq : splitChild? row30328Orientation.signs box30328_21_gram307_run0 0 0 0 7 (47813236682661) true = box30328_21_gram307_right := by decide +kernel

theorem box30328_21_gram315_run : box30328_21_gram307_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram307_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram307_right

def box30328_21_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_right 0 0 5 7 (-144809477712410) false).map Grid.toRows)
def box30328_21_gram315_left : Option (Grid 12) := box30328_21_gram315_leftRows.map Grid.ofRows
theorem box30328_21_gram315_left_eq : splitChild? row30328Orientation.signs box30328_21_gram307_right 0 0 5 7 (-144809477712410) false = box30328_21_gram315_left := by decide +kernel

def box30328_21_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram307_right 0 0 5 7 (-144809477712410) true).map Grid.toRows)
def box30328_21_gram315_right : Option (Grid 12) := box30328_21_gram315_rightRows.map Grid.ofRows
theorem box30328_21_gram315_right_eq : splitChild? row30328Orientation.signs box30328_21_gram307_right 0 0 5 7 (-144809477712410) true = box30328_21_gram315_right := by decide +kernel

def box30328_21_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram270_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_21_gram328_run0 : Option (Grid 12) := box30328_21_gram328_run0Rows.map Grid.ofRows
theorem box30328_21_gram328_run0_eq : (box30328_21_gram270_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_21_gram328_run0 := by decide +kernel

theorem box30328_21_gram328_run : box30328_21_gram270_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_21_gram328_run0 :=
  box30328_21_gram328_run0_eq

def box30328_21_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram328_left : Option (Grid 12) := box30328_21_gram328_leftRows.map Grid.ofRows
theorem box30328_21_gram328_left_eq : splitChild? row30328Orientation.signs box30328_21_gram328_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram328_left := by decide +kernel

def box30328_21_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram328_right : Option (Grid 12) := box30328_21_gram328_rightRows.map Grid.ofRows
theorem box30328_21_gram328_right_eq : splitChild? row30328Orientation.signs box30328_21_gram328_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram328_right := by decide +kernel

theorem box30328_21_gram344_run : box30328_21_gram328_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram328_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram328_right

def box30328_21_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_right 0 0 0 5 (184989043624472) false).map Grid.toRows)
def box30328_21_gram344_left : Option (Grid 12) := box30328_21_gram344_leftRows.map Grid.ofRows
theorem box30328_21_gram344_left_eq : splitChild? row30328Orientation.signs box30328_21_gram328_right 0 0 0 5 (184989043624472) false = box30328_21_gram344_left := by decide +kernel

def box30328_21_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_right 0 0 0 5 (184989043624472) true).map Grid.toRows)
def box30328_21_gram344_right : Option (Grid 12) := box30328_21_gram344_rightRows.map Grid.ofRows
theorem box30328_21_gram344_right_eq : splitChild? row30328Orientation.signs box30328_21_gram328_right 0 0 0 5 (184989043624472) true = box30328_21_gram344_right := by decide +kernel

theorem box30328_21_gram345_run : box30328_21_gram344_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram344_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram344_left

def box30328_21_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram344_left 0 0 0 7 (93538505663265) false).map Grid.toRows)
def box30328_21_gram345_left : Option (Grid 12) := box30328_21_gram345_leftRows.map Grid.ofRows
theorem box30328_21_gram345_left_eq : splitChild? row30328Orientation.signs box30328_21_gram344_left 0 0 0 7 (93538505663265) false = box30328_21_gram345_left := by decide +kernel

def box30328_21_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram344_left 0 0 0 7 (93538505663265) true).map Grid.toRows)
def box30328_21_gram345_right : Option (Grid 12) := box30328_21_gram345_rightRows.map Grid.ofRows
theorem box30328_21_gram345_right_eq : splitChild? row30328Orientation.signs box30328_21_gram344_left 0 0 0 7 (93538505663265) true = box30328_21_gram345_right := by decide +kernel

theorem box30328_21_gram374_run : box30328_21_gram344_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram344_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram344_right

def box30328_21_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram344_right 0 0 0 7 (93538505663265) false).map Grid.toRows)
def box30328_21_gram374_left : Option (Grid 12) := box30328_21_gram374_leftRows.map Grid.ofRows
theorem box30328_21_gram374_left_eq : splitChild? row30328Orientation.signs box30328_21_gram344_right 0 0 0 7 (93538505663265) false = box30328_21_gram374_left := by decide +kernel

def box30328_21_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram344_right 0 0 0 7 (93538505663265) true).map Grid.toRows)
def box30328_21_gram374_right : Option (Grid 12) := box30328_21_gram374_rightRows.map Grid.ofRows
theorem box30328_21_gram374_right_eq : splitChild? row30328Orientation.signs box30328_21_gram344_right 0 0 0 7 (93538505663265) true = box30328_21_gram374_right := by decide +kernel

theorem box30328_21_gram375_run : box30328_21_gram374_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram374_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram374_left

def box30328_21_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram374_left 0 0 5 7 (-144809477712410) false).map Grid.toRows)
def box30328_21_gram375_left : Option (Grid 12) := box30328_21_gram375_leftRows.map Grid.ofRows
theorem box30328_21_gram375_left_eq : splitChild? row30328Orientation.signs box30328_21_gram374_left 0 0 5 7 (-144809477712410) false = box30328_21_gram375_left := by decide +kernel

def box30328_21_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram374_left 0 0 5 7 (-144809477712410) true).map Grid.toRows)
def box30328_21_gram375_right : Option (Grid 12) := box30328_21_gram375_rightRows.map Grid.ofRows
theorem box30328_21_gram375_right_eq : splitChild? row30328Orientation.signs box30328_21_gram374_left 0 0 5 7 (-144809477712410) true = box30328_21_gram375_right := by decide +kernel

def box30328_21_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram142_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_21_gram442_run0 : Option (Grid 12) := box30328_21_gram442_run0Rows.map Grid.ofRows
theorem box30328_21_gram442_run0_eq : (box30328_21_gram142_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_21_gram442_run0 := by decide +kernel

theorem box30328_21_gram442_run : box30328_21_gram142_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_21_gram442_run0 :=
  box30328_21_gram442_run0_eq

def box30328_21_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram442_run0 0 0 5 7 (-123795410911621) false).map Grid.toRows)
def box30328_21_gram442_left : Option (Grid 12) := box30328_21_gram442_leftRows.map Grid.ofRows
theorem box30328_21_gram442_left_eq : splitChild? row30328Orientation.signs box30328_21_gram442_run0 0 0 5 7 (-123795410911621) false = box30328_21_gram442_left := by decide +kernel

def box30328_21_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram442_run0 0 0 5 7 (-123795410911621) true).map Grid.toRows)
def box30328_21_gram442_right : Option (Grid 12) := box30328_21_gram442_rightRows.map Grid.ofRows
theorem box30328_21_gram442_right_eq : splitChild? row30328Orientation.signs box30328_21_gram442_run0 0 0 5 7 (-123795410911621) true = box30328_21_gram442_right := by decide +kernel

theorem box30328_21_gram443_run : box30328_21_gram442_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram442_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram442_left

def box30328_21_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram442_left 0 0 0 5 (162126409134170) false).map Grid.toRows)
def box30328_21_gram443_left : Option (Grid 12) := box30328_21_gram443_leftRows.map Grid.ofRows
theorem box30328_21_gram443_left_eq : splitChild? row30328Orientation.signs box30328_21_gram442_left 0 0 0 5 (162126409134170) false = box30328_21_gram443_left := by decide +kernel

def box30328_21_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram442_left 0 0 0 5 (162126409134170) true).map Grid.toRows)
def box30328_21_gram443_right : Option (Grid 12) := box30328_21_gram443_rightRows.map Grid.ofRows
theorem box30328_21_gram443_right_eq : splitChild? row30328Orientation.signs box30328_21_gram442_left 0 0 0 5 (162126409134170) true = box30328_21_gram443_right := by decide +kernel

theorem box30328_21_gram444_run : box30328_21_gram443_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram443_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram443_left

def box30328_21_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram443_left 0 0 0 7 (162126409134170) false).map Grid.toRows)
def box30328_21_gram444_left : Option (Grid 12) := box30328_21_gram444_leftRows.map Grid.ofRows
theorem box30328_21_gram444_left_eq : splitChild? row30328Orientation.signs box30328_21_gram443_left 0 0 0 7 (162126409134170) false = box30328_21_gram444_left := by decide +kernel

def box30328_21_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram443_left 0 0 0 7 (162126409134170) true).map Grid.toRows)
def box30328_21_gram444_right : Option (Grid 12) := box30328_21_gram444_rightRows.map Grid.ofRows
theorem box30328_21_gram444_right_eq : splitChild? row30328Orientation.signs box30328_21_gram443_left 0 0 0 7 (162126409134170) true = box30328_21_gram444_right := by decide +kernel

def box30328_21_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram444_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_21_gram445_run0 : Option (Grid 12) := box30328_21_gram445_run0Rows.map Grid.ofRows
theorem box30328_21_gram445_run0_eq : (box30328_21_gram444_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_21_gram445_run0 := by decide +kernel

theorem box30328_21_gram445_run : box30328_21_gram444_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_21_gram445_run0 :=
  box30328_21_gram445_run0_eq

def box30328_21_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram445_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
def box30328_21_gram445_left : Option (Grid 12) := box30328_21_gram445_leftRows.map Grid.ofRows
theorem box30328_21_gram445_left_eq : splitChild? row30328Orientation.signs box30328_21_gram445_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram445_left := by decide +kernel

def box30328_21_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram445_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
def box30328_21_gram445_right : Option (Grid 12) := box30328_21_gram445_rightRows.map Grid.ofRows
theorem box30328_21_gram445_right_eq : splitChild? row30328Orientation.signs box30328_21_gram445_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram445_right := by decide +kernel

def box30328_21_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram445_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_21_gram459_run0 : Option (Grid 12) := box30328_21_gram459_run0Rows.map Grid.ofRows
theorem box30328_21_gram459_run0_eq : (box30328_21_gram445_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_21_gram459_run0 := by decide +kernel

theorem box30328_21_gram459_run : box30328_21_gram445_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_21_gram459_run0 :=
  box30328_21_gram459_run0_eq

def box30328_21_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram459_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
def box30328_21_gram459_left : Option (Grid 12) := box30328_21_gram459_leftRows.map Grid.ofRows
theorem box30328_21_gram459_left_eq : splitChild? row30328Orientation.signs box30328_21_gram459_run0 0 0 0 5 (139263774643868) false = box30328_21_gram459_left := by decide +kernel

def box30328_21_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram459_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
def box30328_21_gram459_right : Option (Grid 12) := box30328_21_gram459_rightRows.map Grid.ofRows
theorem box30328_21_gram459_right_eq : splitChild? row30328Orientation.signs box30328_21_gram459_run0 0 0 0 5 (139263774643868) true = box30328_21_gram459_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
