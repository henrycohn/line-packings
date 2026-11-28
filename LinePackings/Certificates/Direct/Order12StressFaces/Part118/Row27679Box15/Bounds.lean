module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27679_15_start : Option (Grid 12) := box27679_15_startRows.map Grid.ofRows
theorem box27679_15_start_eq : (some (angleStart row27679Pattern row27679Cuts (209329421742506, 209698857649439))) = box27679_15_start := by decide +kernel

def box27679_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_start.bind (run row27679Orientation.signs 11 0x213032102130321021303210a8b4b184756371638531))).map Grid.toRows)
def box27679_15_gram0_run0 : Option (Grid 12) := box27679_15_gram0_run0Rows.map Grid.ofRows
theorem box27679_15_gram0_run0_eq : (box27679_15_start.bind (run row27679Orientation.signs 11 0x213032102130321021303210a8b4b184756371638531)) = box27679_15_gram0_run0 := by decide +kernel

theorem box27679_15_gram0_run : box27679_15_start.bind (run row27679Orientation.signs 11 0x213032102130321021303210a8b4b184756371638531) = box27679_15_gram0_run0 :=
  box27679_15_gram0_run0_eq

def box27679_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram0_run0 0 0 3 4 (126491482290291) false).map Grid.toRows)
def box27679_15_gram0_left : Option (Grid 12) := box27679_15_gram0_leftRows.map Grid.ofRows
theorem box27679_15_gram0_left_eq : splitChild? row27679Orientation.signs box27679_15_gram0_run0 0 0 3 4 (126491482290291) false = box27679_15_gram0_left := by decide +kernel

def box27679_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram0_run0 0 0 3 4 (126491482290291) true).map Grid.toRows)
def box27679_15_gram0_right : Option (Grid 12) := box27679_15_gram0_rightRows.map Grid.ofRows
theorem box27679_15_gram0_right_eq : splitChild? row27679Orientation.signs box27679_15_gram0_run0 0 0 3 4 (126491482290291) true = box27679_15_gram0_right := by decide +kernel

def box27679_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram0_left.bind (run row27679Orientation.signs 4 0x4395b36464315431))).map Grid.toRows)
def box27679_15_gram1_run0 : Option (Grid 12) := box27679_15_gram1_run0Rows.map Grid.ofRows
theorem box27679_15_gram1_run0_eq : (box27679_15_gram0_left.bind (run row27679Orientation.signs 4 0x4395b36464315431)) = box27679_15_gram1_run0 := by decide +kernel

theorem box27679_15_gram1_run : box27679_15_gram0_left.bind (run row27679Orientation.signs 4 0x4395b36464315431) = box27679_15_gram1_run0 :=
  box27679_15_gram1_run0_eq

def box27679_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram1_run0 0 0 1 7 (-95803758826657) false).map Grid.toRows)
def box27679_15_gram1_left : Option (Grid 12) := box27679_15_gram1_leftRows.map Grid.ofRows
theorem box27679_15_gram1_left_eq : splitChild? row27679Orientation.signs box27679_15_gram1_run0 0 0 1 7 (-95803758826657) false = box27679_15_gram1_left := by decide +kernel

def box27679_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram1_run0 0 0 1 7 (-95803758826657) true).map Grid.toRows)
def box27679_15_gram1_right : Option (Grid 12) := box27679_15_gram1_rightRows.map Grid.ofRows
theorem box27679_15_gram1_right_eq : splitChild? row27679Orientation.signs box27679_15_gram1_run0 0 0 1 7 (-95803758826657) true = box27679_15_gram1_right := by decide +kernel

theorem box27679_15_gram15_run : box27679_15_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram1_right

def box27679_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram1_right 0 0 1 7 (-62840065390130) false).map Grid.toRows)
def box27679_15_gram15_left : Option (Grid 12) := box27679_15_gram15_leftRows.map Grid.ofRows
theorem box27679_15_gram15_left_eq : splitChild? row27679Orientation.signs box27679_15_gram1_right 0 0 1 7 (-62840065390130) false = box27679_15_gram15_left := by decide +kernel

def box27679_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram1_right 0 0 1 7 (-62840065390130) true).map Grid.toRows)
def box27679_15_gram15_right : Option (Grid 12) := box27679_15_gram15_rightRows.map Grid.ofRows
theorem box27679_15_gram15_right_eq : splitChild? row27679Orientation.signs box27679_15_gram1_right 0 0 1 7 (-62840065390130) true = box27679_15_gram15_right := by decide +kernel

theorem box27679_15_gram16_run : box27679_15_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram15_left

def box27679_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram15_left 0 0 3 4 (99589794154467) false).map Grid.toRows)
def box27679_15_gram16_left : Option (Grid 12) := box27679_15_gram16_leftRows.map Grid.ofRows
theorem box27679_15_gram16_left_eq : splitChild? row27679Orientation.signs box27679_15_gram15_left 0 0 3 4 (99589794154467) false = box27679_15_gram16_left := by decide +kernel

def box27679_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram15_left 0 0 3 4 (99589794154467) true).map Grid.toRows)
def box27679_15_gram16_right : Option (Grid 12) := box27679_15_gram16_rightRows.map Grid.ofRows
theorem box27679_15_gram16_right_eq : splitChild? row27679Orientation.signs box27679_15_gram15_left 0 0 3 4 (99589794154467) true = box27679_15_gram16_right := by decide +kernel

def box27679_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram16_right.bind (run row27679Orientation.signs 4 0xb364b08380434031))).map Grid.toRows)
def box27679_15_gram18_run0 : Option (Grid 12) := box27679_15_gram18_run0Rows.map Grid.ofRows
theorem box27679_15_gram18_run0_eq : (box27679_15_gram16_right.bind (run row27679Orientation.signs 4 0xb364b08380434031)) = box27679_15_gram18_run0 := by decide +kernel

theorem box27679_15_gram18_run : box27679_15_gram16_right.bind (run row27679Orientation.signs 4 0xb364b08380434031) = box27679_15_gram18_run0 :=
  box27679_15_gram18_run0_eq

def box27679_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram18_run0 0 0 1 7 (-79321912108394) false).map Grid.toRows)
def box27679_15_gram18_left : Option (Grid 12) := box27679_15_gram18_leftRows.map Grid.ofRows
theorem box27679_15_gram18_left_eq : splitChild? row27679Orientation.signs box27679_15_gram18_run0 0 0 1 7 (-79321912108394) false = box27679_15_gram18_left := by decide +kernel

def box27679_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram18_run0 0 0 1 7 (-79321912108394) true).map Grid.toRows)
def box27679_15_gram18_right : Option (Grid 12) := box27679_15_gram18_rightRows.map Grid.ofRows
theorem box27679_15_gram18_right_eq : splitChild? row27679Orientation.signs box27679_15_gram18_run0 0 0 1 7 (-79321912108394) true = box27679_15_gram18_right := by decide +kernel

def box27679_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_15_gram46_run0 : Option (Grid 12) := box27679_15_gram46_run0Rows.map Grid.ofRows
theorem box27679_15_gram46_run0_eq : (box27679_15_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_15_gram46_run0 := by decide +kernel

theorem box27679_15_gram46_run : box27679_15_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_15_gram46_run0 :=
  box27679_15_gram46_run0_eq

def box27679_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram46_run0 0 0 1 7 (-95803758826657) false).map Grid.toRows)
def box27679_15_gram46_left : Option (Grid 12) := box27679_15_gram46_leftRows.map Grid.ofRows
theorem box27679_15_gram46_left_eq : splitChild? row27679Orientation.signs box27679_15_gram46_run0 0 0 1 7 (-95803758826657) false = box27679_15_gram46_left := by decide +kernel

def box27679_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram46_run0 0 0 1 7 (-95803758826657) true).map Grid.toRows)
def box27679_15_gram46_right : Option (Grid 12) := box27679_15_gram46_rightRows.map Grid.ofRows
theorem box27679_15_gram46_right_eq : splitChild? row27679Orientation.signs box27679_15_gram46_run0 0 0 1 7 (-95803758826657) true = box27679_15_gram46_right := by decide +kernel

def box27679_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram46_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_15_gram47_run0 : Option (Grid 12) := box27679_15_gram47_run0Rows.map Grid.ofRows
theorem box27679_15_gram47_run0_eq : (box27679_15_gram46_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_15_gram47_run0 := by decide +kernel

theorem box27679_15_gram47_run : box27679_15_gram46_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_15_gram47_run0 :=
  box27679_15_gram47_run0_eq

def box27679_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram47_run0 0 0 3 4 (163651696754916) false).map Grid.toRows)
def box27679_15_gram47_left : Option (Grid 12) := box27679_15_gram47_leftRows.map Grid.ofRows
theorem box27679_15_gram47_left_eq : splitChild? row27679Orientation.signs box27679_15_gram47_run0 0 0 3 4 (163651696754916) false = box27679_15_gram47_left := by decide +kernel

def box27679_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram47_run0 0 0 3 4 (163651696754916) true).map Grid.toRows)
def box27679_15_gram47_right : Option (Grid 12) := box27679_15_gram47_rightRows.map Grid.ofRows
theorem box27679_15_gram47_right_eq : splitChild? row27679Orientation.signs box27679_15_gram47_run0 0 0 3 4 (163651696754916) true = box27679_15_gram47_right := by decide +kernel

def box27679_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram47_left.bind (run row27679Orientation.signs 7 0x3210217332102173914354314031))).map Grid.toRows)
def box27679_15_gram48_run0 : Option (Grid 12) := box27679_15_gram48_run0Rows.map Grid.ofRows
theorem box27679_15_gram48_run0_eq : (box27679_15_gram47_left.bind (run row27679Orientation.signs 7 0x3210217332102173914354314031)) = box27679_15_gram48_run0 := by decide +kernel

theorem box27679_15_gram48_run : box27679_15_gram47_left.bind (run row27679Orientation.signs 7 0x3210217332102173914354314031) = box27679_15_gram48_run0 :=
  box27679_15_gram48_run0_eq

def box27679_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram48_run0 0 0 1 7 (-128767452263185) false).map Grid.toRows)
def box27679_15_gram48_left : Option (Grid 12) := box27679_15_gram48_leftRows.map Grid.ofRows
theorem box27679_15_gram48_left_eq : splitChild? row27679Orientation.signs box27679_15_gram48_run0 0 0 1 7 (-128767452263185) false = box27679_15_gram48_left := by decide +kernel

def box27679_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram48_run0 0 0 1 7 (-128767452263185) true).map Grid.toRows)
def box27679_15_gram48_right : Option (Grid 12) := box27679_15_gram48_rightRows.map Grid.ofRows
theorem box27679_15_gram48_right_eq : splitChild? row27679Orientation.signs box27679_15_gram48_run0 0 0 1 7 (-128767452263185) true = box27679_15_gram48_right := by decide +kernel

theorem box27679_15_gram50_run : box27679_15_gram48_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram48_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram48_right

def box27679_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram48_right 0 0 3 4 (145071589522603) false).map Grid.toRows)
def box27679_15_gram50_left : Option (Grid 12) := box27679_15_gram50_leftRows.map Grid.ofRows
theorem box27679_15_gram50_left_eq : splitChild? row27679Orientation.signs box27679_15_gram48_right 0 0 3 4 (145071589522603) false = box27679_15_gram50_left := by decide +kernel

def box27679_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram48_right 0 0 3 4 (145071589522603) true).map Grid.toRows)
def box27679_15_gram50_right : Option (Grid 12) := box27679_15_gram50_rightRows.map Grid.ofRows
theorem box27679_15_gram50_right_eq : splitChild? row27679Orientation.signs box27679_15_gram48_right 0 0 3 4 (145071589522603) true = box27679_15_gram50_right := by decide +kernel

def box27679_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram50_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
def box27679_15_gram51_run0 : Option (Grid 12) := box27679_15_gram51_run0Rows.map Grid.ofRows
theorem box27679_15_gram51_run0_eq : (box27679_15_gram50_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_15_gram51_run0 := by decide +kernel

theorem box27679_15_gram51_run : box27679_15_gram50_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_15_gram51_run0 :=
  box27679_15_gram51_run0_eq

def box27679_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram51_run0 0 0 1 7 (-112285605544921) false).map Grid.toRows)
def box27679_15_gram51_left : Option (Grid 12) := box27679_15_gram51_leftRows.map Grid.ofRows
theorem box27679_15_gram51_left_eq : splitChild? row27679Orientation.signs box27679_15_gram51_run0 0 0 1 7 (-112285605544921) false = box27679_15_gram51_left := by decide +kernel

def box27679_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram51_run0 0 0 1 7 (-112285605544921) true).map Grid.toRows)
def box27679_15_gram51_right : Option (Grid 12) := box27679_15_gram51_rightRows.map Grid.ofRows
theorem box27679_15_gram51_right_eq : splitChild? row27679Orientation.signs box27679_15_gram51_run0 0 0 1 7 (-112285605544921) true = box27679_15_gram51_right := by decide +kernel

theorem box27679_15_gram63_run : box27679_15_gram51_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram51_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram51_right

def box27679_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram51_right 0 0 3 4 (135781535906447) false).map Grid.toRows)
def box27679_15_gram63_left : Option (Grid 12) := box27679_15_gram63_leftRows.map Grid.ofRows
theorem box27679_15_gram63_left_eq : splitChild? row27679Orientation.signs box27679_15_gram51_right 0 0 3 4 (135781535906447) false = box27679_15_gram63_left := by decide +kernel

def box27679_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram51_right 0 0 3 4 (135781535906447) true).map Grid.toRows)
def box27679_15_gram63_right : Option (Grid 12) := box27679_15_gram63_rightRows.map Grid.ofRows
theorem box27679_15_gram63_right_eq : splitChild? row27679Orientation.signs box27679_15_gram51_right 0 0 3 4 (135781535906447) true = box27679_15_gram63_right := by decide +kernel

def box27679_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram63_right.bind (run row27679Orientation.signs 3 0x914373414031))).map Grid.toRows)
def box27679_15_gram69_run0 : Option (Grid 12) := box27679_15_gram69_run0Rows.map Grid.ofRows
theorem box27679_15_gram69_run0_eq : (box27679_15_gram63_right.bind (run row27679Orientation.signs 3 0x914373414031)) = box27679_15_gram69_run0 := by decide +kernel

theorem box27679_15_gram69_run : box27679_15_gram63_right.bind (run row27679Orientation.signs 3 0x914373414031) = box27679_15_gram69_run0 :=
  box27679_15_gram69_run0_eq

def box27679_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram69_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
def box27679_15_gram69_left : Option (Grid 12) := box27679_15_gram69_leftRows.map Grid.ofRows
theorem box27679_15_gram69_left_eq : splitChild? row27679Orientation.signs box27679_15_gram69_run0 0 0 1 7 (-104044682185789) false = box27679_15_gram69_left := by decide +kernel

def box27679_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram69_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
def box27679_15_gram69_right : Option (Grid 12) := box27679_15_gram69_rightRows.map Grid.ofRows
theorem box27679_15_gram69_right_eq : splitChild? row27679Orientation.signs box27679_15_gram69_run0 0 0 1 7 (-104044682185789) true = box27679_15_gram69_right := by decide +kernel

def box27679_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram50_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_15_gram84_run0 : Option (Grid 12) := box27679_15_gram84_run0Rows.map Grid.ofRows
theorem box27679_15_gram84_run0_eq : (box27679_15_gram50_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_15_gram84_run0 := by decide +kernel

theorem box27679_15_gram84_run : box27679_15_gram50_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_15_gram84_run0 :=
  box27679_15_gram84_run0_eq

def box27679_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram84_run0 0 0 1 7 (-112285605544921) false).map Grid.toRows)
def box27679_15_gram84_left : Option (Grid 12) := box27679_15_gram84_leftRows.map Grid.ofRows
theorem box27679_15_gram84_left_eq : splitChild? row27679Orientation.signs box27679_15_gram84_run0 0 0 1 7 (-112285605544921) false = box27679_15_gram84_left := by decide +kernel

def box27679_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram84_run0 0 0 1 7 (-112285605544921) true).map Grid.toRows)
def box27679_15_gram84_right : Option (Grid 12) := box27679_15_gram84_rightRows.map Grid.ofRows
theorem box27679_15_gram84_right_eq : splitChild? row27679Orientation.signs box27679_15_gram84_run0 0 0 1 7 (-112285605544921) true = box27679_15_gram84_right := by decide +kernel

def box27679_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram84_left.bind (run row27679Orientation.signs 2 0x32717531))).map Grid.toRows)
def box27679_15_gram85_run0 : Option (Grid 12) := box27679_15_gram85_run0Rows.map Grid.ofRows
theorem box27679_15_gram85_run0_eq : (box27679_15_gram84_left.bind (run row27679Orientation.signs 2 0x32717531)) = box27679_15_gram85_run0 := by decide +kernel

theorem box27679_15_gram85_run : box27679_15_gram84_left.bind (run row27679Orientation.signs 2 0x32717531) = box27679_15_gram85_run0 :=
  box27679_15_gram85_run0_eq

def box27679_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram85_run0 0 0 3 4 (154361643138759) false).map Grid.toRows)
def box27679_15_gram85_left : Option (Grid 12) := box27679_15_gram85_leftRows.map Grid.ofRows
theorem box27679_15_gram85_left_eq : splitChild? row27679Orientation.signs box27679_15_gram85_run0 0 0 3 4 (154361643138759) false = box27679_15_gram85_left := by decide +kernel

def box27679_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram85_run0 0 0 3 4 (154361643138759) true).map Grid.toRows)
def box27679_15_gram85_right : Option (Grid 12) := box27679_15_gram85_rightRows.map Grid.ofRows
theorem box27679_15_gram85_right_eq : splitChild? row27679Orientation.signs box27679_15_gram85_run0 0 0 3 4 (154361643138759) true = box27679_15_gram85_right := by decide +kernel

theorem box27679_15_gram106_run : box27679_15_gram84_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram84_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram84_right

def box27679_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram84_right 0 0 3 4 (154361643138759) false).map Grid.toRows)
def box27679_15_gram106_left : Option (Grid 12) := box27679_15_gram106_leftRows.map Grid.ofRows
theorem box27679_15_gram106_left_eq : splitChild? row27679Orientation.signs box27679_15_gram84_right 0 0 3 4 (154361643138759) false = box27679_15_gram106_left := by decide +kernel

def box27679_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram84_right 0 0 3 4 (154361643138759) true).map Grid.toRows)
def box27679_15_gram106_right : Option (Grid 12) := box27679_15_gram106_rightRows.map Grid.ofRows
theorem box27679_15_gram106_right_eq : splitChild? row27679Orientation.signs box27679_15_gram84_right 0 0 3 4 (154361643138759) true = box27679_15_gram106_right := by decide +kernel

def box27679_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram106_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_15_gram107_run0 : Option (Grid 12) := box27679_15_gram107_run0Rows.map Grid.ofRows
theorem box27679_15_gram107_run0_eq : (box27679_15_gram106_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_15_gram107_run0 := by decide +kernel

theorem box27679_15_gram107_run : box27679_15_gram106_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_15_gram107_run0 :=
  box27679_15_gram107_run0_eq

def box27679_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram107_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
def box27679_15_gram107_left : Option (Grid 12) := box27679_15_gram107_leftRows.map Grid.ofRows
theorem box27679_15_gram107_left_eq : splitChild? row27679Orientation.signs box27679_15_gram107_run0 0 0 1 7 (-104044682185789) false = box27679_15_gram107_left := by decide +kernel

def box27679_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram107_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
def box27679_15_gram107_right : Option (Grid 12) := box27679_15_gram107_rightRows.map Grid.ofRows
theorem box27679_15_gram107_right_eq : splitChild? row27679Orientation.signs box27679_15_gram107_run0 0 0 1 7 (-104044682185789) true = box27679_15_gram107_right := by decide +kernel

def box27679_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram107_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
def box27679_15_gram108_run0 : Option (Grid 12) := box27679_15_gram108_run0Rows.map Grid.ofRows
theorem box27679_15_gram108_run0_eq : (box27679_15_gram107_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_15_gram108_run0 := by decide +kernel

theorem box27679_15_gram108_run : box27679_15_gram107_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_15_gram108_run0 :=
  box27679_15_gram108_run0_eq

def box27679_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram108_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram108_left : Option (Grid 12) := box27679_15_gram108_leftRows.map Grid.ofRows
theorem box27679_15_gram108_left_eq : splitChild? row27679Orientation.signs box27679_15_gram108_run0 0 0 3 4 (149716616330681) false = box27679_15_gram108_left := by decide +kernel

def box27679_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram108_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram108_right : Option (Grid 12) := box27679_15_gram108_rightRows.map Grid.ofRows
theorem box27679_15_gram108_right_eq : splitChild? row27679Orientation.signs box27679_15_gram108_run0 0 0 3 4 (149716616330681) true = box27679_15_gram108_right := by decide +kernel

theorem box27679_15_gram123_run : box27679_15_gram107_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram107_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram107_right

def box27679_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram107_right 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram123_left : Option (Grid 12) := box27679_15_gram123_leftRows.map Grid.ofRows
theorem box27679_15_gram123_left_eq : splitChild? row27679Orientation.signs box27679_15_gram107_right 0 0 3 4 (149716616330681) false = box27679_15_gram123_left := by decide +kernel

def box27679_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram107_right 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram123_right : Option (Grid 12) := box27679_15_gram123_rightRows.map Grid.ofRows
theorem box27679_15_gram123_right_eq : splitChild? row27679Orientation.signs box27679_15_gram107_right 0 0 3 4 (149716616330681) true = box27679_15_gram123_right := by decide +kernel

def box27679_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram123_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
def box27679_15_gram135_run0 : Option (Grid 12) := box27679_15_gram135_run0Rows.map Grid.ofRows
theorem box27679_15_gram135_run0_eq : (box27679_15_gram123_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_15_gram135_run0 := by decide +kernel

theorem box27679_15_gram135_run : box27679_15_gram123_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_15_gram135_run0 :=
  box27679_15_gram135_run0_eq

def box27679_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram135_run0 0 0 1 7 (-99924220506223) false).map Grid.toRows)
def box27679_15_gram135_left : Option (Grid 12) := box27679_15_gram135_leftRows.map Grid.ofRows
theorem box27679_15_gram135_left_eq : splitChild? row27679Orientation.signs box27679_15_gram135_run0 0 0 1 7 (-99924220506223) false = box27679_15_gram135_left := by decide +kernel

def box27679_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram135_run0 0 0 1 7 (-99924220506223) true).map Grid.toRows)
def box27679_15_gram135_right : Option (Grid 12) := box27679_15_gram135_rightRows.map Grid.ofRows
theorem box27679_15_gram135_right_eq : splitChild? row27679Orientation.signs box27679_15_gram135_run0 0 0 1 7 (-99924220506223) true = box27679_15_gram135_right := by decide +kernel

def box27679_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram106_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_15_gram150_run0 : Option (Grid 12) := box27679_15_gram150_run0Rows.map Grid.ofRows
theorem box27679_15_gram150_run0_eq : (box27679_15_gram106_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_15_gram150_run0 := by decide +kernel

theorem box27679_15_gram150_run : box27679_15_gram106_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_15_gram150_run0 :=
  box27679_15_gram150_run0_eq

def box27679_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram150_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
def box27679_15_gram150_left : Option (Grid 12) := box27679_15_gram150_leftRows.map Grid.ofRows
theorem box27679_15_gram150_left_eq : splitChild? row27679Orientation.signs box27679_15_gram150_run0 0 0 1 7 (-104044682185789) false = box27679_15_gram150_left := by decide +kernel

def box27679_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram150_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
def box27679_15_gram150_right : Option (Grid 12) := box27679_15_gram150_rightRows.map Grid.ofRows
theorem box27679_15_gram150_right_eq : splitChild? row27679Orientation.signs box27679_15_gram150_run0 0 0 1 7 (-104044682185789) true = box27679_15_gram150_right := by decide +kernel

def box27679_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram150_left.bind (run row27679Orientation.signs 2 0x32717531))).map Grid.toRows)
def box27679_15_gram151_run0 : Option (Grid 12) := box27679_15_gram151_run0Rows.map Grid.ofRows
theorem box27679_15_gram151_run0_eq : (box27679_15_gram150_left.bind (run row27679Orientation.signs 2 0x32717531)) = box27679_15_gram151_run0 := by decide +kernel

theorem box27679_15_gram151_run : box27679_15_gram150_left.bind (run row27679Orientation.signs 2 0x32717531) = box27679_15_gram151_run0 :=
  box27679_15_gram151_run0_eq

def box27679_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram151_run0 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram151_left : Option (Grid 12) := box27679_15_gram151_leftRows.map Grid.ofRows
theorem box27679_15_gram151_left_eq : splitChild? row27679Orientation.signs box27679_15_gram151_run0 0 0 3 4 (159006669946837) false = box27679_15_gram151_left := by decide +kernel

def box27679_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram151_run0 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram151_right : Option (Grid 12) := box27679_15_gram151_rightRows.map Grid.ofRows
theorem box27679_15_gram151_right_eq : splitChild? row27679Orientation.signs box27679_15_gram151_run0 0 0 3 4 (159006669946837) true = box27679_15_gram151_right := by decide +kernel

theorem box27679_15_gram172_run : box27679_15_gram150_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram150_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram150_right

def box27679_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram150_right 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram172_left : Option (Grid 12) := box27679_15_gram172_leftRows.map Grid.ofRows
theorem box27679_15_gram172_left_eq : splitChild? row27679Orientation.signs box27679_15_gram150_right 0 0 3 4 (159006669946837) false = box27679_15_gram172_left := by decide +kernel

def box27679_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram150_right 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram172_right : Option (Grid 12) := box27679_15_gram172_rightRows.map Grid.ofRows
theorem box27679_15_gram172_right_eq : splitChild? row27679Orientation.signs box27679_15_gram150_right 0 0 3 4 (159006669946837) true = box27679_15_gram172_right := by decide +kernel

def box27679_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram172_left.bind (run row27679Orientation.signs 5 0x9831b193819398439143))).map Grid.toRows)
def box27679_15_gram173_run0 : Option (Grid 12) := box27679_15_gram173_run0Rows.map Grid.ofRows
theorem box27679_15_gram173_run0_eq : (box27679_15_gram172_left.bind (run row27679Orientation.signs 5 0x9831b193819398439143)) = box27679_15_gram173_run0 := by decide +kernel

theorem box27679_15_gram173_run : box27679_15_gram172_left.bind (run row27679Orientation.signs 5 0x9831b193819398439143) = box27679_15_gram173_run0 :=
  box27679_15_gram173_run0_eq

def box27679_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram173_run0 0 0 1 7 (-99924220506223) false).map Grid.toRows)
def box27679_15_gram173_left : Option (Grid 12) := box27679_15_gram173_leftRows.map Grid.ofRows
theorem box27679_15_gram173_left_eq : splitChild? row27679Orientation.signs box27679_15_gram173_run0 0 0 1 7 (-99924220506223) false = box27679_15_gram173_left := by decide +kernel

def box27679_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram173_run0 0 0 1 7 (-99924220506223) true).map Grid.toRows)
def box27679_15_gram173_right : Option (Grid 12) := box27679_15_gram173_rightRows.map Grid.ofRows
theorem box27679_15_gram173_right_eq : splitChild? row27679Orientation.signs box27679_15_gram173_run0 0 0 1 7 (-99924220506223) true = box27679_15_gram173_right := by decide +kernel

theorem box27679_15_gram200_run : box27679_15_gram46_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram46_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram46_right

def box27679_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram46_right 0 0 3 4 (163651696754916) false).map Grid.toRows)
def box27679_15_gram200_left : Option (Grid 12) := box27679_15_gram200_leftRows.map Grid.ofRows
theorem box27679_15_gram200_left_eq : splitChild? row27679Orientation.signs box27679_15_gram46_right 0 0 3 4 (163651696754916) false = box27679_15_gram200_left := by decide +kernel

def box27679_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram46_right 0 0 3 4 (163651696754916) true).map Grid.toRows)
def box27679_15_gram200_right : Option (Grid 12) := box27679_15_gram200_rightRows.map Grid.ofRows
theorem box27679_15_gram200_right_eq : splitChild? row27679Orientation.signs box27679_15_gram46_right 0 0 3 4 (163651696754916) true = box27679_15_gram200_right := by decide +kernel

def box27679_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram200_left.bind (run row27679Orientation.signs 2 0xb1939143))).map Grid.toRows)
def box27679_15_gram201_run0 : Option (Grid 12) := box27679_15_gram201_run0Rows.map Grid.ofRows
theorem box27679_15_gram201_run0_eq : (box27679_15_gram200_left.bind (run row27679Orientation.signs 2 0xb1939143)) = box27679_15_gram201_run0 := by decide +kernel

theorem box27679_15_gram201_run : box27679_15_gram200_left.bind (run row27679Orientation.signs 2 0xb1939143) = box27679_15_gram201_run0 :=
  box27679_15_gram201_run0_eq

def box27679_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram201_run0 0 0 1 7 (-62840065390130) false).map Grid.toRows)
def box27679_15_gram201_left : Option (Grid 12) := box27679_15_gram201_leftRows.map Grid.ofRows
theorem box27679_15_gram201_left_eq : splitChild? row27679Orientation.signs box27679_15_gram201_run0 0 0 1 7 (-62840065390130) false = box27679_15_gram201_left := by decide +kernel

def box27679_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram201_run0 0 0 1 7 (-62840065390130) true).map Grid.toRows)
def box27679_15_gram201_right : Option (Grid 12) := box27679_15_gram201_rightRows.map Grid.ofRows
theorem box27679_15_gram201_right_eq : splitChild? row27679Orientation.signs box27679_15_gram201_run0 0 0 1 7 (-62840065390130) true = box27679_15_gram201_right := by decide +kernel

theorem box27679_15_gram202_run : box27679_15_gram201_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram201_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram201_left

def box27679_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram201_left 0 0 3 4 (145071589522603) false).map Grid.toRows)
def box27679_15_gram202_left : Option (Grid 12) := box27679_15_gram202_leftRows.map Grid.ofRows
theorem box27679_15_gram202_left_eq : splitChild? row27679Orientation.signs box27679_15_gram201_left 0 0 3 4 (145071589522603) false = box27679_15_gram202_left := by decide +kernel

def box27679_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram201_left 0 0 3 4 (145071589522603) true).map Grid.toRows)
def box27679_15_gram202_right : Option (Grid 12) := box27679_15_gram202_rightRows.map Grid.ofRows
theorem box27679_15_gram202_right_eq : splitChild? row27679Orientation.signs box27679_15_gram201_left 0 0 3 4 (145071589522603) true = box27679_15_gram202_right := by decide +kernel

def box27679_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram202_left.bind (run row27679Orientation.signs 3 0xb19391435431))).map Grid.toRows)
def box27679_15_gram203_run0 : Option (Grid 12) := box27679_15_gram203_run0Rows.map Grid.ofRows
theorem box27679_15_gram203_run0_eq : (box27679_15_gram202_left.bind (run row27679Orientation.signs 3 0xb19391435431)) = box27679_15_gram203_run0 := by decide +kernel

theorem box27679_15_gram203_run : box27679_15_gram202_left.bind (run row27679Orientation.signs 3 0xb19391435431) = box27679_15_gram203_run0 :=
  box27679_15_gram203_run0_eq

def box27679_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram203_run0 0 0 1 7 (-79321912108394) false).map Grid.toRows)
def box27679_15_gram203_left : Option (Grid 12) := box27679_15_gram203_leftRows.map Grid.ofRows
theorem box27679_15_gram203_left_eq : splitChild? row27679Orientation.signs box27679_15_gram203_run0 0 0 1 7 (-79321912108394) false = box27679_15_gram203_left := by decide +kernel

def box27679_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram203_run0 0 0 1 7 (-79321912108394) true).map Grid.toRows)
def box27679_15_gram203_right : Option (Grid 12) := box27679_15_gram203_rightRows.map Grid.ofRows
theorem box27679_15_gram203_right_eq : splitChild? row27679Orientation.signs box27679_15_gram203_run0 0 0 1 7 (-79321912108394) true = box27679_15_gram203_right := by decide +kernel

theorem box27679_15_gram204_run : box27679_15_gram203_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram203_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram203_left

def box27679_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram203_left 0 0 3 4 (135781535906447) false).map Grid.toRows)
def box27679_15_gram204_left : Option (Grid 12) := box27679_15_gram204_leftRows.map Grid.ofRows
theorem box27679_15_gram204_left_eq : splitChild? row27679Orientation.signs box27679_15_gram203_left 0 0 3 4 (135781535906447) false = box27679_15_gram204_left := by decide +kernel

def box27679_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram203_left 0 0 3 4 (135781535906447) true).map Grid.toRows)
def box27679_15_gram204_right : Option (Grid 12) := box27679_15_gram204_rightRows.map Grid.ofRows
theorem box27679_15_gram204_right_eq : splitChild? row27679Orientation.signs box27679_15_gram203_left 0 0 3 4 (135781535906447) true = box27679_15_gram204_right := by decide +kernel

def box27679_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram204_left.bind (run row27679Orientation.signs 5 0x91439043804354314031))).map Grid.toRows)
def box27679_15_gram205_run0 : Option (Grid 12) := box27679_15_gram205_run0Rows.map Grid.ofRows
theorem box27679_15_gram205_run0_eq : (box27679_15_gram204_left.bind (run row27679Orientation.signs 5 0x91439043804354314031)) = box27679_15_gram205_run0 := by decide +kernel

theorem box27679_15_gram205_run : box27679_15_gram204_left.bind (run row27679Orientation.signs 5 0x91439043804354314031) = box27679_15_gram205_run0 :=
  box27679_15_gram205_run0_eq

def box27679_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram205_run0 0 0 1 7 (-87562835467526) false).map Grid.toRows)
def box27679_15_gram205_left : Option (Grid 12) := box27679_15_gram205_leftRows.map Grid.ofRows
theorem box27679_15_gram205_left_eq : splitChild? row27679Orientation.signs box27679_15_gram205_run0 0 0 1 7 (-87562835467526) false = box27679_15_gram205_left := by decide +kernel

def box27679_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram205_run0 0 0 1 7 (-87562835467526) true).map Grid.toRows)
def box27679_15_gram205_right : Option (Grid 12) := box27679_15_gram205_rightRows.map Grid.ofRows
theorem box27679_15_gram205_right_eq : splitChild? row27679Orientation.signs box27679_15_gram205_run0 0 0 1 7 (-87562835467526) true = box27679_15_gram205_right := by decide +kernel

def box27679_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram205_right.bind (run row27679Orientation.signs 32 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490a840a09575a3a973a073a4535471a387a490a8b775a3a0735043b7815471a097a387a087b18484717031a897a39781738073756398719571b741974173417041))).map Grid.toRows)
def box27679_15_gram211_run0 : Option (Grid 12) := box27679_15_gram211_run0Rows.map Grid.ofRows
theorem box27679_15_gram211_run0_eq : (box27679_15_gram205_right.bind (run row27679Orientation.signs 32 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490a840a09575a3a973a073a4535471a387a490a8b775a3a0735043b7815471a097a387a087b18484717031a897a39781738073756398719571b741974173417041)) = box27679_15_gram211_run0 := by decide +kernel

def box27679_15_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram211_run0.bind (run row27679Orientation.signs 32 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490))).map Grid.toRows)
def box27679_15_gram211_run32 : Option (Grid 12) := box27679_15_gram211_run32Rows.map Grid.ofRows
theorem box27679_15_gram211_run32_eq : (box27679_15_gram211_run0.bind (run row27679Orientation.signs 32 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490)) = box27679_15_gram211_run32 := by decide +kernel

def box27679_15_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram211_run32.bind (run row27679Orientation.signs 7 0x75a354715341a38775a354715341))).map Grid.toRows)
def box27679_15_gram211_run64 : Option (Grid 12) := box27679_15_gram211_run64Rows.map Grid.ofRows
theorem box27679_15_gram211_run64_eq : (box27679_15_gram211_run32.bind (run row27679Orientation.signs 7 0x75a354715341a38775a354715341)) = box27679_15_gram211_run64 := by decide +kernel

theorem box27679_15_gram211_run : box27679_15_gram205_right.bind (run row27679Orientation.signs 71 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490a840a09575a3a973a073a4535471a387a490a8b775a3a0735043b7815471a097a387a087b18484717031a897a39781738073756398719571b741974173417041) = box27679_15_gram211_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490a840a09575a3a973a073a4535471a387a490a8b775a3a0735043b7815471a097a387a087b18484717031a897a39781738073756398719571b741974173417041 box27679_15_gram211_run0_eq (run_from_eq row27679Orientation.signs 32 7 0x75a354715341a38775a354715341a840a387a09575a3a973a45354715341a490a840a387a09575a3a973a073a4535471a490a840a387a09575a3a973a073a4535341a840a387a45354715341a490 box27679_15_gram211_run32_eq (box27679_15_gram211_run64_eq))

def box27679_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram211_run64 0 0 3 4 (131136509098369) false).map Grid.toRows)
def box27679_15_gram211_left : Option (Grid 12) := box27679_15_gram211_leftRows.map Grid.ofRows
theorem box27679_15_gram211_left_eq : splitChild? row27679Orientation.signs box27679_15_gram211_run64 0 0 3 4 (131136509098369) false = box27679_15_gram211_left := by decide +kernel

def box27679_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram211_run64 0 0 3 4 (131136509098369) true).map Grid.toRows)
def box27679_15_gram211_right : Option (Grid 12) := box27679_15_gram211_rightRows.map Grid.ofRows
theorem box27679_15_gram211_right_eq : splitChild? row27679Orientation.signs box27679_15_gram211_run64 0 0 3 4 (131136509098369) true = box27679_15_gram211_right := by decide +kernel

def box27679_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram211_right.bind (run row27679Orientation.signs 24 0x75a38193987398719741a840a1976197a387a187a095a174b193a9738173807398439143904380438571734170414031))).map Grid.toRows)
def box27679_15_gram215_run0 : Option (Grid 12) := box27679_15_gram215_run0Rows.map Grid.ofRows
theorem box27679_15_gram215_run0_eq : (box27679_15_gram211_right.bind (run row27679Orientation.signs 24 0x75a38193987398719741a840a1976197a387a187a095a174b193a9738173807398439143904380438571734170414031)) = box27679_15_gram215_run0 := by decide +kernel

theorem box27679_15_gram215_run : box27679_15_gram211_right.bind (run row27679Orientation.signs 24 0x75a38193987398719741a840a1976197a387a187a095a174b193a9738173807398439143904380438571734170414031) = box27679_15_gram215_run0 :=
  box27679_15_gram215_run0_eq

def box27679_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram215_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
def box27679_15_gram215_left : Option (Grid 12) := box27679_15_gram215_leftRows.map Grid.ofRows
theorem box27679_15_gram215_left_eq : splitChild? row27679Orientation.signs box27679_15_gram215_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram215_left := by decide +kernel

def box27679_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram215_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
def box27679_15_gram215_right : Option (Grid 12) := box27679_15_gram215_rightRows.map Grid.ofRows
theorem box27679_15_gram215_right_eq : splitChild? row27679Orientation.signs box27679_15_gram215_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram215_right := by decide +kernel

def box27679_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram204_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_15_gram222_run0 : Option (Grid 12) := box27679_15_gram222_run0Rows.map Grid.ofRows
theorem box27679_15_gram222_run0_eq : (box27679_15_gram204_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_15_gram222_run0 := by decide +kernel

theorem box27679_15_gram222_run : box27679_15_gram204_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_15_gram222_run0 :=
  box27679_15_gram222_run0_eq

def box27679_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram222_run0 0 0 1 7 (-87562835467526) false).map Grid.toRows)
def box27679_15_gram222_left : Option (Grid 12) := box27679_15_gram222_leftRows.map Grid.ofRows
theorem box27679_15_gram222_left_eq : splitChild? row27679Orientation.signs box27679_15_gram222_run0 0 0 1 7 (-87562835467526) false = box27679_15_gram222_left := by decide +kernel

def box27679_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram222_run0 0 0 1 7 (-87562835467526) true).map Grid.toRows)
def box27679_15_gram222_right : Option (Grid 12) := box27679_15_gram222_rightRows.map Grid.ofRows
theorem box27679_15_gram222_right_eq : splitChild? row27679Orientation.signs box27679_15_gram222_run0 0 0 1 7 (-87562835467526) true = box27679_15_gram222_right := by decide +kernel

def box27679_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram222_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
def box27679_15_gram223_run0 : Option (Grid 12) := box27679_15_gram223_run0Rows.map Grid.ofRows
theorem box27679_15_gram223_run0_eq : (box27679_15_gram222_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_15_gram223_run0 := by decide +kernel

theorem box27679_15_gram223_run : box27679_15_gram222_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_15_gram223_run0 :=
  box27679_15_gram223_run0_eq

def box27679_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram223_run0 0 0 3 4 (140426562714525) false).map Grid.toRows)
def box27679_15_gram223_left : Option (Grid 12) := box27679_15_gram223_leftRows.map Grid.ofRows
theorem box27679_15_gram223_left_eq : splitChild? row27679Orientation.signs box27679_15_gram223_run0 0 0 3 4 (140426562714525) false = box27679_15_gram223_left := by decide +kernel

def box27679_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram223_run0 0 0 3 4 (140426562714525) true).map Grid.toRows)
def box27679_15_gram223_right : Option (Grid 12) := box27679_15_gram223_rightRows.map Grid.ofRows
theorem box27679_15_gram223_right_eq : splitChild? row27679Orientation.signs box27679_15_gram223_run0 0 0 3 4 (140426562714525) true = box27679_15_gram223_right := by decide +kernel

def box27679_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram223_left.bind (run row27679Orientation.signs 16 0x75a3a973a387a897a39798715471974181739143904380437541734154314031))).map Grid.toRows)
def box27679_15_gram224_run0 : Option (Grid 12) := box27679_15_gram224_run0Rows.map Grid.ofRows
theorem box27679_15_gram224_run0_eq : (box27679_15_gram223_left.bind (run row27679Orientation.signs 16 0x75a3a973a387a897a39798715471974181739143904380437541734154314031)) = box27679_15_gram224_run0 := by decide +kernel

theorem box27679_15_gram224_run : box27679_15_gram223_left.bind (run row27679Orientation.signs 16 0x75a3a973a387a897a39798715471974181739143904380437541734154314031) = box27679_15_gram224_run0 :=
  box27679_15_gram224_run0_eq

def box27679_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram224_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
def box27679_15_gram224_left : Option (Grid 12) := box27679_15_gram224_leftRows.map Grid.ofRows
theorem box27679_15_gram224_left_eq : splitChild? row27679Orientation.signs box27679_15_gram224_run0 0 0 1 7 (-91683297147092) false = box27679_15_gram224_left := by decide +kernel

def box27679_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram224_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
def box27679_15_gram224_right : Option (Grid 12) := box27679_15_gram224_rightRows.map Grid.ofRows
theorem box27679_15_gram224_right_eq : splitChild? row27679Orientation.signs box27679_15_gram224_run0 0 0 1 7 (-91683297147092) true = box27679_15_gram224_right := by decide +kernel

def box27679_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram223_right.bind (run row27679Orientation.signs 10 0xa397a38782719741b38481739143904373414031))).map Grid.toRows)
def box27679_15_gram233_run0 : Option (Grid 12) := box27679_15_gram233_run0Rows.map Grid.ofRows
theorem box27679_15_gram233_run0_eq : (box27679_15_gram223_right.bind (run row27679Orientation.signs 10 0xa397a38782719741b38481739143904373414031)) = box27679_15_gram233_run0 := by decide +kernel

theorem box27679_15_gram233_run : box27679_15_gram223_right.bind (run row27679Orientation.signs 10 0xa397a38782719741b38481739143904373414031) = box27679_15_gram233_run0 :=
  box27679_15_gram233_run0_eq

def box27679_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram233_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
def box27679_15_gram233_left : Option (Grid 12) := box27679_15_gram233_leftRows.map Grid.ofRows
theorem box27679_15_gram233_left_eq : splitChild? row27679Orientation.signs box27679_15_gram233_run0 0 0 1 7 (-91683297147092) false = box27679_15_gram233_left := by decide +kernel

def box27679_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram233_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
def box27679_15_gram233_right : Option (Grid 12) := box27679_15_gram233_rightRows.map Grid.ofRows
theorem box27679_15_gram233_right_eq : splitChild? row27679Orientation.signs box27679_15_gram233_run0 0 0 1 7 (-91683297147092) true = box27679_15_gram233_right := by decide +kernel

theorem box27679_15_gram248_run : box27679_15_gram222_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram222_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram222_right

def box27679_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram222_right 0 0 3 4 (140426562714525) false).map Grid.toRows)
def box27679_15_gram248_left : Option (Grid 12) := box27679_15_gram248_leftRows.map Grid.ofRows
theorem box27679_15_gram248_left_eq : splitChild? row27679Orientation.signs box27679_15_gram222_right 0 0 3 4 (140426562714525) false = box27679_15_gram248_left := by decide +kernel

def box27679_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram222_right 0 0 3 4 (140426562714525) true).map Grid.toRows)
def box27679_15_gram248_right : Option (Grid 12) := box27679_15_gram248_rightRows.map Grid.ofRows
theorem box27679_15_gram248_right_eq : splitChild? row27679Orientation.signs box27679_15_gram222_right 0 0 3 4 (140426562714525) true = box27679_15_gram248_right := by decide +kernel

def box27679_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram248_left.bind (run row27679Orientation.signs 21 0xa8959571857175a3a973a387a897a397b69198719741b193817361737653984391439043804373414031))).map Grid.toRows)
def box27679_15_gram249_run0 : Option (Grid 12) := box27679_15_gram249_run0Rows.map Grid.ofRows
theorem box27679_15_gram249_run0_eq : (box27679_15_gram248_left.bind (run row27679Orientation.signs 21 0xa8959571857175a3a973a387a897a397b69198719741b193817361737653984391439043804373414031)) = box27679_15_gram249_run0 := by decide +kernel

theorem box27679_15_gram249_run : box27679_15_gram248_left.bind (run row27679Orientation.signs 21 0xa8959571857175a3a973a387a897a397b69198719741b193817361737653984391439043804373414031) = box27679_15_gram249_run0 :=
  box27679_15_gram249_run0_eq

def box27679_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram249_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
def box27679_15_gram249_left : Option (Grid 12) := box27679_15_gram249_leftRows.map Grid.ofRows
theorem box27679_15_gram249_left_eq : splitChild? row27679Orientation.signs box27679_15_gram249_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram249_left := by decide +kernel

def box27679_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram249_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
def box27679_15_gram249_right : Option (Grid 12) := box27679_15_gram249_rightRows.map Grid.ofRows
theorem box27679_15_gram249_right_eq : splitChild? row27679Orientation.signs box27679_15_gram249_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram249_right := by decide +kernel

def box27679_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram203_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_15_gram279_run0 : Option (Grid 12) := box27679_15_gram279_run0Rows.map Grid.ofRows
theorem box27679_15_gram279_run0_eq : (box27679_15_gram203_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_15_gram279_run0 := by decide +kernel

theorem box27679_15_gram279_run : box27679_15_gram203_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_15_gram279_run0 :=
  box27679_15_gram279_run0_eq

def box27679_15_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram279_run0 0 0 3 4 (135781535906447) false).map Grid.toRows)
def box27679_15_gram279_left : Option (Grid 12) := box27679_15_gram279_leftRows.map Grid.ofRows
theorem box27679_15_gram279_left_eq : splitChild? row27679Orientation.signs box27679_15_gram279_run0 0 0 3 4 (135781535906447) false = box27679_15_gram279_left := by decide +kernel

def box27679_15_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram279_run0 0 0 3 4 (135781535906447) true).map Grid.toRows)
def box27679_15_gram279_right : Option (Grid 12) := box27679_15_gram279_rightRows.map Grid.ofRows
theorem box27679_15_gram279_right_eq : splitChild? row27679Orientation.signs box27679_15_gram279_run0 0 0 3 4 (135781535906447) true = box27679_15_gram279_right := by decide +kernel

def box27679_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram279_left.bind (run row27679Orientation.signs 6 0xb19398439143904373414031))).map Grid.toRows)
def box27679_15_gram280_run0 : Option (Grid 12) := box27679_15_gram280_run0Rows.map Grid.ofRows
theorem box27679_15_gram280_run0_eq : (box27679_15_gram279_left.bind (run row27679Orientation.signs 6 0xb19398439143904373414031)) = box27679_15_gram280_run0 := by decide +kernel

theorem box27679_15_gram280_run : box27679_15_gram279_left.bind (run row27679Orientation.signs 6 0xb19398439143904373414031) = box27679_15_gram280_run0 :=
  box27679_15_gram280_run0_eq

def box27679_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram280_run0 0 0 1 7 (-71080988749262) false).map Grid.toRows)
def box27679_15_gram280_left : Option (Grid 12) := box27679_15_gram280_leftRows.map Grid.ofRows
theorem box27679_15_gram280_left_eq : splitChild? row27679Orientation.signs box27679_15_gram280_run0 0 0 1 7 (-71080988749262) false = box27679_15_gram280_left := by decide +kernel

def box27679_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram280_run0 0 0 1 7 (-71080988749262) true).map Grid.toRows)
def box27679_15_gram280_right : Option (Grid 12) := box27679_15_gram280_rightRows.map Grid.ofRows
theorem box27679_15_gram280_right_eq : splitChild? row27679Orientation.signs box27679_15_gram280_run0 0 0 1 7 (-71080988749262) true = box27679_15_gram280_right := by decide +kernel

def box27679_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram280_left.bind (run row27679Orientation.signs 25 0x75a3a395a9735341a387a895547185ba75a3a973b5718571a387a8b775a3b781987185317031a397a3878173957197417341))).map Grid.toRows)
def box27679_15_gram281_run0 : Option (Grid 12) := box27679_15_gram281_run0Rows.map Grid.ofRows
theorem box27679_15_gram281_run0_eq : (box27679_15_gram280_left.bind (run row27679Orientation.signs 25 0x75a3a395a9735341a387a895547185ba75a3a973b5718571a387a8b775a3b781987185317031a397a3878173957197417341)) = box27679_15_gram281_run0 := by decide +kernel

theorem box27679_15_gram281_run : box27679_15_gram280_left.bind (run row27679Orientation.signs 25 0x75a3a395a9735341a387a895547185ba75a3a973b5718571a387a8b775a3b781987185317031a397a3878173957197417341) = box27679_15_gram281_run0 :=
  box27679_15_gram281_run0_eq

def box27679_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram281_run0 0 0 3 4 (131136509098369) false).map Grid.toRows)
def box27679_15_gram281_left : Option (Grid 12) := box27679_15_gram281_leftRows.map Grid.ofRows
theorem box27679_15_gram281_left_eq : splitChild? row27679Orientation.signs box27679_15_gram281_run0 0 0 3 4 (131136509098369) false = box27679_15_gram281_left := by decide +kernel

def box27679_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram281_run0 0 0 3 4 (131136509098369) true).map Grid.toRows)
def box27679_15_gram281_right : Option (Grid 12) := box27679_15_gram281_rightRows.map Grid.ofRows
theorem box27679_15_gram281_right_eq : splitChild? row27679Orientation.signs box27679_15_gram281_run0 0 0 3 4 (131136509098369) true = box27679_15_gram281_right := by decide +kernel

def box27679_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram279_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
def box27679_15_gram297_run0 : Option (Grid 12) := box27679_15_gram297_run0Rows.map Grid.ofRows
theorem box27679_15_gram297_run0_eq : (box27679_15_gram279_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_15_gram297_run0 := by decide +kernel

theorem box27679_15_gram297_run : box27679_15_gram279_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_15_gram297_run0 :=
  box27679_15_gram297_run0_eq

def box27679_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram297_run0 0 0 1 7 (-71080988749262) false).map Grid.toRows)
def box27679_15_gram297_left : Option (Grid 12) := box27679_15_gram297_leftRows.map Grid.ofRows
theorem box27679_15_gram297_left_eq : splitChild? row27679Orientation.signs box27679_15_gram297_run0 0 0 1 7 (-71080988749262) false = box27679_15_gram297_left := by decide +kernel

def box27679_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram297_run0 0 0 1 7 (-71080988749262) true).map Grid.toRows)
def box27679_15_gram297_right : Option (Grid 12) := box27679_15_gram297_rightRows.map Grid.ofRows
theorem box27679_15_gram297_right_eq : splitChild? row27679Orientation.signs box27679_15_gram297_run0 0 0 1 7 (-71080988749262) true = box27679_15_gram297_right := by decide +kernel

def box27679_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram297_left.bind (run row27679Orientation.signs 3 0x703176537341))).map Grid.toRows)
def box27679_15_gram298_run0 : Option (Grid 12) := box27679_15_gram298_run0Rows.map Grid.ofRows
theorem box27679_15_gram298_run0_eq : (box27679_15_gram297_left.bind (run row27679Orientation.signs 3 0x703176537341)) = box27679_15_gram298_run0 := by decide +kernel

theorem box27679_15_gram298_run : box27679_15_gram297_left.bind (run row27679Orientation.signs 3 0x703176537341) = box27679_15_gram298_run0 :=
  box27679_15_gram298_run0_eq

def box27679_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram298_run0 0 0 3 4 (140426562714525) false).map Grid.toRows)
def box27679_15_gram298_left : Option (Grid 12) := box27679_15_gram298_leftRows.map Grid.ofRows
theorem box27679_15_gram298_left_eq : splitChild? row27679Orientation.signs box27679_15_gram298_run0 0 0 3 4 (140426562714525) false = box27679_15_gram298_left := by decide +kernel

def box27679_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram298_run0 0 0 3 4 (140426562714525) true).map Grid.toRows)
def box27679_15_gram298_right : Option (Grid 12) := box27679_15_gram298_rightRows.map Grid.ofRows
theorem box27679_15_gram298_right_eq : splitChild? row27679Orientation.signs box27679_15_gram298_run0 0 0 3 4 (140426562714525) true = box27679_15_gram298_right := by decide +kernel

def box27679_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram297_right.bind (run row27679Orientation.signs 13 0xa387a8b4a4715471a1877031a8b7a397a1977653b78197417341))).map Grid.toRows)
def box27679_15_gram325_run0 : Option (Grid 12) := box27679_15_gram325_run0Rows.map Grid.ofRows
theorem box27679_15_gram325_run0_eq : (box27679_15_gram297_right.bind (run row27679Orientation.signs 13 0xa387a8b4a4715471a1877031a8b7a397a1977653b78197417341)) = box27679_15_gram325_run0 := by decide +kernel

theorem box27679_15_gram325_run : box27679_15_gram297_right.bind (run row27679Orientation.signs 13 0xa387a8b4a4715471a1877031a8b7a397a1977653b78197417341) = box27679_15_gram325_run0 :=
  box27679_15_gram325_run0_eq

def box27679_15_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram325_run0 0 0 3 4 (140426562714525) false).map Grid.toRows)
def box27679_15_gram325_left : Option (Grid 12) := box27679_15_gram325_leftRows.map Grid.ofRows
theorem box27679_15_gram325_left_eq : splitChild? row27679Orientation.signs box27679_15_gram325_run0 0 0 3 4 (140426562714525) false = box27679_15_gram325_left := by decide +kernel

def box27679_15_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram325_run0 0 0 3 4 (140426562714525) true).map Grid.toRows)
def box27679_15_gram325_right : Option (Grid 12) := box27679_15_gram325_rightRows.map Grid.ofRows
theorem box27679_15_gram325_right_eq : splitChild? row27679Orientation.signs box27679_15_gram325_run0 0 0 3 4 (140426562714525) true = box27679_15_gram325_right := by decide +kernel

def box27679_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram202_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_15_gram344_run0 : Option (Grid 12) := box27679_15_gram344_run0Rows.map Grid.ofRows
theorem box27679_15_gram344_run0_eq : (box27679_15_gram202_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_15_gram344_run0 := by decide +kernel

theorem box27679_15_gram344_run : box27679_15_gram202_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_15_gram344_run0 :=
  box27679_15_gram344_run0_eq

def box27679_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_run0 0 0 1 7 (-79321912108394) false).map Grid.toRows)
def box27679_15_gram344_left : Option (Grid 12) := box27679_15_gram344_leftRows.map Grid.ofRows
theorem box27679_15_gram344_left_eq : splitChild? row27679Orientation.signs box27679_15_gram344_run0 0 0 1 7 (-79321912108394) false = box27679_15_gram344_left := by decide +kernel

def box27679_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_run0 0 0 1 7 (-79321912108394) true).map Grid.toRows)
def box27679_15_gram344_right : Option (Grid 12) := box27679_15_gram344_rightRows.map Grid.ofRows
theorem box27679_15_gram344_right_eq : splitChild? row27679Orientation.signs box27679_15_gram344_run0 0 0 1 7 (-79321912108394) true = box27679_15_gram344_right := by decide +kernel

theorem box27679_15_gram345_run : box27679_15_gram344_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram344_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram344_left

def box27679_15_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_left 0 0 3 4 (154361643138759) false).map Grid.toRows)
def box27679_15_gram345_left : Option (Grid 12) := box27679_15_gram345_leftRows.map Grid.ofRows
theorem box27679_15_gram345_left_eq : splitChild? row27679Orientation.signs box27679_15_gram344_left 0 0 3 4 (154361643138759) false = box27679_15_gram345_left := by decide +kernel

def box27679_15_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_left 0 0 3 4 (154361643138759) true).map Grid.toRows)
def box27679_15_gram345_right : Option (Grid 12) := box27679_15_gram345_rightRows.map Grid.ofRows
theorem box27679_15_gram345_right_eq : splitChild? row27679Orientation.signs box27679_15_gram344_left 0 0 3 4 (154361643138759) true = box27679_15_gram345_right := by decide +kernel

def box27679_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram345_left.bind (run row27679Orientation.signs 3 0xb741b1939143))).map Grid.toRows)
def box27679_15_gram346_run0 : Option (Grid 12) := box27679_15_gram346_run0Rows.map Grid.ofRows
theorem box27679_15_gram346_run0_eq : (box27679_15_gram345_left.bind (run row27679Orientation.signs 3 0xb741b1939143)) = box27679_15_gram346_run0 := by decide +kernel

theorem box27679_15_gram346_run : box27679_15_gram345_left.bind (run row27679Orientation.signs 3 0xb741b1939143) = box27679_15_gram346_run0 :=
  box27679_15_gram346_run0_eq

def box27679_15_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram346_run0 0 0 1 7 (-87562835467526) false).map Grid.toRows)
def box27679_15_gram346_left : Option (Grid 12) := box27679_15_gram346_leftRows.map Grid.ofRows
theorem box27679_15_gram346_left_eq : splitChild? row27679Orientation.signs box27679_15_gram346_run0 0 0 1 7 (-87562835467526) false = box27679_15_gram346_left := by decide +kernel

def box27679_15_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram346_run0 0 0 1 7 (-87562835467526) true).map Grid.toRows)
def box27679_15_gram346_right : Option (Grid 12) := box27679_15_gram346_rightRows.map Grid.ofRows
theorem box27679_15_gram346_right_eq : splitChild? row27679Orientation.signs box27679_15_gram346_run0 0 0 1 7 (-87562835467526) true = box27679_15_gram346_right := by decide +kernel

theorem box27679_15_gram347_run : box27679_15_gram346_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram346_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram346_left

def box27679_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram346_left 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram347_left : Option (Grid 12) := box27679_15_gram347_leftRows.map Grid.ofRows
theorem box27679_15_gram347_left_eq : splitChild? row27679Orientation.signs box27679_15_gram346_left 0 0 3 4 (149716616330681) false = box27679_15_gram347_left := by decide +kernel

def box27679_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram346_left 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram347_right : Option (Grid 12) := box27679_15_gram347_rightRows.map Grid.ofRows
theorem box27679_15_gram347_right_eq : splitChild? row27679Orientation.signs box27679_15_gram346_left 0 0 3 4 (149716616330681) true = box27679_15_gram347_right := by decide +kernel

def box27679_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram347_left.bind (run row27679Orientation.signs 7 0x8193984391439043804364314031))).map Grid.toRows)
def box27679_15_gram348_run0 : Option (Grid 12) := box27679_15_gram348_run0Rows.map Grid.ofRows
theorem box27679_15_gram348_run0_eq : (box27679_15_gram347_left.bind (run row27679Orientation.signs 7 0x8193984391439043804364314031)) = box27679_15_gram348_run0 := by decide +kernel

theorem box27679_15_gram348_run : box27679_15_gram347_left.bind (run row27679Orientation.signs 7 0x8193984391439043804364314031) = box27679_15_gram348_run0 :=
  box27679_15_gram348_run0_eq

def box27679_15_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram348_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
def box27679_15_gram348_left : Option (Grid 12) := box27679_15_gram348_leftRows.map Grid.ofRows
theorem box27679_15_gram348_left_eq : splitChild? row27679Orientation.signs box27679_15_gram348_run0 0 0 1 7 (-91683297147092) false = box27679_15_gram348_left := by decide +kernel

def box27679_15_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram348_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
def box27679_15_gram348_right : Option (Grid 12) := box27679_15_gram348_rightRows.map Grid.ofRows
theorem box27679_15_gram348_right_eq : splitChild? row27679Orientation.signs box27679_15_gram348_run0 0 0 1 7 (-91683297147092) true = box27679_15_gram348_right := by decide +kernel

def box27679_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram347_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
def box27679_15_gram363_run0 : Option (Grid 12) := box27679_15_gram363_run0Rows.map Grid.ofRows
theorem box27679_15_gram363_run0_eq : (box27679_15_gram347_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_15_gram363_run0 := by decide +kernel

theorem box27679_15_gram363_run : box27679_15_gram347_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_15_gram363_run0 :=
  box27679_15_gram363_run0_eq

def box27679_15_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram363_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
def box27679_15_gram363_left : Option (Grid 12) := box27679_15_gram363_leftRows.map Grid.ofRows
theorem box27679_15_gram363_left_eq : splitChild? row27679Orientation.signs box27679_15_gram363_run0 0 0 1 7 (-91683297147092) false = box27679_15_gram363_left := by decide +kernel

def box27679_15_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram363_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
def box27679_15_gram363_right : Option (Grid 12) := box27679_15_gram363_rightRows.map Grid.ofRows
theorem box27679_15_gram363_right_eq : splitChild? row27679Orientation.signs box27679_15_gram363_run0 0 0 1 7 (-91683297147092) true = box27679_15_gram363_right := by decide +kernel

def box27679_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram346_right.bind (run row27679Orientation.signs 1 0x7653))).map Grid.toRows)
def box27679_15_gram378_run0 : Option (Grid 12) := box27679_15_gram378_run0Rows.map Grid.ofRows
theorem box27679_15_gram378_run0_eq : (box27679_15_gram346_right.bind (run row27679Orientation.signs 1 0x7653)) = box27679_15_gram378_run0 := by decide +kernel

theorem box27679_15_gram378_run : box27679_15_gram346_right.bind (run row27679Orientation.signs 1 0x7653) = box27679_15_gram378_run0 :=
  box27679_15_gram378_run0_eq

def box27679_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram378_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram378_left : Option (Grid 12) := box27679_15_gram378_leftRows.map Grid.ofRows
theorem box27679_15_gram378_left_eq : splitChild? row27679Orientation.signs box27679_15_gram378_run0 0 0 3 4 (149716616330681) false = box27679_15_gram378_left := by decide +kernel

def box27679_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram378_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram378_right : Option (Grid 12) := box27679_15_gram378_rightRows.map Grid.ofRows
theorem box27679_15_gram378_right_eq : splitChild? row27679Orientation.signs box27679_15_gram378_run0 0 0 3 4 (149716616330681) true = box27679_15_gram378_right := by decide +kernel

def box27679_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram378_right.bind (run row27679Orientation.signs 3 0x819398439143))).map Grid.toRows)
def box27679_15_gram394_run0 : Option (Grid 12) := box27679_15_gram394_run0Rows.map Grid.ofRows
theorem box27679_15_gram394_run0_eq : (box27679_15_gram378_right.bind (run row27679Orientation.signs 3 0x819398439143)) = box27679_15_gram394_run0 := by decide +kernel

theorem box27679_15_gram394_run : box27679_15_gram378_right.bind (run row27679Orientation.signs 3 0x819398439143) = box27679_15_gram394_run0 :=
  box27679_15_gram394_run0_eq

def box27679_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram394_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
def box27679_15_gram394_left : Option (Grid 12) := box27679_15_gram394_leftRows.map Grid.ofRows
theorem box27679_15_gram394_left_eq : splitChild? row27679Orientation.signs box27679_15_gram394_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram394_left := by decide +kernel

def box27679_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram394_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
def box27679_15_gram394_right : Option (Grid 12) := box27679_15_gram394_rightRows.map Grid.ofRows
theorem box27679_15_gram394_right_eq : splitChild? row27679Orientation.signs box27679_15_gram394_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram394_right := by decide +kernel

theorem box27679_15_gram409_run : box27679_15_gram345_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram345_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram345_right

def box27679_15_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram345_right 0 0 1 7 (-87562835467526) false).map Grid.toRows)
def box27679_15_gram409_left : Option (Grid 12) := box27679_15_gram409_leftRows.map Grid.ofRows
theorem box27679_15_gram409_left_eq : splitChild? row27679Orientation.signs box27679_15_gram345_right 0 0 1 7 (-87562835467526) false = box27679_15_gram409_left := by decide +kernel

def box27679_15_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram345_right 0 0 1 7 (-87562835467526) true).map Grid.toRows)
def box27679_15_gram409_right : Option (Grid 12) := box27679_15_gram409_rightRows.map Grid.ofRows
theorem box27679_15_gram409_right_eq : splitChild? row27679Orientation.signs box27679_15_gram345_right 0 0 1 7 (-87562835467526) true = box27679_15_gram409_right := by decide +kernel

theorem box27679_15_gram410_run : box27679_15_gram409_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram409_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram409_left

def box27679_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram409_left 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram410_left : Option (Grid 12) := box27679_15_gram410_leftRows.map Grid.ofRows
theorem box27679_15_gram410_left_eq : splitChild? row27679Orientation.signs box27679_15_gram409_left 0 0 3 4 (159006669946837) false = box27679_15_gram410_left := by decide +kernel

def box27679_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram409_left 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram410_right : Option (Grid 12) := box27679_15_gram410_rightRows.map Grid.ofRows
theorem box27679_15_gram410_right_eq : splitChild? row27679Orientation.signs box27679_15_gram409_left 0 0 3 4 (159006669946837) true = box27679_15_gram410_right := by decide +kernel

theorem box27679_15_gram437_run : box27679_15_gram409_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram409_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram409_right

def box27679_15_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram409_right 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram437_left : Option (Grid 12) := box27679_15_gram437_leftRows.map Grid.ofRows
theorem box27679_15_gram437_left_eq : splitChild? row27679Orientation.signs box27679_15_gram409_right 0 0 3 4 (159006669946837) false = box27679_15_gram437_left := by decide +kernel

def box27679_15_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram409_right 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram437_right : Option (Grid 12) := box27679_15_gram437_rightRows.map Grid.ofRows
theorem box27679_15_gram437_right_eq : splitChild? row27679Orientation.signs box27679_15_gram409_right 0 0 3 4 (159006669946837) true = box27679_15_gram437_right := by decide +kernel

def box27679_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram437_left.bind (run row27679Orientation.signs 4 0x9831819398439143))).map Grid.toRows)
def box27679_15_gram438_run0 : Option (Grid 12) := box27679_15_gram438_run0Rows.map Grid.ofRows
theorem box27679_15_gram438_run0_eq : (box27679_15_gram437_left.bind (run row27679Orientation.signs 4 0x9831819398439143)) = box27679_15_gram438_run0 := by decide +kernel

theorem box27679_15_gram438_run : box27679_15_gram437_left.bind (run row27679Orientation.signs 4 0x9831819398439143) = box27679_15_gram438_run0 :=
  box27679_15_gram438_run0_eq

def box27679_15_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram438_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
def box27679_15_gram438_left : Option (Grid 12) := box27679_15_gram438_leftRows.map Grid.ofRows
theorem box27679_15_gram438_left_eq : splitChild? row27679Orientation.signs box27679_15_gram438_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram438_left := by decide +kernel

def box27679_15_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram438_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
def box27679_15_gram438_right : Option (Grid 12) := box27679_15_gram438_rightRows.map Grid.ofRows
theorem box27679_15_gram438_right_eq : splitChild? row27679Orientation.signs box27679_15_gram438_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram438_right := by decide +kernel

theorem box27679_15_gram464_run : box27679_15_gram344_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram344_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram344_right

def box27679_15_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_right 0 0 3 4 (154361643138759) false).map Grid.toRows)
def box27679_15_gram464_left : Option (Grid 12) := box27679_15_gram464_leftRows.map Grid.ofRows
theorem box27679_15_gram464_left_eq : splitChild? row27679Orientation.signs box27679_15_gram344_right 0 0 3 4 (154361643138759) false = box27679_15_gram464_left := by decide +kernel

def box27679_15_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram344_right 0 0 3 4 (154361643138759) true).map Grid.toRows)
def box27679_15_gram464_right : Option (Grid 12) := box27679_15_gram464_rightRows.map Grid.ofRows
theorem box27679_15_gram464_right_eq : splitChild? row27679Orientation.signs box27679_15_gram344_right 0 0 3 4 (154361643138759) true = box27679_15_gram464_right := by decide +kernel

def box27679_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram464_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_15_gram465_run0 : Option (Grid 12) := box27679_15_gram465_run0Rows.map Grid.ofRows
theorem box27679_15_gram465_run0_eq : (box27679_15_gram464_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_15_gram465_run0 := by decide +kernel

theorem box27679_15_gram465_run : box27679_15_gram464_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_15_gram465_run0 :=
  box27679_15_gram465_run0_eq

def box27679_15_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram465_run0 0 0 1 7 (-71080988749262) false).map Grid.toRows)
def box27679_15_gram465_left : Option (Grid 12) := box27679_15_gram465_leftRows.map Grid.ofRows
theorem box27679_15_gram465_left_eq : splitChild? row27679Orientation.signs box27679_15_gram465_run0 0 0 1 7 (-71080988749262) false = box27679_15_gram465_left := by decide +kernel

def box27679_15_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram465_run0 0 0 1 7 (-71080988749262) true).map Grid.toRows)
def box27679_15_gram465_right : Option (Grid 12) := box27679_15_gram465_rightRows.map Grid.ofRows
theorem box27679_15_gram465_right_eq : splitChild? row27679Orientation.signs box27679_15_gram465_run0 0 0 1 7 (-71080988749262) true = box27679_15_gram465_right := by decide +kernel

theorem box27679_15_gram466_run : box27679_15_gram465_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram465_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram465_left

def box27679_15_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram465_left 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram466_left : Option (Grid 12) := box27679_15_gram466_leftRows.map Grid.ofRows
theorem box27679_15_gram466_left_eq : splitChild? row27679Orientation.signs box27679_15_gram465_left 0 0 3 4 (149716616330681) false = box27679_15_gram466_left := by decide +kernel

def box27679_15_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram465_left 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram466_right : Option (Grid 12) := box27679_15_gram466_rightRows.map Grid.ofRows
theorem box27679_15_gram466_right_eq : splitChild? row27679Orientation.signs box27679_15_gram465_left 0 0 3 4 (149716616330681) true = box27679_15_gram466_right := by decide +kernel

def box27679_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram465_right.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
def box27679_15_gram487_run0 : Option (Grid 12) := box27679_15_gram487_run0Rows.map Grid.ofRows
theorem box27679_15_gram487_run0_eq : (box27679_15_gram465_right.bind (run row27679Orientation.signs 1 0x7031)) = box27679_15_gram487_run0 := by decide +kernel

theorem box27679_15_gram487_run : box27679_15_gram465_right.bind (run row27679Orientation.signs 1 0x7031) = box27679_15_gram487_run0 :=
  box27679_15_gram487_run0_eq

def box27679_15_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram487_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram487_left : Option (Grid 12) := box27679_15_gram487_leftRows.map Grid.ofRows
theorem box27679_15_gram487_left_eq : splitChild? row27679Orientation.signs box27679_15_gram487_run0 0 0 3 4 (149716616330681) false = box27679_15_gram487_left := by decide +kernel

def box27679_15_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram487_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram487_right : Option (Grid 12) := box27679_15_gram487_rightRows.map Grid.ofRows
theorem box27679_15_gram487_right_eq : splitChild? row27679Orientation.signs box27679_15_gram487_run0 0 0 3 4 (149716616330681) true = box27679_15_gram487_right := by decide +kernel

def box27679_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram487_left.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087987197418193984391439043804370414031))).map Grid.toRows)
def box27679_15_gram488_run0 : Option (Grid 12) := box27679_15_gram488_run0Rows.map Grid.ofRows
theorem box27679_15_gram488_run0_eq : (box27679_15_gram487_left.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087987197418193984391439043804370414031)) = box27679_15_gram488_run0 := by decide +kernel

theorem box27679_15_gram488_run : box27679_15_gram487_left.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087987197418193984391439043804370414031) = box27679_15_gram488_run0 :=
  box27679_15_gram488_run0_eq

def box27679_15_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram488_run0 0 0 1 7 (-66960527069696) false).map Grid.toRows)
def box27679_15_gram488_left : Option (Grid 12) := box27679_15_gram488_leftRows.map Grid.ofRows
theorem box27679_15_gram488_left_eq : splitChild? row27679Orientation.signs box27679_15_gram488_run0 0 0 1 7 (-66960527069696) false = box27679_15_gram488_left := by decide +kernel

def box27679_15_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram488_run0 0 0 1 7 (-66960527069696) true).map Grid.toRows)
def box27679_15_gram488_right : Option (Grid 12) := box27679_15_gram488_rightRows.map Grid.ofRows
theorem box27679_15_gram488_right_eq : splitChild? row27679Orientation.signs box27679_15_gram488_run0 0 0 1 7 (-66960527069696) true = box27679_15_gram488_right := by decide +kernel

def box27679_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram464_right.bind (run row27679Orientation.signs 5 0xb184b193819398439143))).map Grid.toRows)
def box27679_15_gram510_run0 : Option (Grid 12) := box27679_15_gram510_run0Rows.map Grid.ofRows
theorem box27679_15_gram510_run0_eq : (box27679_15_gram464_right.bind (run row27679Orientation.signs 5 0xb184b193819398439143)) = box27679_15_gram510_run0 := by decide +kernel

theorem box27679_15_gram510_run : box27679_15_gram464_right.bind (run row27679Orientation.signs 5 0xb184b193819398439143) = box27679_15_gram510_run0 :=
  box27679_15_gram510_run0_eq

def box27679_15_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram510_run0 0 0 1 7 (-71080988749262) false).map Grid.toRows)
def box27679_15_gram510_left : Option (Grid 12) := box27679_15_gram510_leftRows.map Grid.ofRows
theorem box27679_15_gram510_left_eq : splitChild? row27679Orientation.signs box27679_15_gram510_run0 0 0 1 7 (-71080988749262) false = box27679_15_gram510_left := by decide +kernel

def box27679_15_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram510_run0 0 0 1 7 (-71080988749262) true).map Grid.toRows)
def box27679_15_gram510_right : Option (Grid 12) := box27679_15_gram510_rightRows.map Grid.ofRows
theorem box27679_15_gram510_right_eq : splitChild? row27679Orientation.signs box27679_15_gram510_run0 0 0 1 7 (-71080988749262) true = box27679_15_gram510_right := by decide +kernel

def box27679_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram510_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
def box27679_15_gram511_run0 : Option (Grid 12) := box27679_15_gram511_run0Rows.map Grid.ofRows
theorem box27679_15_gram511_run0_eq : (box27679_15_gram510_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_15_gram511_run0 := by decide +kernel

theorem box27679_15_gram511_run : box27679_15_gram510_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_15_gram511_run0 :=
  box27679_15_gram511_run0_eq

def box27679_15_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram511_run0 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram511_left : Option (Grid 12) := box27679_15_gram511_leftRows.map Grid.ofRows
theorem box27679_15_gram511_left_eq : splitChild? row27679Orientation.signs box27679_15_gram511_run0 0 0 3 4 (159006669946837) false = box27679_15_gram511_left := by decide +kernel

def box27679_15_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram511_run0 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram511_right : Option (Grid 12) := box27679_15_gram511_rightRows.map Grid.ofRows
theorem box27679_15_gram511_right_eq : splitChild? row27679Orientation.signs box27679_15_gram511_run0 0 0 3 4 (159006669946837) true = box27679_15_gram511_right := by decide +kernel

def box27679_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram511_left.bind (run row27679Orientation.signs 13 0xa174a490a187a087a897a0979741983191439043804370414031))).map Grid.toRows)
def box27679_15_gram512_run0 : Option (Grid 12) := box27679_15_gram512_run0Rows.map Grid.ofRows
theorem box27679_15_gram512_run0_eq : (box27679_15_gram511_left.bind (run row27679Orientation.signs 13 0xa174a490a187a087a897a0979741983191439043804370414031)) = box27679_15_gram512_run0 := by decide +kernel

theorem box27679_15_gram512_run : box27679_15_gram511_left.bind (run row27679Orientation.signs 13 0xa174a490a187a087a897a0979741983191439043804370414031) = box27679_15_gram512_run0 :=
  box27679_15_gram512_run0_eq

def box27679_15_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram512_run0 0 0 1 7 (-75201450428828) false).map Grid.toRows)
def box27679_15_gram512_left : Option (Grid 12) := box27679_15_gram512_leftRows.map Grid.ofRows
theorem box27679_15_gram512_left_eq : splitChild? row27679Orientation.signs box27679_15_gram512_run0 0 0 1 7 (-75201450428828) false = box27679_15_gram512_left := by decide +kernel

def box27679_15_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram512_run0 0 0 1 7 (-75201450428828) true).map Grid.toRows)
def box27679_15_gram512_right : Option (Grid 12) := box27679_15_gram512_rightRows.map Grid.ofRows
theorem box27679_15_gram512_right_eq : splitChild? row27679Orientation.signs box27679_15_gram512_run0 0 0 1 7 (-75201450428828) true = box27679_15_gram512_right := by decide +kernel

def box27679_15_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram510_right.bind (run row27679Orientation.signs 5 0xa1877031a8b7b7817341))).map Grid.toRows)
def box27679_15_gram534_run0 : Option (Grid 12) := box27679_15_gram534_run0Rows.map Grid.ofRows
theorem box27679_15_gram534_run0_eq : (box27679_15_gram510_right.bind (run row27679Orientation.signs 5 0xa1877031a8b7b7817341)) = box27679_15_gram534_run0 := by decide +kernel

theorem box27679_15_gram534_run : box27679_15_gram510_right.bind (run row27679Orientation.signs 5 0xa1877031a8b7b7817341) = box27679_15_gram534_run0 :=
  box27679_15_gram534_run0_eq

def box27679_15_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram534_run0 0 0 3 4 (159006669946837) false).map Grid.toRows)
def box27679_15_gram534_left : Option (Grid 12) := box27679_15_gram534_leftRows.map Grid.ofRows
theorem box27679_15_gram534_left_eq : splitChild? row27679Orientation.signs box27679_15_gram534_run0 0 0 3 4 (159006669946837) false = box27679_15_gram534_left := by decide +kernel

def box27679_15_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram534_run0 0 0 3 4 (159006669946837) true).map Grid.toRows)
def box27679_15_gram534_right : Option (Grid 12) := box27679_15_gram534_rightRows.map Grid.ofRows
theorem box27679_15_gram534_right_eq : splitChild? row27679Orientation.signs box27679_15_gram534_run0 0 0 3 4 (159006669946837) true = box27679_15_gram534_right := by decide +kernel

def box27679_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram201_right.bind (run row27679Orientation.signs 5 0xa187a8b7b7815471b741))).map Grid.toRows)
def box27679_15_gram547_run0 : Option (Grid 12) := box27679_15_gram547_run0Rows.map Grid.ofRows
theorem box27679_15_gram547_run0_eq : (box27679_15_gram201_right.bind (run row27679Orientation.signs 5 0xa187a8b7b7815471b741)) = box27679_15_gram547_run0 := by decide +kernel

theorem box27679_15_gram547_run : box27679_15_gram201_right.bind (run row27679Orientation.signs 5 0xa187a8b7b7815471b741) = box27679_15_gram547_run0 :=
  box27679_15_gram547_run0_eq

def box27679_15_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram547_run0 0 0 3 4 (145071589522603) false).map Grid.toRows)
def box27679_15_gram547_left : Option (Grid 12) := box27679_15_gram547_leftRows.map Grid.ofRows
theorem box27679_15_gram547_left_eq : splitChild? row27679Orientation.signs box27679_15_gram547_run0 0 0 3 4 (145071589522603) false = box27679_15_gram547_left := by decide +kernel

def box27679_15_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram547_run0 0 0 3 4 (145071589522603) true).map Grid.toRows)
def box27679_15_gram547_right : Option (Grid 12) := box27679_15_gram547_rightRows.map Grid.ofRows
theorem box27679_15_gram547_right_eq : splitChild? row27679Orientation.signs box27679_15_gram547_run0 0 0 3 4 (145071589522603) true = box27679_15_gram547_right := by decide +kernel

def box27679_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram547_left.bind (run row27679Orientation.signs 3 0x549390434031))).map Grid.toRows)
def box27679_15_gram548_run0 : Option (Grid 12) := box27679_15_gram548_run0Rows.map Grid.ofRows
theorem box27679_15_gram548_run0_eq : (box27679_15_gram547_left.bind (run row27679Orientation.signs 3 0x549390434031)) = box27679_15_gram548_run0 := by decide +kernel

theorem box27679_15_gram548_run : box27679_15_gram547_left.bind (run row27679Orientation.signs 3 0x549390434031) = box27679_15_gram548_run0 :=
  box27679_15_gram548_run0_eq

def box27679_15_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram548_run0 0 0 1 7 (-46358218671866) false).map Grid.toRows)
def box27679_15_gram548_left : Option (Grid 12) := box27679_15_gram548_leftRows.map Grid.ofRows
theorem box27679_15_gram548_left_eq : splitChild? row27679Orientation.signs box27679_15_gram548_run0 0 0 1 7 (-46358218671866) false = box27679_15_gram548_left := by decide +kernel

def box27679_15_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram548_run0 0 0 1 7 (-46358218671866) true).map Grid.toRows)
def box27679_15_gram548_right : Option (Grid 12) := box27679_15_gram548_rightRows.map Grid.ofRows
theorem box27679_15_gram548_right_eq : splitChild? row27679Orientation.signs box27679_15_gram548_run0 0 0 1 7 (-46358218671866) true = box27679_15_gram548_right := by decide +kernel

theorem box27679_15_gram549_run : box27679_15_gram548_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram548_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram548_left

def box27679_15_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram548_left 0 0 3 4 (135781535906447) false).map Grid.toRows)
def box27679_15_gram549_left : Option (Grid 12) := box27679_15_gram549_leftRows.map Grid.ofRows
theorem box27679_15_gram549_left_eq : splitChild? row27679Orientation.signs box27679_15_gram548_left 0 0 3 4 (135781535906447) false = box27679_15_gram549_left := by decide +kernel

def box27679_15_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram548_left 0 0 3 4 (135781535906447) true).map Grid.toRows)
def box27679_15_gram549_right : Option (Grid 12) := box27679_15_gram549_rightRows.map Grid.ofRows
theorem box27679_15_gram549_right_eq : splitChild? row27679Orientation.signs box27679_15_gram548_left 0 0 3 4 (135781535906447) true = box27679_15_gram549_right := by decide +kernel

def box27679_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram549_right.bind (run row27679Orientation.signs 11 0xa174a490a091a187b083914390438043a05150414031))).map Grid.toRows)
def box27679_15_gram557_run0 : Option (Grid 12) := box27679_15_gram557_run0Rows.map Grid.ofRows
theorem box27679_15_gram557_run0_eq : (box27679_15_gram549_right.bind (run row27679Orientation.signs 11 0xa174a490a091a187b083914390438043a05150414031)) = box27679_15_gram557_run0 := by decide +kernel

theorem box27679_15_gram557_run : box27679_15_gram549_right.bind (run row27679Orientation.signs 11 0xa174a490a091a187b083914390438043a05150414031) = box27679_15_gram557_run0 :=
  box27679_15_gram557_run0_eq

def box27679_15_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram557_run0 0 0 1 7 (-54599142030998) false).map Grid.toRows)
def box27679_15_gram557_left : Option (Grid 12) := box27679_15_gram557_leftRows.map Grid.ofRows
theorem box27679_15_gram557_left_eq : splitChild? row27679Orientation.signs box27679_15_gram557_run0 0 0 1 7 (-54599142030998) false = box27679_15_gram557_left := by decide +kernel

def box27679_15_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram557_run0 0 0 1 7 (-54599142030998) true).map Grid.toRows)
def box27679_15_gram557_right : Option (Grid 12) := box27679_15_gram557_rightRows.map Grid.ofRows
theorem box27679_15_gram557_right_eq : splitChild? row27679Orientation.signs box27679_15_gram557_run0 0 0 1 7 (-54599142030998) true = box27679_15_gram557_right := by decide +kernel

def box27679_15_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram557_left.bind (run row27679Orientation.signs 2 0x76539741))).map Grid.toRows)
def box27679_15_gram558_run0 : Option (Grid 12) := box27679_15_gram558_run0Rows.map Grid.ofRows
theorem box27679_15_gram558_run0_eq : (box27679_15_gram557_left.bind (run row27679Orientation.signs 2 0x76539741)) = box27679_15_gram558_run0 := by decide +kernel

theorem box27679_15_gram558_run : box27679_15_gram557_left.bind (run row27679Orientation.signs 2 0x76539741) = box27679_15_gram558_run0 :=
  box27679_15_gram558_run0_eq

def box27679_15_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram558_run0 0 0 3 4 (140426562714525) false).map Grid.toRows)
def box27679_15_gram558_left : Option (Grid 12) := box27679_15_gram558_leftRows.map Grid.ofRows
theorem box27679_15_gram558_left_eq : splitChild? row27679Orientation.signs box27679_15_gram558_run0 0 0 3 4 (140426562714525) false = box27679_15_gram558_left := by decide +kernel

def box27679_15_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram558_run0 0 0 3 4 (140426562714525) true).map Grid.toRows)
def box27679_15_gram558_right : Option (Grid 12) := box27679_15_gram558_rightRows.map Grid.ofRows
theorem box27679_15_gram558_right_eq : splitChild? row27679Orientation.signs box27679_15_gram558_run0 0 0 3 4 (140426562714525) true = box27679_15_gram558_right := by decide +kernel

def box27679_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram547_right.bind (run row27679Orientation.signs 8 0x91405493975391439043734153414031))).map Grid.toRows)
def box27679_15_gram577_run0 : Option (Grid 12) := box27679_15_gram577_run0Rows.map Grid.ofRows
theorem box27679_15_gram577_run0_eq : (box27679_15_gram547_right.bind (run row27679Orientation.signs 8 0x91405493975391439043734153414031)) = box27679_15_gram577_run0 := by decide +kernel

theorem box27679_15_gram577_run : box27679_15_gram547_right.bind (run row27679Orientation.signs 8 0x91405493975391439043734153414031) = box27679_15_gram577_run0 :=
  box27679_15_gram577_run0_eq

def box27679_15_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram577_run0 0 0 1 7 (-46358218671866) false).map Grid.toRows)
def box27679_15_gram577_left : Option (Grid 12) := box27679_15_gram577_leftRows.map Grid.ofRows
theorem box27679_15_gram577_left_eq : splitChild? row27679Orientation.signs box27679_15_gram577_run0 0 0 1 7 (-46358218671866) false = box27679_15_gram577_left := by decide +kernel

def box27679_15_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram577_run0 0 0 1 7 (-46358218671866) true).map Grid.toRows)
def box27679_15_gram577_right : Option (Grid 12) := box27679_15_gram577_rightRows.map Grid.ofRows
theorem box27679_15_gram577_right_eq : splitChild? row27679Orientation.signs box27679_15_gram577_run0 0 0 1 7 (-46358218671866) true = box27679_15_gram577_right := by decide +kernel

theorem box27679_15_gram578_run : box27679_15_gram577_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram577_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram577_left

def box27679_15_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram577_left 0 0 3 4 (154361643138759) false).map Grid.toRows)
def box27679_15_gram578_left : Option (Grid 12) := box27679_15_gram578_leftRows.map Grid.ofRows
theorem box27679_15_gram578_left_eq : splitChild? row27679Orientation.signs box27679_15_gram577_left 0 0 3 4 (154361643138759) false = box27679_15_gram578_left := by decide +kernel

def box27679_15_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram577_left 0 0 3 4 (154361643138759) true).map Grid.toRows)
def box27679_15_gram578_right : Option (Grid 12) := box27679_15_gram578_rightRows.map Grid.ofRows
theorem box27679_15_gram578_right_eq : splitChild? row27679Orientation.signs box27679_15_gram577_left 0 0 3 4 (154361643138759) true = box27679_15_gram578_right := by decide +kernel

def box27679_15_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram578_left.bind (run row27679Orientation.signs 8 0xa8b7b781b18481939843914390434031))).map Grid.toRows)
def box27679_15_gram579_run0 : Option (Grid 12) := box27679_15_gram579_run0Rows.map Grid.ofRows
theorem box27679_15_gram579_run0_eq : (box27679_15_gram578_left.bind (run row27679Orientation.signs 8 0xa8b7b781b18481939843914390434031)) = box27679_15_gram579_run0 := by decide +kernel

theorem box27679_15_gram579_run : box27679_15_gram578_left.bind (run row27679Orientation.signs 8 0xa8b7b781b18481939843914390434031) = box27679_15_gram579_run0 :=
  box27679_15_gram579_run0_eq

def box27679_15_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram579_run0 0 0 1 7 (-54599142030998) false).map Grid.toRows)
def box27679_15_gram579_left : Option (Grid 12) := box27679_15_gram579_leftRows.map Grid.ofRows
theorem box27679_15_gram579_left_eq : splitChild? row27679Orientation.signs box27679_15_gram579_run0 0 0 1 7 (-54599142030998) false = box27679_15_gram579_left := by decide +kernel

def box27679_15_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram579_run0 0 0 1 7 (-54599142030998) true).map Grid.toRows)
def box27679_15_gram579_right : Option (Grid 12) := box27679_15_gram579_rightRows.map Grid.ofRows
theorem box27679_15_gram579_right_eq : splitChild? row27679Orientation.signs box27679_15_gram579_run0 0 0 1 7 (-54599142030998) true = box27679_15_gram579_right := by decide +kernel

def box27679_15_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram579_left.bind (run row27679Orientation.signs 2 0xa1877031))).map Grid.toRows)
def box27679_15_gram580_run0 : Option (Grid 12) := box27679_15_gram580_run0Rows.map Grid.ofRows
theorem box27679_15_gram580_run0_eq : (box27679_15_gram579_left.bind (run row27679Orientation.signs 2 0xa1877031)) = box27679_15_gram580_run0 := by decide +kernel

theorem box27679_15_gram580_run : box27679_15_gram579_left.bind (run row27679Orientation.signs 2 0xa1877031) = box27679_15_gram580_run0 :=
  box27679_15_gram580_run0_eq

def box27679_15_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram580_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
def box27679_15_gram580_left : Option (Grid 12) := box27679_15_gram580_leftRows.map Grid.ofRows
theorem box27679_15_gram580_left_eq : splitChild? row27679Orientation.signs box27679_15_gram580_run0 0 0 3 4 (149716616330681) false = box27679_15_gram580_left := by decide +kernel

def box27679_15_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram580_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
def box27679_15_gram580_right : Option (Grid 12) := box27679_15_gram580_rightRows.map Grid.ofRows
theorem box27679_15_gram580_right_eq : splitChild? row27679Orientation.signs box27679_15_gram580_run0 0 0 3 4 (149716616330681) true = box27679_15_gram580_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
