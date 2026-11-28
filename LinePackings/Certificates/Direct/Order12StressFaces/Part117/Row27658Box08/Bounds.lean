module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27658_8_start : Option (Grid 12) := box27658_8_startRows.map Grid.ofRows
theorem box27658_8_start_eq : (some (angleStart row27658Pattern row27658Cuts (206743370393976, 207112806300908))) = box27658_8_start := by decide +kernel

def box27658_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_start.bind (run row27658Orientation.signs 7 0x50212150b1847653a15261529140))).map Grid.toRows)
def box27658_8_gram0_run0 : Option (Grid 12) := box27658_8_gram0_run0Rows.map Grid.ofRows
theorem box27658_8_gram0_run0_eq : (box27658_8_start.bind (run row27658Orientation.signs 7 0x50212150b1847653a15261529140)) = box27658_8_gram0_run0 := by decide +kernel

theorem box27658_8_gram0_run : box27658_8_start.bind (run row27658Orientation.signs 7 0x50212150b1847653a15261529140) = box27658_8_gram0_run0 :=
  box27658_8_gram0_run0_eq

def box27658_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram0_run0 0 0 1 7 (-114671920349500) false).map Grid.toRows)
def box27658_8_gram0_left : Option (Grid 12) := box27658_8_gram0_leftRows.map Grid.ofRows
theorem box27658_8_gram0_left_eq : splitChild? row27658Orientation.signs box27658_8_gram0_run0 0 0 1 7 (-114671920349500) false = box27658_8_gram0_left := by decide +kernel

def box27658_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram0_run0 0 0 1 7 (-114671920349500) true).map Grid.toRows)
def box27658_8_gram0_right : Option (Grid 12) := box27658_8_gram0_rightRows.map Grid.ofRows
theorem box27658_8_gram0_right_eq : splitChild? row27658Orientation.signs box27658_8_gram0_run0 0 0 1 7 (-114671920349500) true = box27658_8_gram0_right := by decide +kernel

def box27658_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram0_left.bind (run row27658Orientation.signs 3 0xa17591748271))).map Grid.toRows)
def box27658_8_gram1_run0 : Option (Grid 12) := box27658_8_gram1_run0Rows.map Grid.ofRows
theorem box27658_8_gram1_run0_eq : (box27658_8_gram0_left.bind (run row27658Orientation.signs 3 0xa17591748271)) = box27658_8_gram1_run0 := by decide +kernel

theorem box27658_8_gram1_run : box27658_8_gram0_left.bind (run row27658Orientation.signs 3 0xa17591748271) = box27658_8_gram1_run0 :=
  box27658_8_gram1_run0_eq

def box27658_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram1_run0 0 0 0 7 (81307731283696) false).map Grid.toRows)
def box27658_8_gram1_left : Option (Grid 12) := box27658_8_gram1_leftRows.map Grid.ofRows
theorem box27658_8_gram1_left_eq : splitChild? row27658Orientation.signs box27658_8_gram1_run0 0 0 0 7 (81307731283696) false = box27658_8_gram1_left := by decide +kernel

def box27658_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram1_run0 0 0 0 7 (81307731283696) true).map Grid.toRows)
def box27658_8_gram1_right : Option (Grid 12) := box27658_8_gram1_rightRows.map Grid.ofRows
theorem box27658_8_gram1_right_eq : splitChild? row27658Orientation.signs box27658_8_gram1_run0 0 0 0 7 (81307731283696) true = box27658_8_gram1_right := by decide +kernel

def box27658_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram1_left.bind (run row27658Orientation.signs 1 0x3210))).map Grid.toRows)
def box27658_8_gram2_run0 : Option (Grid 12) := box27658_8_gram2_run0Rows.map Grid.ofRows
theorem box27658_8_gram2_run0_eq : (box27658_8_gram1_left.bind (run row27658Orientation.signs 1 0x3210)) = box27658_8_gram2_run0 := by decide +kernel

theorem box27658_8_gram2_run : box27658_8_gram1_left.bind (run row27658Orientation.signs 1 0x3210) = box27658_8_gram2_run0 :=
  box27658_8_gram2_run0_eq

def box27658_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram2_run0 0 0 0 7 (51769382840894) false).map Grid.toRows)
def box27658_8_gram2_left : Option (Grid 12) := box27658_8_gram2_leftRows.map Grid.ofRows
theorem box27658_8_gram2_left_eq : splitChild? row27658Orientation.signs box27658_8_gram2_run0 0 0 0 7 (51769382840894) false = box27658_8_gram2_left := by decide +kernel

def box27658_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram2_run0 0 0 0 7 (51769382840894) true).map Grid.toRows)
def box27658_8_gram2_right : Option (Grid 12) := box27658_8_gram2_rightRows.map Grid.ofRows
theorem box27658_8_gram2_right_eq : splitChild? row27658Orientation.signs box27658_8_gram2_run0 0 0 0 7 (51769382840894) true = box27658_8_gram2_right := by decide +kernel

def box27658_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_8_gram8_run0 : Option (Grid 12) := box27658_8_gram8_run0Rows.map Grid.ofRows
theorem box27658_8_gram8_run0_eq : (box27658_8_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_8_gram8_run0 := by decide +kernel

theorem box27658_8_gram8_run : box27658_8_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_8_gram8_run0 :=
  box27658_8_gram8_run0_eq

def box27658_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram8_run0 0 0 1 7 (-131956563854981) false).map Grid.toRows)
def box27658_8_gram8_left : Option (Grid 12) := box27658_8_gram8_leftRows.map Grid.ofRows
theorem box27658_8_gram8_left_eq : splitChild? row27658Orientation.signs box27658_8_gram8_run0 0 0 1 7 (-131956563854981) false = box27658_8_gram8_left := by decide +kernel

def box27658_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram8_run0 0 0 1 7 (-131956563854981) true).map Grid.toRows)
def box27658_8_gram8_right : Option (Grid 12) := box27658_8_gram8_rightRows.map Grid.ofRows
theorem box27658_8_gram8_right_eq : splitChild? row27658Orientation.signs box27658_8_gram8_run0 0 0 1 7 (-131956563854981) true = box27658_8_gram8_right := by decide +kernel

def box27658_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram8_right.bind (run row27658Orientation.signs 4 0xb384a45143505471))).map Grid.toRows)
def box27658_8_gram14_run0 : Option (Grid 12) := box27658_8_gram14_run0Rows.map Grid.ofRows
theorem box27658_8_gram14_run0_eq : (box27658_8_gram8_right.bind (run row27658Orientation.signs 4 0xb384a45143505471)) = box27658_8_gram14_run0 := by decide +kernel

theorem box27658_8_gram14_run : box27658_8_gram8_right.bind (run row27658Orientation.signs 4 0xb384a45143505471) = box27658_8_gram14_run0 :=
  box27658_8_gram14_run0_eq

def box27658_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram14_run0 0 0 0 7 (66538557062295) false).map Grid.toRows)
def box27658_8_gram14_left : Option (Grid 12) := box27658_8_gram14_leftRows.map Grid.ofRows
theorem box27658_8_gram14_left_eq : splitChild? row27658Orientation.signs box27658_8_gram14_run0 0 0 0 7 (66538557062295) false = box27658_8_gram14_left := by decide +kernel

def box27658_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram14_run0 0 0 0 7 (66538557062295) true).map Grid.toRows)
def box27658_8_gram14_right : Option (Grid 12) := box27658_8_gram14_rightRows.map Grid.ofRows
theorem box27658_8_gram14_right_eq : splitChild? row27658Orientation.signs box27658_8_gram14_run0 0 0 0 7 (66538557062295) true = box27658_8_gram14_right := by decide +kernel

theorem box27658_8_gram42_run : box27658_8_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram0_right

def box27658_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram0_right 0 0 0 7 (113305408813951) false).map Grid.toRows)
def box27658_8_gram42_left : Option (Grid 12) := box27658_8_gram42_leftRows.map Grid.ofRows
theorem box27658_8_gram42_left_eq : splitChild? row27658Orientation.signs box27658_8_gram0_right 0 0 0 7 (113305408813951) false = box27658_8_gram42_left := by decide +kernel

def box27658_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram0_right 0 0 0 7 (113305408813951) true).map Grid.toRows)
def box27658_8_gram42_right : Option (Grid 12) := box27658_8_gram42_rightRows.map Grid.ofRows
theorem box27658_8_gram42_right_eq : splitChild? row27658Orientation.signs box27658_8_gram0_right 0 0 0 7 (113305408813951) true = box27658_8_gram42_right := by decide +kernel

theorem box27658_8_gram43_run : box27658_8_gram42_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram42_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram42_left

def box27658_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram42_left 0 0 1 7 (-68451477373796) false).map Grid.toRows)
def box27658_8_gram43_left : Option (Grid 12) := box27658_8_gram43_leftRows.map Grid.ofRows
theorem box27658_8_gram43_left_eq : splitChild? row27658Orientation.signs box27658_8_gram42_left 0 0 1 7 (-68451477373796) false = box27658_8_gram43_left := by decide +kernel

def box27658_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram42_left 0 0 1 7 (-68451477373796) true).map Grid.toRows)
def box27658_8_gram43_right : Option (Grid 12) := box27658_8_gram43_rightRows.map Grid.ofRows
theorem box27658_8_gram43_right_eq : splitChild? row27658Orientation.signs box27658_8_gram42_left 0 0 1 7 (-68451477373796) true = box27658_8_gram43_right := by decide +kernel

theorem box27658_8_gram44_run : box27658_8_gram43_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram43_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram43_left

def box27658_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram43_left 0 0 0 7 (67768221606021) false).map Grid.toRows)
def box27658_8_gram44_left : Option (Grid 12) := box27658_8_gram44_leftRows.map Grid.ofRows
theorem box27658_8_gram44_left_eq : splitChild? row27658Orientation.signs box27658_8_gram43_left 0 0 0 7 (67768221606021) false = box27658_8_gram44_left := by decide +kernel

def box27658_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram43_left 0 0 0 7 (67768221606021) true).map Grid.toRows)
def box27658_8_gram44_right : Option (Grid 12) := box27658_8_gram44_rightRows.map Grid.ofRows
theorem box27658_8_gram44_right_eq : splitChild? row27658Orientation.signs box27658_8_gram43_left 0 0 0 7 (67768221606021) true = box27658_8_gram44_right := by decide +kernel

theorem box27658_8_gram54_run : box27658_8_gram44_right.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram44_right :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram44_right

def box27658_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram44_right 0 0 1 7 (-91561698861648) false).map Grid.toRows)
def box27658_8_gram54_left : Option (Grid 12) := box27658_8_gram54_leftRows.map Grid.ofRows
theorem box27658_8_gram54_left_eq : splitChild? row27658Orientation.signs box27658_8_gram44_right 0 0 1 7 (-91561698861648) false = box27658_8_gram54_left := by decide +kernel

def box27658_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram44_right 0 0 1 7 (-91561698861648) true).map Grid.toRows)
def box27658_8_gram54_right : Option (Grid 12) := box27658_8_gram54_rightRows.map Grid.ofRows
theorem box27658_8_gram54_right_eq : splitChild? row27658Orientation.signs box27658_8_gram44_right 0 0 1 7 (-91561698861648) true = box27658_8_gram54_right := by decide +kernel

def box27658_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram54_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_8_gram55_run0 : Option (Grid 12) := box27658_8_gram55_run0Rows.map Grid.ofRows
theorem box27658_8_gram55_run0_eq : (box27658_8_gram54_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_8_gram55_run0 := by decide +kernel

theorem box27658_8_gram55_run : box27658_8_gram54_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_8_gram55_run0 :=
  box27658_8_gram55_run0_eq

def box27658_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram55_run0 0 0 0 7 (90536815209986) false).map Grid.toRows)
def box27658_8_gram55_left : Option (Grid 12) := box27658_8_gram55_leftRows.map Grid.ofRows
theorem box27658_8_gram55_left_eq : splitChild? row27658Orientation.signs box27658_8_gram55_run0 0 0 0 7 (90536815209986) false = box27658_8_gram55_left := by decide +kernel

def box27658_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram55_run0 0 0 0 7 (90536815209986) true).map Grid.toRows)
def box27658_8_gram55_right : Option (Grid 12) := box27658_8_gram55_rightRows.map Grid.ofRows
theorem box27658_8_gram55_right_eq : splitChild? row27658Orientation.signs box27658_8_gram55_run0 0 0 0 7 (90536815209986) true = box27658_8_gram55_right := by decide +kernel

theorem box27658_8_gram56_run : box27658_8_gram55_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram55_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram55_left

def box27658_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram55_left 0 0 1 7 (-103116809605574) false).map Grid.toRows)
def box27658_8_gram56_left : Option (Grid 12) := box27658_8_gram56_leftRows.map Grid.ofRows
theorem box27658_8_gram56_left_eq : splitChild? row27658Orientation.signs box27658_8_gram55_left 0 0 1 7 (-103116809605574) false = box27658_8_gram56_left := by decide +kernel

def box27658_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram55_left 0 0 1 7 (-103116809605574) true).map Grid.toRows)
def box27658_8_gram56_right : Option (Grid 12) := box27658_8_gram56_rightRows.map Grid.ofRows
theorem box27658_8_gram56_right_eq : splitChild? row27658Orientation.signs box27658_8_gram55_left 0 0 1 7 (-103116809605574) true = box27658_8_gram56_right := by decide +kernel

def box27658_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram54_right.bind (run row27658Orientation.signs 3 0x854195745471))).map Grid.toRows)
def box27658_8_gram94_run0 : Option (Grid 12) := box27658_8_gram94_run0Rows.map Grid.ofRows
theorem box27658_8_gram94_run0_eq : (box27658_8_gram54_right.bind (run row27658Orientation.signs 3 0x854195745471)) = box27658_8_gram94_run0 := by decide +kernel

theorem box27658_8_gram94_run : box27658_8_gram54_right.bind (run row27658Orientation.signs 3 0x854195745471) = box27658_8_gram94_run0 :=
  box27658_8_gram94_run0_eq

def box27658_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram94_run0 0 0 0 7 (90536815209986) false).map Grid.toRows)
def box27658_8_gram94_left : Option (Grid 12) := box27658_8_gram94_leftRows.map Grid.ofRows
theorem box27658_8_gram94_left_eq : splitChild? row27658Orientation.signs box27658_8_gram94_run0 0 0 0 7 (90536815209986) false = box27658_8_gram94_left := by decide +kernel

def box27658_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram94_run0 0 0 0 7 (90536815209986) true).map Grid.toRows)
def box27658_8_gram94_right : Option (Grid 12) := box27658_8_gram94_rightRows.map Grid.ofRows
theorem box27658_8_gram94_right_eq : splitChild? row27658Orientation.signs box27658_8_gram94_run0 0 0 0 7 (90536815209986) true = box27658_8_gram94_right := by decide +kernel

theorem box27658_8_gram104_run : box27658_8_gram94_right.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram94_right :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram94_right

def box27658_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram94_right 0 0 1 7 (-80006588117722) false).map Grid.toRows)
def box27658_8_gram104_left : Option (Grid 12) := box27658_8_gram104_leftRows.map Grid.ofRows
theorem box27658_8_gram104_left_eq : splitChild? row27658Orientation.signs box27658_8_gram94_right 0 0 1 7 (-80006588117722) false = box27658_8_gram104_left := by decide +kernel

def box27658_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram94_right 0 0 1 7 (-80006588117722) true).map Grid.toRows)
def box27658_8_gram104_right : Option (Grid 12) := box27658_8_gram104_rightRows.map Grid.ofRows
theorem box27658_8_gram104_right_eq : splitChild? row27658Orientation.signs box27658_8_gram94_right 0 0 1 7 (-80006588117722) true = box27658_8_gram104_right := by decide +kernel

theorem box27658_8_gram136_run : box27658_8_gram42_right.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram42_right :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram42_right

def box27658_8_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram42_right 0 0 1 7 (-68451477373796) false).map Grid.toRows)
def box27658_8_gram136_left : Option (Grid 12) := box27658_8_gram136_leftRows.map Grid.ofRows
theorem box27658_8_gram136_left_eq : splitChild? row27658Orientation.signs box27658_8_gram42_right 0 0 1 7 (-68451477373796) false = box27658_8_gram136_left := by decide +kernel

def box27658_8_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram42_right 0 0 1 7 (-68451477373796) true).map Grid.toRows)
def box27658_8_gram136_right : Option (Grid 12) := box27658_8_gram136_rightRows.map Grid.ofRows
theorem box27658_8_gram136_right_eq : splitChild? row27658Orientation.signs box27658_8_gram42_right 0 0 1 7 (-68451477373796) true = box27658_8_gram136_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
