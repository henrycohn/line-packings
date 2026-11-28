module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27029_15_start : Option (Grid 12) := box27029_15_startRows.map Grid.ofRows
theorem box27029_15_start_eq : (some (angleStart row27029Pattern row27029Cuts (209329421742506, 209698857649439))) = box27029_15_start := by decide +kernel

def box27029_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_start.bind (run row27029Orientation.signs 10 0x54103210a3b59265b352b152b052827150212150))).map Grid.toRows)
def box27029_15_gram0_run0 : Option (Grid 12) := box27029_15_gram0_run0Rows.map Grid.ofRows
theorem box27029_15_gram0_run0_eq : (box27029_15_start.bind (run row27029Orientation.signs 10 0x54103210a3b59265b352b152b052827150212150)) = box27029_15_gram0_run0 := by decide +kernel

theorem box27029_15_gram0_run : box27029_15_start.bind (run row27029Orientation.signs 10 0x54103210a3b59265b352b152b052827150212150) = box27029_15_gram0_run0 :=
  box27029_15_gram0_run0_eq

def box27029_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram0_run0 0 0 1 11 (129539168934938) false).map Grid.toRows)
def box27029_15_gram0_left : Option (Grid 12) := box27029_15_gram0_leftRows.map Grid.ofRows
theorem box27029_15_gram0_left_eq : splitChild? row27029Orientation.signs box27029_15_gram0_run0 0 0 1 11 (129539168934938) false = box27029_15_gram0_left := by decide +kernel

def box27029_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram0_run0 0 0 1 11 (129539168934938) true).map Grid.toRows)
def box27029_15_gram0_right : Option (Grid 12) := box27029_15_gram0_rightRows.map Grid.ofRows
theorem box27029_15_gram0_right_eq : splitChild? row27029Orientation.signs box27029_15_gram0_run0 0 0 1 11 (129539168934938) true = box27029_15_gram0_right := by decide +kernel

def box27029_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_15_gram1_run0 : Option (Grid 12) := box27029_15_gram1_run0Rows.map Grid.ofRows
theorem box27029_15_gram1_run0_eq : (box27029_15_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_15_gram1_run0 := by decide +kernel

theorem box27029_15_gram1_run : box27029_15_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_15_gram1_run0 :=
  box27029_15_gram1_run0_eq

def box27029_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram1_run0 0 0 3 11 (-95157150744309) false).map Grid.toRows)
def box27029_15_gram1_left : Option (Grid 12) := box27029_15_gram1_leftRows.map Grid.ofRows
theorem box27029_15_gram1_left_eq : splitChild? row27029Orientation.signs box27029_15_gram1_run0 0 0 3 11 (-95157150744309) false = box27029_15_gram1_left := by decide +kernel

def box27029_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram1_run0 0 0 3 11 (-95157150744309) true).map Grid.toRows)
def box27029_15_gram1_right : Option (Grid 12) := box27029_15_gram1_rightRows.map Grid.ofRows
theorem box27029_15_gram1_right_eq : splitChild? row27029Orientation.signs box27029_15_gram1_run0 0 0 3 11 (-95157150744309) true = box27029_15_gram1_right := by decide +kernel

theorem box27029_15_gram17_run : box27029_15_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram1_right

def box27029_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram1_right 0 0 1 11 (89459324577687) false).map Grid.toRows)
def box27029_15_gram17_left : Option (Grid 12) := box27029_15_gram17_leftRows.map Grid.ofRows
theorem box27029_15_gram17_left_eq : splitChild? row27029Orientation.signs box27029_15_gram1_right 0 0 1 11 (89459324577687) false = box27029_15_gram17_left := by decide +kernel

def box27029_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram1_right 0 0 1 11 (89459324577687) true).map Grid.toRows)
def box27029_15_gram17_right : Option (Grid 12) := box27029_15_gram17_rightRows.map Grid.ofRows
theorem box27029_15_gram17_right_eq : splitChild? row27029Orientation.signs box27029_15_gram1_right 0 0 1 11 (89459324577687) true = box27029_15_gram17_right := by decide +kernel

theorem box27029_15_gram25_run : box27029_15_gram17_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram17_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram17_right

def box27029_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram17_right 0 0 3 11 (-62516761348956) false).map Grid.toRows)
def box27029_15_gram25_left : Option (Grid 12) := box27029_15_gram25_leftRows.map Grid.ofRows
theorem box27029_15_gram25_left_eq : splitChild? row27029Orientation.signs box27029_15_gram17_right 0 0 3 11 (-62516761348956) false = box27029_15_gram25_left := by decide +kernel

def box27029_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram17_right 0 0 3 11 (-62516761348956) true).map Grid.toRows)
def box27029_15_gram25_right : Option (Grid 12) := box27029_15_gram25_rightRows.map Grid.ofRows
theorem box27029_15_gram25_right_eq : splitChild? row27029Orientation.signs box27029_15_gram17_right 0 0 3 11 (-62516761348956) true = box27029_15_gram25_right := by decide +kernel

theorem box27029_15_gram55_run : box27029_15_gram25_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram25_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram25_right

def box27029_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram25_right 0 0 1 11 (109499246756312) false).map Grid.toRows)
def box27029_15_gram55_left : Option (Grid 12) := box27029_15_gram55_leftRows.map Grid.ofRows
theorem box27029_15_gram55_left_eq : splitChild? row27029Orientation.signs box27029_15_gram25_right 0 0 1 11 (109499246756312) false = box27029_15_gram55_left := by decide +kernel

def box27029_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram25_right 0 0 1 11 (109499246756312) true).map Grid.toRows)
def box27029_15_gram55_right : Option (Grid 12) := box27029_15_gram55_rightRows.map Grid.ofRows
theorem box27029_15_gram55_right_eq : splitChild? row27029Orientation.signs box27029_15_gram25_right 0 0 1 11 (109499246756312) true = box27029_15_gram55_right := by decide +kernel

def box27029_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781))).map Grid.toRows)
def box27029_15_gram80_run0 : Option (Grid 12) := box27029_15_gram80_run0Rows.map Grid.ofRows
theorem box27029_15_gram80_run0_eq : (box27029_15_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781)) = box27029_15_gram80_run0 := by decide +kernel

theorem box27029_15_gram80_run : box27029_15_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781) = box27029_15_gram80_run0 :=
  box27029_15_gram80_run0_eq

def box27029_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram80_run0 0 0 3 11 (-73097482466370) false).map Grid.toRows)
def box27029_15_gram80_left : Option (Grid 12) := box27029_15_gram80_leftRows.map Grid.ofRows
theorem box27029_15_gram80_left_eq : splitChild? row27029Orientation.signs box27029_15_gram80_run0 0 0 3 11 (-73097482466370) false = box27029_15_gram80_left := by decide +kernel

def box27029_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram80_run0 0 0 3 11 (-73097482466370) true).map Grid.toRows)
def box27029_15_gram80_right : Option (Grid 12) := box27029_15_gram80_rightRows.map Grid.ofRows
theorem box27029_15_gram80_right_eq : splitChild? row27029Orientation.signs box27029_15_gram80_run0 0 0 3 11 (-73097482466370) true = box27029_15_gram80_right := by decide +kernel

theorem box27029_15_gram82_run : box27029_15_gram80_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram80_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram80_right

def box27029_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram80_right 0 0 1 11 (169619013292188) false).map Grid.toRows)
def box27029_15_gram82_left : Option (Grid 12) := box27029_15_gram82_leftRows.map Grid.ofRows
theorem box27029_15_gram82_left_eq : splitChild? row27029Orientation.signs box27029_15_gram80_right 0 0 1 11 (169619013292188) false = box27029_15_gram82_left := by decide +kernel

def box27029_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram80_right 0 0 1 11 (169619013292188) true).map Grid.toRows)
def box27029_15_gram82_right : Option (Grid 12) := box27029_15_gram82_rightRows.map Grid.ofRows
theorem box27029_15_gram82_right_eq : splitChild? row27029Orientation.signs box27029_15_gram80_right 0 0 1 11 (169619013292188) true = box27029_15_gram82_right := by decide +kernel

def box27029_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram82_left.bind (run row27029Orientation.signs 3 0xa17571b5b051))).map Grid.toRows)
def box27029_15_gram83_run0 : Option (Grid 12) := box27029_15_gram83_run0Rows.map Grid.ofRows
theorem box27029_15_gram83_run0_eq : (box27029_15_gram82_left.bind (run row27029Orientation.signs 3 0xa17571b5b051)) = box27029_15_gram83_run0 := by decide +kernel

theorem box27029_15_gram83_run : box27029_15_gram82_left.bind (run row27029Orientation.signs 3 0xa17571b5b051) = box27029_15_gram83_run0 :=
  box27029_15_gram83_run0_eq

def box27029_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram83_run0 0 0 3 11 (-51486927209986) false).map Grid.toRows)
def box27029_15_gram83_left : Option (Grid 12) := box27029_15_gram83_leftRows.map Grid.ofRows
theorem box27029_15_gram83_left_eq : splitChild? row27029Orientation.signs box27029_15_gram83_run0 0 0 3 11 (-51486927209986) false = box27029_15_gram83_left := by decide +kernel

def box27029_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram83_run0 0 0 3 11 (-51486927209986) true).map Grid.toRows)
def box27029_15_gram83_right : Option (Grid 12) := box27029_15_gram83_rightRows.map Grid.ofRows
theorem box27029_15_gram83_right_eq : splitChild? row27029Orientation.signs box27029_15_gram83_run0 0 0 3 11 (-51486927209986) true = box27029_15_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
