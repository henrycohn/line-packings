module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12898_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12898_15_start : Option (Grid 12) := box12898_15_startRows.map Grid.ofRows
theorem box12898_15_start_eq : (some (angleStart row12898Pattern row12898Cuts (209329421742506, 209698857649439))) = box12898_15_start := by decide +kernel

def box12898_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_start.bind (run row12898Orientation.signs 10 0x21306032326060323260a9426032b29564a3a263))).map Grid.toRows)
def box12898_15_gram0_run0 : Option (Grid 12) := box12898_15_gram0_run0Rows.map Grid.ofRows
theorem box12898_15_gram0_run0_eq : (box12898_15_start.bind (run row12898Orientation.signs 10 0x21306032326060323260a9426032b29564a3a263)) = box12898_15_gram0_run0 := by decide +kernel

theorem box12898_15_gram0_run : box12898_15_start.bind (run row12898Orientation.signs 10 0x21306032326060323260a9426032b29564a3a263) = box12898_15_gram0_run0 :=
  box12898_15_gram0_run0_eq

def box12898_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram0_run0 0 0 6 7 (119787614801520) false).map Grid.toRows)
def box12898_15_gram0_left : Option (Grid 12) := box12898_15_gram0_leftRows.map Grid.ofRows
theorem box12898_15_gram0_left_eq : splitChild? row12898Orientation.signs box12898_15_gram0_run0 0 0 6 7 (119787614801520) false = box12898_15_gram0_left := by decide +kernel

def box12898_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram0_run0 0 0 6 7 (119787614801520) true).map Grid.toRows)
def box12898_15_gram0_right : Option (Grid 12) := box12898_15_gram0_rightRows.map Grid.ofRows
theorem box12898_15_gram0_right_eq : splitChild? row12898Orientation.signs box12898_15_gram0_run0 0 0 6 7 (119787614801520) true = box12898_15_gram0_right := by decide +kernel

theorem box12898_15_gram1_run : box12898_15_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram0_left

def box12898_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram0_left 0 0 7 8 (117282897398217) false).map Grid.toRows)
def box12898_15_gram1_left : Option (Grid 12) := box12898_15_gram1_leftRows.map Grid.ofRows
theorem box12898_15_gram1_left_eq : splitChild? row12898Orientation.signs box12898_15_gram0_left 0 0 7 8 (117282897398217) false = box12898_15_gram1_left := by decide +kernel

def box12898_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram0_left 0 0 7 8 (117282897398217) true).map Grid.toRows)
def box12898_15_gram1_right : Option (Grid 12) := box12898_15_gram1_rightRows.map Grid.ofRows
theorem box12898_15_gram1_right_eq : splitChild? row12898Orientation.signs box12898_15_gram0_left 0 0 7 8 (117282897398217) true = box12898_15_gram1_right := by decide +kernel

theorem box12898_15_gram43_run : box12898_15_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram1_right

def box12898_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram1_right 0 0 6 7 (74831993377561) false).map Grid.toRows)
def box12898_15_gram43_left : Option (Grid 12) := box12898_15_gram43_leftRows.map Grid.ofRows
theorem box12898_15_gram43_left_eq : splitChild? row12898Orientation.signs box12898_15_gram1_right 0 0 6 7 (74831993377561) false = box12898_15_gram43_left := by decide +kernel

def box12898_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram1_right 0 0 6 7 (74831993377561) true).map Grid.toRows)
def box12898_15_gram43_right : Option (Grid 12) := box12898_15_gram43_rightRows.map Grid.ofRows
theorem box12898_15_gram43_right_eq : splitChild? row12898Orientation.signs box12898_15_gram1_right 0 0 6 7 (74831993377561) true = box12898_15_gram43_right := by decide +kernel

theorem box12898_15_gram44_run : box12898_15_gram43_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram43_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram43_left

def box12898_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram43_left 0 0 7 8 (159047404308879) false).map Grid.toRows)
def box12898_15_gram44_left : Option (Grid 12) := box12898_15_gram44_leftRows.map Grid.ofRows
theorem box12898_15_gram44_left_eq : splitChild? row12898Orientation.signs box12898_15_gram43_left 0 0 7 8 (159047404308879) false = box12898_15_gram44_left := by decide +kernel

def box12898_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram43_left 0 0 7 8 (159047404308879) true).map Grid.toRows)
def box12898_15_gram44_right : Option (Grid 12) := box12898_15_gram44_rightRows.map Grid.ofRows
theorem box12898_15_gram44_right_eq : splitChild? row12898Orientation.signs box12898_15_gram43_left 0 0 7 8 (159047404308879) true = box12898_15_gram44_right := by decide +kernel

theorem box12898_15_gram45_run : box12898_15_gram44_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram44_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram44_left

def box12898_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram44_left 0 0 6 7 (52354182665581) false).map Grid.toRows)
def box12898_15_gram45_left : Option (Grid 12) := box12898_15_gram45_leftRows.map Grid.ofRows
theorem box12898_15_gram45_left_eq : splitChild? row12898Orientation.signs box12898_15_gram44_left 0 0 6 7 (52354182665581) false = box12898_15_gram45_left := by decide +kernel

def box12898_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram44_left 0 0 6 7 (52354182665581) true).map Grid.toRows)
def box12898_15_gram45_right : Option (Grid 12) := box12898_15_gram45_rightRows.map Grid.ofRows
theorem box12898_15_gram45_right_eq : splitChild? row12898Orientation.signs box12898_15_gram44_left 0 0 6 7 (52354182665581) true = box12898_15_gram45_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
