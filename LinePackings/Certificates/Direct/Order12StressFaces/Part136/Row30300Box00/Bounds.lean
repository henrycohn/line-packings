module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box30300_0_start : Option (Grid 12) := box30300_0_startRows.map Grid.ofRows
theorem box30300_0_start_eq : (some (angleStart row30300Pattern row30300Cuts (203787883138514, 204157319045446))) = box30300_0_start := by decide +kernel

def box30300_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498))).map Grid.toRows)
def box30300_0_gram0_run0 : Option (Grid 12) := box30300_0_gram0_run0Rows.map Grid.ofRows
theorem box30300_0_gram0_run0_eq : (box30300_0_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498)) = box30300_0_gram0_run0 := by decide +kernel

theorem box30300_0_gram0_run : box30300_0_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498) = box30300_0_gram0_run0 :=
  box30300_0_gram0_run0_eq

def box30300_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram0_run0 0 0 4 5 (108883598559678) false).map Grid.toRows)
def box30300_0_gram0_left : Option (Grid 12) := box30300_0_gram0_leftRows.map Grid.ofRows
theorem box30300_0_gram0_left_eq : splitChild? row30300Orientation.signs box30300_0_gram0_run0 0 0 4 5 (108883598559678) false = box30300_0_gram0_left := by decide +kernel

def box30300_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram0_run0 0 0 4 5 (108883598559678) true).map Grid.toRows)
def box30300_0_gram0_right : Option (Grid 12) := box30300_0_gram0_rightRows.map Grid.ofRows
theorem box30300_0_gram0_right_eq : splitChild? row30300Orientation.signs box30300_0_gram0_run0 0 0 4 5 (108883598559678) true = box30300_0_gram0_right := by decide +kernel

theorem box30300_0_gram1_run : box30300_0_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram0_left

def box30300_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram0_left 0 0 5 6 (104655974848984) false).map Grid.toRows)
def box30300_0_gram1_left : Option (Grid 12) := box30300_0_gram1_leftRows.map Grid.ofRows
theorem box30300_0_gram1_left_eq : splitChild? row30300Orientation.signs box30300_0_gram0_left 0 0 5 6 (104655974848984) false = box30300_0_gram1_left := by decide +kernel

def box30300_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram0_left 0 0 5 6 (104655974848984) true).map Grid.toRows)
def box30300_0_gram1_right : Option (Grid 12) := box30300_0_gram1_rightRows.map Grid.ofRows
theorem box30300_0_gram1_right_eq : splitChild? row30300Orientation.signs box30300_0_gram0_left 0 0 5 6 (104655974848984) true = box30300_0_gram1_right := by decide +kernel

def box30300_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram0_right.bind (run row30300Orientation.signs 6 0xa0525320b465a25450425041))).map Grid.toRows)
def box30300_0_gram60_run0 : Option (Grid 12) := box30300_0_gram60_run0Rows.map Grid.ofRows
theorem box30300_0_gram60_run0_eq : (box30300_0_gram0_right.bind (run row30300Orientation.signs 6 0xa0525320b465a25450425041)) = box30300_0_gram60_run0 := by decide +kernel

theorem box30300_0_gram60_run : box30300_0_gram0_right.bind (run row30300Orientation.signs 6 0xa0525320b465a25450425041) = box30300_0_gram60_run0 :=
  box30300_0_gram60_run0_eq

def box30300_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram60_run0 0 0 5 6 (77580387341304) false).map Grid.toRows)
def box30300_0_gram60_left : Option (Grid 12) := box30300_0_gram60_leftRows.map Grid.ofRows
theorem box30300_0_gram60_left_eq : splitChild? row30300Orientation.signs box30300_0_gram60_run0 0 0 5 6 (77580387341304) false = box30300_0_gram60_left := by decide +kernel

def box30300_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram60_run0 0 0 5 6 (77580387341304) true).map Grid.toRows)
def box30300_0_gram60_right : Option (Grid 12) := box30300_0_gram60_rightRows.map Grid.ofRows
theorem box30300_0_gram60_right_eq : splitChild? row30300Orientation.signs box30300_0_gram60_run0 0 0 5 6 (77580387341304) true = box30300_0_gram60_right := by decide +kernel

def box30300_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram60_left.bind (run row30300Orientation.signs 3 0x904140515486))).map Grid.toRows)
def box30300_0_gram61_run0 : Option (Grid 12) := box30300_0_gram61_run0Rows.map Grid.ofRows
theorem box30300_0_gram61_run0_eq : (box30300_0_gram60_left.bind (run row30300Orientation.signs 3 0x904140515486)) = box30300_0_gram61_run0 := by decide +kernel

theorem box30300_0_gram61_run : box30300_0_gram60_left.bind (run row30300Orientation.signs 3 0x904140515486) = box30300_0_gram61_run0 :=
  box30300_0_gram61_run0_eq

def box30300_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram61_run0 0 0 4 5 (147102096241197) false).map Grid.toRows)
def box30300_0_gram61_left : Option (Grid 12) := box30300_0_gram61_leftRows.map Grid.ofRows
theorem box30300_0_gram61_left_eq : splitChild? row30300Orientation.signs box30300_0_gram61_run0 0 0 4 5 (147102096241197) false = box30300_0_gram61_left := by decide +kernel

def box30300_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram61_run0 0 0 4 5 (147102096241197) true).map Grid.toRows)
def box30300_0_gram61_right : Option (Grid 12) := box30300_0_gram61_rightRows.map Grid.ofRows
theorem box30300_0_gram61_right_eq : splitChild? row30300Orientation.signs box30300_0_gram61_run0 0 0 4 5 (147102096241197) true = box30300_0_gram61_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
