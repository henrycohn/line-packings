module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27136_13_start : Option (Grid 12) := box27136_13_startRows.map Grid.ofRows
theorem box27136_13_start_eq : (some (angleStart row27136Pattern row27136Cuts (208590549928640, 208959985835573))) = box27136_13_start := by decide +kernel

def box27136_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_start.bind (run row27136Orientation.signs 13 0x21303210927676922130321092764297719454a3a04390412130))).map Grid.toRows)
def box27136_13_gram0_run0 : Option (Grid 12) := box27136_13_gram0_run0Rows.map Grid.ofRows
theorem box27136_13_gram0_run0_eq : (box27136_13_start.bind (run row27136Orientation.signs 13 0x21303210927676922130321092764297719454a3a04390412130)) = box27136_13_gram0_run0 := by decide +kernel

theorem box27136_13_gram0_run : box27136_13_start.bind (run row27136Orientation.signs 13 0x21303210927676922130321092764297719454a3a04390412130) = box27136_13_gram0_run0 :=
  box27136_13_gram0_run0_eq

def box27136_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_run0 0 0 3 7 (120321873988820) false).map Grid.toRows)
def box27136_13_gram0_left : Option (Grid 12) := box27136_13_gram0_leftRows.map Grid.ofRows
theorem box27136_13_gram0_left_eq : splitChild? row27136Orientation.signs box27136_13_gram0_run0 0 0 3 7 (120321873988820) false = box27136_13_gram0_left := by decide +kernel

def box27136_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_run0 0 0 3 7 (120321873988820) true).map Grid.toRows)
def box27136_13_gram0_right : Option (Grid 12) := box27136_13_gram0_rightRows.map Grid.ofRows
theorem box27136_13_gram0_right_eq : splitChild? row27136Orientation.signs box27136_13_gram0_run0 0 0 3 7 (120321873988820) true = box27136_13_gram0_right := by decide +kernel

theorem box27136_13_gram36_run : box27136_13_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram0_right

def box27136_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_right 0 0 4 7 (-82526200656949) false).map Grid.toRows)
def box27136_13_gram36_left : Option (Grid 12) := box27136_13_gram36_leftRows.map Grid.ofRows
theorem box27136_13_gram36_left_eq : splitChild? row27136Orientation.signs box27136_13_gram0_right 0 0 4 7 (-82526200656949) false = box27136_13_gram36_left := by decide +kernel

def box27136_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_right 0 0 4 7 (-82526200656949) true).map Grid.toRows)
def box27136_13_gram36_right : Option (Grid 12) := box27136_13_gram36_rightRows.map Grid.ofRows
theorem box27136_13_gram36_right_eq : splitChild? row27136Orientation.signs box27136_13_gram0_right 0 0 4 7 (-82526200656949) true = box27136_13_gram36_right := by decide +kernel

theorem box27136_13_gram38_run : box27136_13_gram36_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram36_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram36_right

def box27136_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram36_right 0 0 3 7 (164640929912196) false).map Grid.toRows)
def box27136_13_gram38_left : Option (Grid 12) := box27136_13_gram38_leftRows.map Grid.ofRows
theorem box27136_13_gram38_left_eq : splitChild? row27136Orientation.signs box27136_13_gram36_right 0 0 3 7 (164640929912196) false = box27136_13_gram38_left := by decide +kernel

def box27136_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram36_right 0 0 3 7 (164640929912196) true).map Grid.toRows)
def box27136_13_gram38_right : Option (Grid 12) := box27136_13_gram38_rightRows.map Grid.ofRows
theorem box27136_13_gram38_right_eq : splitChild? row27136Orientation.signs box27136_13_gram36_right 0 0 3 7 (164640929912196) true = box27136_13_gram38_right := by decide +kernel

theorem box27136_13_gram39_run : box27136_13_gram38_left.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram38_left :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram38_left

def box27136_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram38_left 0 0 4 7 (-55104246379639) false).map Grid.toRows)
def box27136_13_gram39_left : Option (Grid 12) := box27136_13_gram39_leftRows.map Grid.ofRows
theorem box27136_13_gram39_left_eq : splitChild? row27136Orientation.signs box27136_13_gram38_left 0 0 4 7 (-55104246379639) false = box27136_13_gram39_left := by decide +kernel

def box27136_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram38_left 0 0 4 7 (-55104246379639) true).map Grid.toRows)
def box27136_13_gram39_right : Option (Grid 12) := box27136_13_gram39_rightRows.map Grid.ofRows
theorem box27136_13_gram39_right_eq : splitChild? row27136Orientation.signs box27136_13_gram38_left 0 0 4 7 (-55104246379639) true = box27136_13_gram39_right := by decide +kernel

def box27136_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram39_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974))).map Grid.toRows)
def box27136_13_gram40_run0 : Option (Grid 12) := box27136_13_gram40_run0Rows.map Grid.ofRows
theorem box27136_13_gram40_run0_eq : (box27136_13_gram39_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974)) = box27136_13_gram40_run0 := by decide +kernel

theorem box27136_13_gram40_run : box27136_13_gram39_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974) = box27136_13_gram40_run0 :=
  box27136_13_gram40_run0_eq

def box27136_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram40_run0 0 0 3 7 (142481401950508) false).map Grid.toRows)
def box27136_13_gram40_left : Option (Grid 12) := box27136_13_gram40_leftRows.map Grid.ofRows
theorem box27136_13_gram40_left_eq : splitChild? row27136Orientation.signs box27136_13_gram40_run0 0 0 3 7 (142481401950508) false = box27136_13_gram40_left := by decide +kernel

def box27136_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram40_run0 0 0 3 7 (142481401950508) true).map Grid.toRows)
def box27136_13_gram40_right : Option (Grid 12) := box27136_13_gram40_rightRows.map Grid.ofRows
theorem box27136_13_gram40_right_eq : splitChild? row27136Orientation.signs box27136_13_gram40_run0 0 0 3 7 (142481401950508) true = box27136_13_gram40_right := by decide +kernel

theorem box27136_13_gram41_run : box27136_13_gram40_left.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram40_left :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram40_left

def box27136_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram40_left 0 0 4 7 (-68815223518294) false).map Grid.toRows)
def box27136_13_gram41_left : Option (Grid 12) := box27136_13_gram41_leftRows.map Grid.ofRows
theorem box27136_13_gram41_left_eq : splitChild? row27136Orientation.signs box27136_13_gram40_left 0 0 4 7 (-68815223518294) false = box27136_13_gram41_left := by decide +kernel

def box27136_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram40_left 0 0 4 7 (-68815223518294) true).map Grid.toRows)
def box27136_13_gram41_right : Option (Grid 12) := box27136_13_gram41_rightRows.map Grid.ofRows
theorem box27136_13_gram41_right_eq : splitChild? row27136Orientation.signs box27136_13_gram40_left 0 0 4 7 (-68815223518294) true = box27136_13_gram41_right := by decide +kernel

theorem box27136_13_gram75_run : box27136_13_gram39_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram39_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram39_right

def box27136_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram39_right 0 0 3 7 (142481401950508) false).map Grid.toRows)
def box27136_13_gram75_left : Option (Grid 12) := box27136_13_gram75_leftRows.map Grid.ofRows
theorem box27136_13_gram75_left_eq : splitChild? row27136Orientation.signs box27136_13_gram39_right 0 0 3 7 (142481401950508) false = box27136_13_gram75_left := by decide +kernel

def box27136_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram39_right 0 0 3 7 (142481401950508) true).map Grid.toRows)
def box27136_13_gram75_right : Option (Grid 12) := box27136_13_gram75_rightRows.map Grid.ofRows
theorem box27136_13_gram75_right_eq : splitChild? row27136Orientation.signs box27136_13_gram39_right 0 0 3 7 (142481401950508) true = box27136_13_gram75_right := by decide +kernel

def box27136_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram75_left.bind (run row27136Orientation.signs 4 0x8043847382738073))).map Grid.toRows)
def box27136_13_gram76_run0 : Option (Grid 12) := box27136_13_gram76_run0Rows.map Grid.ofRows
theorem box27136_13_gram76_run0_eq : (box27136_13_gram75_left.bind (run row27136Orientation.signs 4 0x8043847382738073)) = box27136_13_gram76_run0 := by decide +kernel

theorem box27136_13_gram76_run : box27136_13_gram75_left.bind (run row27136Orientation.signs 4 0x8043847382738073) = box27136_13_gram76_run0 :=
  box27136_13_gram76_run0_eq

def box27136_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram76_run0 0 0 4 7 (-41393269240984) false).map Grid.toRows)
def box27136_13_gram76_left : Option (Grid 12) := box27136_13_gram76_leftRows.map Grid.ofRows
theorem box27136_13_gram76_left_eq : splitChild? row27136Orientation.signs box27136_13_gram76_run0 0 0 4 7 (-41393269240984) false = box27136_13_gram76_left := by decide +kernel

def box27136_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram76_run0 0 0 4 7 (-41393269240984) true).map Grid.toRows)
def box27136_13_gram76_right : Option (Grid 12) := box27136_13_gram76_rightRows.map Grid.ofRows
theorem box27136_13_gram76_right_eq : splitChild? row27136Orientation.signs box27136_13_gram76_run0 0 0 4 7 (-41393269240984) true = box27136_13_gram76_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
