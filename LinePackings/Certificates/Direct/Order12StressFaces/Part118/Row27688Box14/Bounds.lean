module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27688_14_start : Option (Grid 12) := box27688_14_startRows.map Grid.ofRows
theorem box27688_14_start_eq : (some (angleStart row27688Pattern row27688Cuts (208959985835573, 209329421742506))) = box27688_14_start := by decide +kernel

def box27688_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_start.bind (run row27688Orientation.signs 18 0x321021303210213032102130321076b2213073a896b7a4b742b7b397b27676b254814390))).map Grid.toRows)
def box27688_14_gram0_run0 : Option (Grid 12) := box27688_14_gram0_run0Rows.map Grid.ofRows
theorem box27688_14_gram0_run0_eq : (box27688_14_start.bind (run row27688Orientation.signs 18 0x321021303210213032102130321076b2213073a896b7a4b742b7b397b27676b254814390)) = box27688_14_gram0_run0 := by decide +kernel

theorem box27688_14_gram0_run : box27688_14_start.bind (run row27688Orientation.signs 18 0x321021303210213032102130321076b2213073a896b7a4b742b7b397b27676b254814390) = box27688_14_gram0_run0 :=
  box27688_14_gram0_run0_eq

def box27688_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram0_run0 0 0 1 7 (-115280204358798) false).map Grid.toRows)
def box27688_14_gram0_left : Option (Grid 12) := box27688_14_gram0_leftRows.map Grid.ofRows
theorem box27688_14_gram0_left_eq : splitChild? row27688Orientation.signs box27688_14_gram0_run0 0 0 1 7 (-115280204358798) false = box27688_14_gram0_left := by decide +kernel

def box27688_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram0_run0 0 0 1 7 (-115280204358798) true).map Grid.toRows)
def box27688_14_gram0_right : Option (Grid 12) := box27688_14_gram0_rightRows.map Grid.ofRows
theorem box27688_14_gram0_right_eq : splitChild? row27688Orientation.signs box27688_14_gram0_run0 0 0 1 7 (-115280204358798) true = box27688_14_gram0_right := by decide +kernel

theorem box27688_14_gram16_run : box27688_14_gram0_right.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram0_right :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram0_right

def box27688_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram0_right 0 0 3 7 (103904103528703) false).map Grid.toRows)
def box27688_14_gram16_left : Option (Grid 12) := box27688_14_gram16_leftRows.map Grid.ofRows
theorem box27688_14_gram16_left_eq : splitChild? row27688Orientation.signs box27688_14_gram0_right 0 0 3 7 (103904103528703) false = box27688_14_gram16_left := by decide +kernel

def box27688_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram0_right 0 0 3 7 (103904103528703) true).map Grid.toRows)
def box27688_14_gram16_right : Option (Grid 12) := box27688_14_gram16_rightRows.map Grid.ofRows
theorem box27688_14_gram16_right_eq : splitChild? row27688Orientation.signs box27688_14_gram0_right 0 0 3 7 (103904103528703) true = box27688_14_gram16_right := by decide +kernel

theorem box27688_14_gram17_run : box27688_14_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram16_left

def box27688_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram16_left 0 0 1 7 (-72029283308754) false).map Grid.toRows)
def box27688_14_gram17_left : Option (Grid 12) := box27688_14_gram17_leftRows.map Grid.ofRows
theorem box27688_14_gram17_left_eq : splitChild? row27688Orientation.signs box27688_14_gram16_left 0 0 1 7 (-72029283308754) false = box27688_14_gram17_left := by decide +kernel

def box27688_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram16_left 0 0 1 7 (-72029283308754) true).map Grid.toRows)
def box27688_14_gram17_right : Option (Grid 12) := box27688_14_gram17_rightRows.map Grid.ofRows
theorem box27688_14_gram17_right_eq : splitChild? row27688Orientation.signs box27688_14_gram16_left 0 0 1 7 (-72029283308754) true = box27688_14_gram17_right := by decide +kernel

theorem box27688_14_gram18_run : box27688_14_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram17_left

def box27688_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram17_left 0 0 3 7 (66341232893706) false).map Grid.toRows)
def box27688_14_gram18_left : Option (Grid 12) := box27688_14_gram18_leftRows.map Grid.ofRows
theorem box27688_14_gram18_left_eq : splitChild? row27688Orientation.signs box27688_14_gram17_left 0 0 3 7 (66341232893706) false = box27688_14_gram18_left := by decide +kernel

def box27688_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram17_left 0 0 3 7 (66341232893706) true).map Grid.toRows)
def box27688_14_gram18_right : Option (Grid 12) := box27688_14_gram18_rightRows.map Grid.ofRows
theorem box27688_14_gram18_right_eq : splitChild? row27688Orientation.signs box27688_14_gram17_left 0 0 3 7 (66341232893706) true = box27688_14_gram18_right := by decide +kernel

theorem box27688_14_gram19_run : box27688_14_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram18_left

def box27688_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram18_left 0 0 1 7 (-93654743833776) false).map Grid.toRows)
def box27688_14_gram19_left : Option (Grid 12) := box27688_14_gram19_leftRows.map Grid.ofRows
theorem box27688_14_gram19_left_eq : splitChild? row27688Orientation.signs box27688_14_gram18_left 0 0 1 7 (-93654743833776) false = box27688_14_gram19_left := by decide +kernel

def box27688_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram18_left 0 0 1 7 (-93654743833776) true).map Grid.toRows)
def box27688_14_gram19_right : Option (Grid 12) := box27688_14_gram19_rightRows.map Grid.ofRows
theorem box27688_14_gram19_right_eq : splitChild? row27688Orientation.signs box27688_14_gram18_left 0 0 1 7 (-93654743833776) true = box27688_14_gram19_right := by decide +kernel

theorem box27688_14_gram43_run : box27688_14_gram19_right.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram19_right :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram19_right

def box27688_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram19_right 0 0 3 7 (47559797576208) false).map Grid.toRows)
def box27688_14_gram43_left : Option (Grid 12) := box27688_14_gram43_leftRows.map Grid.ofRows
theorem box27688_14_gram43_left_eq : splitChild? row27688Orientation.signs box27688_14_gram19_right 0 0 3 7 (47559797576208) false = box27688_14_gram43_left := by decide +kernel

def box27688_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram19_right 0 0 3 7 (47559797576208) true).map Grid.toRows)
def box27688_14_gram43_right : Option (Grid 12) := box27688_14_gram43_rightRows.map Grid.ofRows
theorem box27688_14_gram43_right_eq : splitChild? row27688Orientation.signs box27688_14_gram19_right 0 0 3 7 (47559797576208) true = box27688_14_gram43_right := by decide +kernel

def box27688_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram43_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
def box27688_14_gram44_run0 : Option (Grid 12) := box27688_14_gram44_run0Rows.map Grid.ofRows
theorem box27688_14_gram44_run0_eq : (box27688_14_gram43_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_14_gram44_run0 := by decide +kernel

theorem box27688_14_gram44_run : box27688_14_gram43_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_14_gram44_run0 :=
  box27688_14_gram44_run0_eq

def box27688_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram44_run0 0 0 1 7 (-82842013571265) false).map Grid.toRows)
def box27688_14_gram44_left : Option (Grid 12) := box27688_14_gram44_leftRows.map Grid.ofRows
theorem box27688_14_gram44_left_eq : splitChild? row27688Orientation.signs box27688_14_gram44_run0 0 0 1 7 (-82842013571265) false = box27688_14_gram44_left := by decide +kernel

def box27688_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram44_run0 0 0 1 7 (-82842013571265) true).map Grid.toRows)
def box27688_14_gram44_right : Option (Grid 12) := box27688_14_gram44_rightRows.map Grid.ofRows
theorem box27688_14_gram44_right_eq : splitChild? row27688Orientation.signs box27688_14_gram44_run0 0 0 1 7 (-82842013571265) true = box27688_14_gram44_right := by decide +kernel

def box27688_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram17_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
def box27688_14_gram85_run0 : Option (Grid 12) := box27688_14_gram85_run0Rows.map Grid.ofRows
theorem box27688_14_gram85_run0_eq : (box27688_14_gram17_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_14_gram85_run0 := by decide +kernel

theorem box27688_14_gram85_run : box27688_14_gram17_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_14_gram85_run0 :=
  box27688_14_gram85_run0_eq

def box27688_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram85_run0 0 0 3 7 (66341232893706) false).map Grid.toRows)
def box27688_14_gram85_left : Option (Grid 12) := box27688_14_gram85_leftRows.map Grid.ofRows
theorem box27688_14_gram85_left_eq : splitChild? row27688Orientation.signs box27688_14_gram85_run0 0 0 3 7 (66341232893706) false = box27688_14_gram85_left := by decide +kernel

def box27688_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram85_run0 0 0 3 7 (66341232893706) true).map Grid.toRows)
def box27688_14_gram85_right : Option (Grid 12) := box27688_14_gram85_rightRows.map Grid.ofRows
theorem box27688_14_gram85_right_eq : splitChild? row27688Orientation.signs box27688_14_gram85_run0 0 0 3 7 (66341232893706) true = box27688_14_gram85_right := by decide +kernel

theorem box27688_14_gram86_run : box27688_14_gram85_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram85_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram85_left

def box27688_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram85_left 0 0 1 7 (-50403822783732) false).map Grid.toRows)
def box27688_14_gram86_left : Option (Grid 12) := box27688_14_gram86_leftRows.map Grid.ofRows
theorem box27688_14_gram86_left_eq : splitChild? row27688Orientation.signs box27688_14_gram85_left 0 0 1 7 (-50403822783732) false = box27688_14_gram86_left := by decide +kernel

def box27688_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram85_left 0 0 1 7 (-50403822783732) true).map Grid.toRows)
def box27688_14_gram86_right : Option (Grid 12) := box27688_14_gram86_rightRows.map Grid.ofRows
theorem box27688_14_gram86_right_eq : splitChild? row27688Orientation.signs box27688_14_gram85_left 0 0 1 7 (-50403822783732) true = box27688_14_gram86_right := by decide +kernel

theorem box27688_14_gram87_run : box27688_14_gram86_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram86_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram86_left

def box27688_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram86_left 0 0 3 7 (47559797576208) false).map Grid.toRows)
def box27688_14_gram87_left : Option (Grid 12) := box27688_14_gram87_leftRows.map Grid.ofRows
theorem box27688_14_gram87_left_eq : splitChild? row27688Orientation.signs box27688_14_gram86_left 0 0 3 7 (47559797576208) false = box27688_14_gram87_left := by decide +kernel

def box27688_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram86_left 0 0 3 7 (47559797576208) true).map Grid.toRows)
def box27688_14_gram87_right : Option (Grid 12) := box27688_14_gram87_rightRows.map Grid.ofRows
theorem box27688_14_gram87_right_eq : splitChild? row27688Orientation.signs box27688_14_gram86_left 0 0 3 7 (47559797576208) true = box27688_14_gram87_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
