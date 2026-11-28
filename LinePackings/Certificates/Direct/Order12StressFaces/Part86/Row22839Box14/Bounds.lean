module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box22839_14_start : Option (Grid 12) := box22839_14_startRows.map Grid.ofRows
theorem box22839_14_start_eq : (some (angleStart row22839Pattern row22839Cuts (208959985835573, 209329421742506))) = box22839_14_start := by decide +kernel

def box22839_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_start.bind (run row22839Orientation.signs 15 0x8051503150212130321064a9b3a9a0932153857153717351325185312130))).map Grid.toRows)
def box22839_14_gram0_run0 : Option (Grid 12) := box22839_14_gram0_run0Rows.map Grid.ofRows
theorem box22839_14_gram0_run0_eq : (box22839_14_start.bind (run row22839Orientation.signs 15 0x8051503150212130321064a9b3a9a0932153857153717351325185312130)) = box22839_14_gram0_run0 := by decide +kernel

theorem box22839_14_gram0_run : box22839_14_start.bind (run row22839Orientation.signs 15 0x8051503150212130321064a9b3a9a0932153857153717351325185312130) = box22839_14_gram0_run0 :=
  box22839_14_gram0_run0_eq

def box22839_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram0_run0 0 0 4 5 (111806753568423) false).map Grid.toRows)
def box22839_14_gram0_left : Option (Grid 12) := box22839_14_gram0_leftRows.map Grid.ofRows
theorem box22839_14_gram0_left_eq : splitChild? row22839Orientation.signs box22839_14_gram0_run0 0 0 4 5 (111806753568423) false = box22839_14_gram0_left := by decide +kernel

def box22839_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram0_run0 0 0 4 5 (111806753568423) true).map Grid.toRows)
def box22839_14_gram0_right : Option (Grid 12) := box22839_14_gram0_rightRows.map Grid.ofRows
theorem box22839_14_gram0_right_eq : splitChild? row22839Orientation.signs box22839_14_gram0_run0 0 0 4 5 (111806753568423) true = box22839_14_gram0_right := by decide +kernel

def box22839_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram0_left.bind (run row22839Orientation.signs 8 0x2130a587753232102153a74343519541))).map Grid.toRows)
def box22839_14_gram1_run0 : Option (Grid 12) := box22839_14_gram1_run0Rows.map Grid.ofRows
theorem box22839_14_gram1_run0_eq : (box22839_14_gram0_left.bind (run row22839Orientation.signs 8 0x2130a587753232102153a74343519541)) = box22839_14_gram1_run0 := by decide +kernel

theorem box22839_14_gram1_run : box22839_14_gram0_left.bind (run row22839Orientation.signs 8 0x2130a587753232102153a74343519541) = box22839_14_gram1_run0 :=
  box22839_14_gram1_run0_eq

def box22839_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram1_run0 0 0 4 5 (72262136199548) false).map Grid.toRows)
def box22839_14_gram1_left : Option (Grid 12) := box22839_14_gram1_leftRows.map Grid.ofRows
theorem box22839_14_gram1_left_eq : splitChild? row22839Orientation.signs box22839_14_gram1_run0 0 0 4 5 (72262136199548) false = box22839_14_gram1_left := by decide +kernel

def box22839_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram1_run0 0 0 4 5 (72262136199548) true).map Grid.toRows)
def box22839_14_gram1_right : Option (Grid 12) := box22839_14_gram1_rightRows.map Grid.ofRows
theorem box22839_14_gram1_right_eq : splitChild? row22839Orientation.signs box22839_14_gram1_run0 0 0 4 5 (72262136199548) true = box22839_14_gram1_right := by decide +kernel

theorem box22839_14_gram9_run : box22839_14_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram1_right

def box22839_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram1_right 0 0 0 5 (179132462528967) false).map Grid.toRows)
def box22839_14_gram9_left : Option (Grid 12) := box22839_14_gram9_leftRows.map Grid.ofRows
theorem box22839_14_gram9_left_eq : splitChild? row22839Orientation.signs box22839_14_gram1_right 0 0 0 5 (179132462528967) false = box22839_14_gram9_left := by decide +kernel

def box22839_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram1_right 0 0 0 5 (179132462528967) true).map Grid.toRows)
def box22839_14_gram9_right : Option (Grid 12) := box22839_14_gram9_rightRows.map Grid.ofRows
theorem box22839_14_gram9_right_eq : splitChild? row22839Orientation.signs box22839_14_gram1_right 0 0 0 5 (179132462528967) true = box22839_14_gram9_right := by decide +kernel

def box22839_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram0_right.bind (run row22839Orientation.signs 14 0x32105487215384302130321021532130321021534390213032102153))).map Grid.toRows)
def box22839_14_gram46_run0 : Option (Grid 12) := box22839_14_gram46_run0Rows.map Grid.ofRows
theorem box22839_14_gram46_run0_eq : (box22839_14_gram0_right.bind (run row22839Orientation.signs 14 0x32105487215384302130321021532130321021534390213032102153)) = box22839_14_gram46_run0 := by decide +kernel

theorem box22839_14_gram46_run : box22839_14_gram0_right.bind (run row22839Orientation.signs 14 0x32105487215384302130321021532130321021534390213032102153) = box22839_14_gram46_run0 :=
  box22839_14_gram46_run0_eq

def box22839_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram46_run0 0 0 4 5 (147434549342989) false).map Grid.toRows)
def box22839_14_gram46_left : Option (Grid 12) := box22839_14_gram46_leftRows.map Grid.ofRows
theorem box22839_14_gram46_left_eq : splitChild? row22839Orientation.signs box22839_14_gram46_run0 0 0 4 5 (147434549342989) false = box22839_14_gram46_left := by decide +kernel

def box22839_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram46_run0 0 0 4 5 (147434549342989) true).map Grid.toRows)
def box22839_14_gram46_right : Option (Grid 12) := box22839_14_gram46_rightRows.map Grid.ofRows
theorem box22839_14_gram46_right_eq : splitChild? row22839Orientation.signs box22839_14_gram46_run0 0 0 4 5 (147434549342989) true = box22839_14_gram46_right := by decide +kernel

def box22839_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram46_left.bind (run row22839Orientation.signs 3 0x649040519541))).map Grid.toRows)
def box22839_14_gram47_run0 : Option (Grid 12) := box22839_14_gram47_run0Rows.map Grid.ofRows
theorem box22839_14_gram47_run0_eq : (box22839_14_gram46_left.bind (run row22839Orientation.signs 3 0x649040519541)) = box22839_14_gram47_run0 := by decide +kernel

theorem box22839_14_gram47_run : box22839_14_gram46_left.bind (run row22839Orientation.signs 3 0x649040519541) = box22839_14_gram47_run0 :=
  box22839_14_gram47_run0_eq

def box22839_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram47_run0 0 0 0 5 (179132462528967) false).map Grid.toRows)
def box22839_14_gram47_left : Option (Grid 12) := box22839_14_gram47_leftRows.map Grid.ofRows
theorem box22839_14_gram47_left_eq : splitChild? row22839Orientation.signs box22839_14_gram47_run0 0 0 0 5 (179132462528967) false = box22839_14_gram47_left := by decide +kernel

def box22839_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram47_run0 0 0 0 5 (179132462528967) true).map Grid.toRows)
def box22839_14_gram47_right : Option (Grid 12) := box22839_14_gram47_rightRows.map Grid.ofRows
theorem box22839_14_gram47_right_eq : splitChild? row22839Orientation.signs box22839_14_gram47_run0 0 0 0 5 (179132462528967) true = box22839_14_gram47_right := by decide +kernel

theorem box22839_14_gram51_run : box22839_14_gram47_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram47_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram47_right

def box22839_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram47_right 0 0 4 5 (129620651455706) false).map Grid.toRows)
def box22839_14_gram51_left : Option (Grid 12) := box22839_14_gram51_leftRows.map Grid.ofRows
theorem box22839_14_gram51_left_eq : splitChild? row22839Orientation.signs box22839_14_gram47_right 0 0 4 5 (129620651455706) false = box22839_14_gram51_left := by decide +kernel

def box22839_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram47_right 0 0 4 5 (129620651455706) true).map Grid.toRows)
def box22839_14_gram51_right : Option (Grid 12) := box22839_14_gram51_rightRows.map Grid.ofRows
theorem box22839_14_gram51_right_eq : splitChild? row22839Orientation.signs box22839_14_gram47_right 0 0 4 5 (129620651455706) true = box22839_14_gram51_right := by decide +kernel

theorem box22839_14_gram52_run : box22839_14_gram51_left.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram51_left :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram51_left

def box22839_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram51_left 0 0 0 5 (194230942135736) false).map Grid.toRows)
def box22839_14_gram52_left : Option (Grid 12) := box22839_14_gram52_leftRows.map Grid.ofRows
theorem box22839_14_gram52_left_eq : splitChild? row22839Orientation.signs box22839_14_gram51_left 0 0 0 5 (194230942135736) false = box22839_14_gram52_left := by decide +kernel

def box22839_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram51_left 0 0 0 5 (194230942135736) true).map Grid.toRows)
def box22839_14_gram52_right : Option (Grid 12) := box22839_14_gram52_rightRows.map Grid.ofRows
theorem box22839_14_gram52_right_eq : splitChild? row22839Orientation.signs box22839_14_gram51_left 0 0 0 5 (194230942135736) true = box22839_14_gram52_right := by decide +kernel

theorem box22839_14_gram60_run : box22839_14_gram52_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram52_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram52_right

def box22839_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram52_right 0 0 4 5 (120713702512064) false).map Grid.toRows)
def box22839_14_gram60_left : Option (Grid 12) := box22839_14_gram60_leftRows.map Grid.ofRows
theorem box22839_14_gram60_left_eq : splitChild? row22839Orientation.signs box22839_14_gram52_right 0 0 4 5 (120713702512064) false = box22839_14_gram60_left := by decide +kernel

def box22839_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram52_right 0 0 4 5 (120713702512064) true).map Grid.toRows)
def box22839_14_gram60_right : Option (Grid 12) := box22839_14_gram60_rightRows.map Grid.ofRows
theorem box22839_14_gram60_right_eq : splitChild? row22839Orientation.signs box22839_14_gram52_right 0 0 4 5 (120713702512064) true = box22839_14_gram60_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
