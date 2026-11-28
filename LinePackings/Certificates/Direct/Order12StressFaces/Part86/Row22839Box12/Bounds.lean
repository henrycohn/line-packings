module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box22839_12_start : Option (Grid 12) := box22839_12_startRows.map Grid.ofRows
theorem box22839_12_start_eq : (some (angleStart row22839Pattern row22839Cuts (208221114021707, 208590549928640))) = box22839_12_start := by decide +kernel

def box22839_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_start.bind (run row22839Orientation.signs 14 0x5031502164902130321064a9b3a92153857153717351325185312130))).map Grid.toRows)
def box22839_12_gram0_run0 : Option (Grid 12) := box22839_12_gram0_run0Rows.map Grid.ofRows
theorem box22839_12_gram0_run0_eq : (box22839_12_start.bind (run row22839Orientation.signs 14 0x5031502164902130321064a9b3a92153857153717351325185312130)) = box22839_12_gram0_run0 := by decide +kernel

theorem box22839_12_gram0_run : box22839_12_start.bind (run row22839Orientation.signs 14 0x5031502164902130321064a9b3a92153857153717351325185312130) = box22839_12_gram0_run0 :=
  box22839_12_gram0_run0_eq

def box22839_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram0_run0 0 0 4 5 (114479599028282) false).map Grid.toRows)
def box22839_12_gram0_left : Option (Grid 12) := box22839_12_gram0_leftRows.map Grid.ofRows
theorem box22839_12_gram0_left_eq : splitChild? row22839Orientation.signs box22839_12_gram0_run0 0 0 4 5 (114479599028282) false = box22839_12_gram0_left := by decide +kernel

def box22839_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram0_run0 0 0 4 5 (114479599028282) true).map Grid.toRows)
def box22839_12_gram0_right : Option (Grid 12) := box22839_12_gram0_rightRows.map Grid.ofRows
theorem box22839_12_gram0_right_eq : splitChild? row22839Orientation.signs box22839_12_gram0_run0 0 0 4 5 (114479599028282) true = box22839_12_gram0_right := by decide +kernel

def box22839_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram0_left.bind (run row22839Orientation.signs 12 0x213032102153213032102153213032102153a74343519541))).map Grid.toRows)
def box22839_12_gram1_run0 : Option (Grid 12) := box22839_12_gram1_run0Rows.map Grid.ofRows
theorem box22839_12_gram1_run0_eq : (box22839_12_gram0_left.bind (run row22839Orientation.signs 12 0x213032102153213032102153213032102153a74343519541)) = box22839_12_gram1_run0 := by decide +kernel

theorem box22839_12_gram1_run : box22839_12_gram0_left.bind (run row22839Orientation.signs 12 0x213032102153213032102153213032102153a74343519541) = box22839_12_gram1_run0 :=
  box22839_12_gram1_run0_eq

def box22839_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram1_run0 0 0 4 5 (72566108267025) false).map Grid.toRows)
def box22839_12_gram1_left : Option (Grid 12) := box22839_12_gram1_leftRows.map Grid.ofRows
theorem box22839_12_gram1_left_eq : splitChild? row22839Orientation.signs box22839_12_gram1_run0 0 0 4 5 (72566108267025) false = box22839_12_gram1_left := by decide +kernel

def box22839_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram1_run0 0 0 4 5 (72566108267025) true).map Grid.toRows)
def box22839_12_gram1_right : Option (Grid 12) := box22839_12_gram1_rightRows.map Grid.ofRows
theorem box22839_12_gram1_right_eq : splitChild? row22839Orientation.signs box22839_12_gram1_run0 0 0 4 5 (72566108267025) true = box22839_12_gram1_right := by decide +kernel

theorem box22839_12_gram9_run : box22839_12_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram1_right

def box22839_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram1_right 0 0 0 5 (174417470780542) false).map Grid.toRows)
def box22839_12_gram9_left : Option (Grid 12) := box22839_12_gram9_leftRows.map Grid.ofRows
theorem box22839_12_gram9_left_eq : splitChild? row22839Orientation.signs box22839_12_gram1_right 0 0 0 5 (174417470780542) false = box22839_12_gram9_left := by decide +kernel

def box22839_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram1_right 0 0 0 5 (174417470780542) true).map Grid.toRows)
def box22839_12_gram9_right : Option (Grid 12) := box22839_12_gram9_rightRows.map Grid.ofRows
theorem box22839_12_gram9_right_eq : splitChild? row22839Orientation.signs box22839_12_gram1_right 0 0 0 5 (174417470780542) true = box22839_12_gram9_right := by decide +kernel

theorem box22839_12_gram13_run : box22839_12_gram9_right.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram9_right :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram9_right

def box22839_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram9_right 0 0 4 5 (93522853647653) false).map Grid.toRows)
def box22839_12_gram13_left : Option (Grid 12) := box22839_12_gram13_leftRows.map Grid.ofRows
theorem box22839_12_gram13_left_eq : splitChild? row22839Orientation.signs box22839_12_gram9_right 0 0 4 5 (93522853647653) false = box22839_12_gram13_left := by decide +kernel

def box22839_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram9_right 0 0 4 5 (93522853647653) true).map Grid.toRows)
def box22839_12_gram13_right : Option (Grid 12) := box22839_12_gram13_rightRows.map Grid.ofRows
theorem box22839_12_gram13_right_eq : splitChild? row22839Orientation.signs box22839_12_gram9_right 0 0 4 5 (93522853647653) true = box22839_12_gram13_right := by decide +kernel

def box22839_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram0_right.bind (run row22839Orientation.signs 16 0x4390753240512130321054872153753284302130321021534390213032102153))).map Grid.toRows)
def box22839_12_gram46_run0 : Option (Grid 12) := box22839_12_gram46_run0Rows.map Grid.ofRows
theorem box22839_12_gram46_run0_eq : (box22839_12_gram0_right.bind (run row22839Orientation.signs 16 0x4390753240512130321054872153753284302130321021534390213032102153)) = box22839_12_gram46_run0 := by decide +kernel

theorem box22839_12_gram46_run : box22839_12_gram0_right.bind (run row22839Orientation.signs 16 0x4390753240512130321054872153753284302130321021534390213032102153) = box22839_12_gram46_run0 :=
  box22839_12_gram46_run0_eq

def box22839_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram46_run0 0 0 4 5 (152666164804999) false).map Grid.toRows)
def box22839_12_gram46_left : Option (Grid 12) := box22839_12_gram46_leftRows.map Grid.ofRows
theorem box22839_12_gram46_left_eq : splitChild? row22839Orientation.signs box22839_12_gram46_run0 0 0 4 5 (152666164804999) false = box22839_12_gram46_left := by decide +kernel

def box22839_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram46_run0 0 0 4 5 (152666164804999) true).map Grid.toRows)
def box22839_12_gram46_right : Option (Grid 12) := box22839_12_gram46_rightRows.map Grid.ofRows
theorem box22839_12_gram46_right_eq : splitChild? row22839Orientation.signs box22839_12_gram46_run0 0 0 4 5 (152666164804999) true = box22839_12_gram46_right := by decide +kernel

def box22839_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram46_left.bind (run row22839Orientation.signs 2 0x40519541))).map Grid.toRows)
def box22839_12_gram47_run0 : Option (Grid 12) := box22839_12_gram47_run0Rows.map Grid.ofRows
theorem box22839_12_gram47_run0_eq : (box22839_12_gram46_left.bind (run row22839Orientation.signs 2 0x40519541)) = box22839_12_gram47_run0 := by decide +kernel

theorem box22839_12_gram47_run : box22839_12_gram46_left.bind (run row22839Orientation.signs 2 0x40519541) = box22839_12_gram47_run0 :=
  box22839_12_gram47_run0_eq

def box22839_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram47_run0 0 0 0 5 (174417470780542) false).map Grid.toRows)
def box22839_12_gram47_left : Option (Grid 12) := box22839_12_gram47_leftRows.map Grid.ofRows
theorem box22839_12_gram47_left_eq : splitChild? row22839Orientation.signs box22839_12_gram47_run0 0 0 0 5 (174417470780542) false = box22839_12_gram47_left := by decide +kernel

def box22839_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram47_run0 0 0 0 5 (174417470780542) true).map Grid.toRows)
def box22839_12_gram47_right : Option (Grid 12) := box22839_12_gram47_rightRows.map Grid.ofRows
theorem box22839_12_gram47_right_eq : splitChild? row22839Orientation.signs box22839_12_gram47_run0 0 0 0 5 (174417470780542) true = box22839_12_gram47_right := by decide +kernel

def box22839_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram47_right.bind (run row22839Orientation.signs 1 0x9140))).map Grid.toRows)
def box22839_12_gram51_run0 : Option (Grid 12) := box22839_12_gram51_run0Rows.map Grid.ofRows
theorem box22839_12_gram51_run0_eq : (box22839_12_gram47_right.bind (run row22839Orientation.signs 1 0x9140)) = box22839_12_gram51_run0 := by decide +kernel

theorem box22839_12_gram51_run : box22839_12_gram47_right.bind (run row22839Orientation.signs 1 0x9140) = box22839_12_gram51_run0 :=
  box22839_12_gram51_run0_eq

def box22839_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram51_run0 0 0 4 5 (133572881916640) false).map Grid.toRows)
def box22839_12_gram51_left : Option (Grid 12) := box22839_12_gram51_leftRows.map Grid.ofRows
theorem box22839_12_gram51_left_eq : splitChild? row22839Orientation.signs box22839_12_gram51_run0 0 0 4 5 (133572881916640) false = box22839_12_gram51_left := by decide +kernel

def box22839_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram51_run0 0 0 4 5 (133572881916640) true).map Grid.toRows)
def box22839_12_gram51_right : Option (Grid 12) := box22839_12_gram51_rightRows.map Grid.ofRows
theorem box22839_12_gram51_right_eq : splitChild? row22839Orientation.signs box22839_12_gram51_run0 0 0 4 5 (133572881916640) true = box22839_12_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
