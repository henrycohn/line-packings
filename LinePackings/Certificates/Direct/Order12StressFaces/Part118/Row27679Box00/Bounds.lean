module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27679_0_start : Option (Grid 12) := box27679_0_startRows.map Grid.ofRows
theorem box27679_0_start_eq : (some (angleStart row27679Pattern row27679Cuts (203787883138514, 204157319045446))) = box27679_0_start := by decide +kernel

def box27679_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_start.bind (run row27679Orientation.signs 5 0x32107563716385314390))).map Grid.toRows)
def box27679_0_gram0_run0 : Option (Grid 12) := box27679_0_gram0_run0Rows.map Grid.ofRows
theorem box27679_0_gram0_run0_eq : (box27679_0_start.bind (run row27679Orientation.signs 5 0x32107563716385314390)) = box27679_0_gram0_run0 := by decide +kernel

theorem box27679_0_gram0_run : box27679_0_start.bind (run row27679Orientation.signs 5 0x32107563716385314390) = box27679_0_gram0_run0 :=
  box27679_0_gram0_run0_eq

def box27679_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram0_run0 0 0 1 7 (-102021719629092) false).map Grid.toRows)
def box27679_0_gram0_left : Option (Grid 12) := box27679_0_gram0_leftRows.map Grid.ofRows
theorem box27679_0_gram0_left_eq : splitChild? row27679Orientation.signs box27679_0_gram0_run0 0 0 1 7 (-102021719629092) false = box27679_0_gram0_left := by decide +kernel

def box27679_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram0_run0 0 0 1 7 (-102021719629092) true).map Grid.toRows)
def box27679_0_gram0_right : Option (Grid 12) := box27679_0_gram0_rightRows.map Grid.ofRows
theorem box27679_0_gram0_right_eq : splitChild? row27679Orientation.signs box27679_0_gram0_run0 0 0 1 7 (-102021719629092) true = box27679_0_gram0_right := by decide +kernel

def box27679_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram0_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_0_gram1_run0 : Option (Grid 12) := box27679_0_gram1_run0Rows.map Grid.ofRows
theorem box27679_0_gram1_run0_eq : (box27679_0_gram0_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_0_gram1_run0 := by decide +kernel

theorem box27679_0_gram1_run : box27679_0_gram0_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_0_gram1_run0 :=
  box27679_0_gram1_run0_eq

def box27679_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram1_run0 0 0 3 4 (122461523356815) false).map Grid.toRows)
def box27679_0_gram1_left : Option (Grid 12) := box27679_0_gram1_leftRows.map Grid.ofRows
theorem box27679_0_gram1_left_eq : splitChild? row27679Orientation.signs box27679_0_gram1_run0 0 0 3 4 (122461523356815) false = box27679_0_gram1_left := by decide +kernel

def box27679_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram1_run0 0 0 3 4 (122461523356815) true).map Grid.toRows)
def box27679_0_gram1_right : Option (Grid 12) := box27679_0_gram1_rightRows.map Grid.ofRows
theorem box27679_0_gram1_right_eq : splitChild? row27679Orientation.signs box27679_0_gram1_run0 0 0 3 4 (122461523356815) true = box27679_0_gram1_right := by decide +kernel

def box27679_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_0_gram11_run0 : Option (Grid 12) := box27679_0_gram11_run0Rows.map Grid.ofRows
theorem box27679_0_gram11_run0_eq : (box27679_0_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_0_gram11_run0 := by decide +kernel

theorem box27679_0_gram11_run : box27679_0_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_0_gram11_run0 :=
  box27679_0_gram11_run0_eq

def box27679_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram11_run0 0 0 1 7 (-146227640406683) false).map Grid.toRows)
def box27679_0_gram11_left : Option (Grid 12) := box27679_0_gram11_leftRows.map Grid.ofRows
theorem box27679_0_gram11_left_eq : splitChild? row27679Orientation.signs box27679_0_gram11_run0 0 0 1 7 (-146227640406683) false = box27679_0_gram11_left := by decide +kernel

def box27679_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram11_run0 0 0 1 7 (-146227640406683) true).map Grid.toRows)
def box27679_0_gram11_right : Option (Grid 12) := box27679_0_gram11_rightRows.map Grid.ofRows
theorem box27679_0_gram11_right_eq : splitChild? row27679Orientation.signs box27679_0_gram11_run0 0 0 1 7 (-146227640406683) true = box27679_0_gram11_right := by decide +kernel

theorem box27679_0_gram40_run : box27679_0_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram0_right

def box27679_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram0_right 0 0 3 4 (122461523356815) false).map Grid.toRows)
def box27679_0_gram40_left : Option (Grid 12) := box27679_0_gram40_leftRows.map Grid.ofRows
theorem box27679_0_gram40_left_eq : splitChild? row27679Orientation.signs box27679_0_gram0_right 0 0 3 4 (122461523356815) false = box27679_0_gram40_left := by decide +kernel

def box27679_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram0_right 0 0 3 4 (122461523356815) true).map Grid.toRows)
def box27679_0_gram40_right : Option (Grid 12) := box27679_0_gram40_rightRows.map Grid.ofRows
theorem box27679_0_gram40_right_eq : splitChild? row27679Orientation.signs box27679_0_gram0_right 0 0 3 4 (122461523356815) true = box27679_0_gram40_right := by decide +kernel

def box27679_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram40_right.bind (run row27679Orientation.signs 2 0x9140b384))).map Grid.toRows)
def box27679_0_gram58_run0 : Option (Grid 12) := box27679_0_gram58_run0Rows.map Grid.ofRows
theorem box27679_0_gram58_run0_eq : (box27679_0_gram40_right.bind (run row27679Orientation.signs 2 0x9140b384)) = box27679_0_gram58_run0 := by decide +kernel

theorem box27679_0_gram58_run : box27679_0_gram40_right.bind (run row27679Orientation.signs 2 0x9140b384) = box27679_0_gram58_run0 :=
  box27679_0_gram58_run0_eq

def box27679_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram58_run0 0 0 1 7 (-57815798851501) false).map Grid.toRows)
def box27679_0_gram58_left : Option (Grid 12) := box27679_0_gram58_leftRows.map Grid.ofRows
theorem box27679_0_gram58_left_eq : splitChild? row27679Orientation.signs box27679_0_gram58_run0 0 0 1 7 (-57815798851501) false = box27679_0_gram58_left := by decide +kernel

def box27679_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram58_run0 0 0 1 7 (-57815798851501) true).map Grid.toRows)
def box27679_0_gram58_right : Option (Grid 12) := box27679_0_gram58_rightRows.map Grid.ofRows
theorem box27679_0_gram58_right_eq : splitChild? row27679Orientation.signs box27679_0_gram58_run0 0 0 1 7 (-57815798851501) true = box27679_0_gram58_right := by decide +kernel

def box27679_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram58_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_0_gram59_run0 : Option (Grid 12) := box27679_0_gram59_run0Rows.map Grid.ofRows
theorem box27679_0_gram59_run0_eq : (box27679_0_gram58_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_0_gram59_run0 := by decide +kernel

theorem box27679_0_gram59_run : box27679_0_gram58_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_0_gram59_run0 :=
  box27679_0_gram59_run0_eq

def box27679_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram59_run0 0 0 3 4 (163309421201130) false).map Grid.toRows)
def box27679_0_gram59_left : Option (Grid 12) := box27679_0_gram59_leftRows.map Grid.ofRows
theorem box27679_0_gram59_left_eq : splitChild? row27679Orientation.signs box27679_0_gram59_run0 0 0 3 4 (163309421201130) false = box27679_0_gram59_left := by decide +kernel

def box27679_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram59_run0 0 0 3 4 (163309421201130) true).map Grid.toRows)
def box27679_0_gram59_right : Option (Grid 12) := box27679_0_gram59_rightRows.map Grid.ofRows
theorem box27679_0_gram59_right_eq : splitChild? row27679Orientation.signs box27679_0_gram59_run0 0 0 3 4 (163309421201130) true = box27679_0_gram59_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
