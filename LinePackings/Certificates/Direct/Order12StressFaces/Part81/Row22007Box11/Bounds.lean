module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box22007_11_start : Option (Grid 12) := box22007_11_startRows.map Grid.ofRows
theorem box22007_11_start_eq : (some (angleStart row22007Pattern row22007Cuts (207851678114774, 208221114021707))) = box22007_11_start := by decide +kernel

def box22007_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_start.bind (run row22007Orientation.signs 1 0x8531))).map Grid.toRows)
def box22007_11_gram0_run0 : Option (Grid 12) := box22007_11_gram0_run0Rows.map Grid.ofRows
theorem box22007_11_gram0_run0_eq : (box22007_11_start.bind (run row22007Orientation.signs 1 0x8531)) = box22007_11_gram0_run0 := by decide +kernel

theorem box22007_11_gram0_run : box22007_11_start.bind (run row22007Orientation.signs 1 0x8531) = box22007_11_gram0_run0 :=
  box22007_11_gram0_run0_eq

def box22007_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram0_run0 0 0 0 7 (128612416534508) false).map Grid.toRows)
def box22007_11_gram0_left : Option (Grid 12) := box22007_11_gram0_leftRows.map Grid.ofRows
theorem box22007_11_gram0_left_eq : splitChild? row22007Orientation.signs box22007_11_gram0_run0 0 0 0 7 (128612416534508) false = box22007_11_gram0_left := by decide +kernel

def box22007_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram0_run0 0 0 0 7 (128612416534508) true).map Grid.toRows)
def box22007_11_gram0_right : Option (Grid 12) := box22007_11_gram0_rightRows.map Grid.ofRows
theorem box22007_11_gram0_right_eq : splitChild? row22007Orientation.signs box22007_11_gram0_run0 0 0 0 7 (128612416534508) true = box22007_11_gram0_right := by decide +kernel

def box22007_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram0_right.bind (run row22007Orientation.signs 7 0x2153213032102153213032102153))).map Grid.toRows)
def box22007_11_gram2_run0 : Option (Grid 12) := box22007_11_gram2_run0Rows.map Grid.ofRows
theorem box22007_11_gram2_run0_eq : (box22007_11_gram0_right.bind (run row22007Orientation.signs 7 0x2153213032102153213032102153)) = box22007_11_gram2_run0 := by decide +kernel

theorem box22007_11_gram2_run : box22007_11_gram0_right.bind (run row22007Orientation.signs 7 0x2153213032102153213032102153) = box22007_11_gram2_run0 :=
  box22007_11_gram2_run0_eq

def box22007_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram2_run0 0 0 0 7 (168416765278107) false).map Grid.toRows)
def box22007_11_gram2_left : Option (Grid 12) := box22007_11_gram2_leftRows.map Grid.ofRows
theorem box22007_11_gram2_left_eq : splitChild? row22007Orientation.signs box22007_11_gram2_run0 0 0 0 7 (168416765278107) false = box22007_11_gram2_left := by decide +kernel

def box22007_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram2_run0 0 0 0 7 (168416765278107) true).map Grid.toRows)
def box22007_11_gram2_right : Option (Grid 12) := box22007_11_gram2_rightRows.map Grid.ofRows
theorem box22007_11_gram2_right_eq : splitChild? row22007Orientation.signs box22007_11_gram2_run0 0 0 0 7 (168416765278107) true = box22007_11_gram2_right := by decide +kernel

theorem box22007_11_gram18_run : box22007_11_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_11_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_11_gram2_right

def box22007_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram2_right 0 0 1 2 (85062988380822) false).map Grid.toRows)
def box22007_11_gram18_left : Option (Grid 12) := box22007_11_gram18_leftRows.map Grid.ofRows
theorem box22007_11_gram18_left_eq : splitChild? row22007Orientation.signs box22007_11_gram2_right 0 0 1 2 (85062988380822) false = box22007_11_gram18_left := by decide +kernel

def box22007_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram2_right 0 0 1 2 (85062988380822) true).map Grid.toRows)
def box22007_11_gram18_right : Option (Grid 12) := box22007_11_gram18_rightRows.map Grid.ofRows
theorem box22007_11_gram18_right_eq : splitChild? row22007Orientation.signs box22007_11_gram2_right 0 0 1 2 (85062988380822) true = box22007_11_gram18_right := by decide +kernel

def box22007_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram18_left.bind (run row22007Orientation.signs 4 0x6542543243213210))).map Grid.toRows)
def box22007_11_gram19_run0 : Option (Grid 12) := box22007_11_gram19_run0Rows.map Grid.ofRows
theorem box22007_11_gram19_run0_eq : (box22007_11_gram18_left.bind (run row22007Orientation.signs 4 0x6542543243213210)) = box22007_11_gram19_run0 := by decide +kernel

theorem box22007_11_gram19_run : box22007_11_gram18_left.bind (run row22007Orientation.signs 4 0x6542543243213210) = box22007_11_gram19_run0 :=
  box22007_11_gram19_run0_eq

def box22007_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram19_run0 0 0 0 7 (188318939649907) false).map Grid.toRows)
def box22007_11_gram19_left : Option (Grid 12) := box22007_11_gram19_leftRows.map Grid.ofRows
theorem box22007_11_gram19_left_eq : splitChild? row22007Orientation.signs box22007_11_gram19_run0 0 0 0 7 (188318939649907) false = box22007_11_gram19_left := by decide +kernel

def box22007_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram19_run0 0 0 0 7 (188318939649907) true).map Grid.toRows)
def box22007_11_gram19_right : Option (Grid 12) := box22007_11_gram19_rightRows.map Grid.ofRows
theorem box22007_11_gram19_right_eq : splitChild? row22007Orientation.signs box22007_11_gram19_run0 0 0 0 7 (188318939649907) true = box22007_11_gram19_right := by decide +kernel

def box22007_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram18_right.bind (run row22007Orientation.signs 5 0x65425432432121303210))).map Grid.toRows)
def box22007_11_gram38_run0 : Option (Grid 12) := box22007_11_gram38_run0Rows.map Grid.ofRows
theorem box22007_11_gram38_run0_eq : (box22007_11_gram18_right.bind (run row22007Orientation.signs 5 0x65425432432121303210)) = box22007_11_gram38_run0 := by decide +kernel

theorem box22007_11_gram38_run : box22007_11_gram18_right.bind (run row22007Orientation.signs 5 0x65425432432121303210) = box22007_11_gram38_run0 :=
  box22007_11_gram38_run0_eq

def box22007_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram38_run0 0 0 0 7 (188318939649907) false).map Grid.toRows)
def box22007_11_gram38_left : Option (Grid 12) := box22007_11_gram38_leftRows.map Grid.ofRows
theorem box22007_11_gram38_left_eq : splitChild? row22007Orientation.signs box22007_11_gram38_run0 0 0 0 7 (188318939649907) false = box22007_11_gram38_left := by decide +kernel

def box22007_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram38_run0 0 0 0 7 (188318939649907) true).map Grid.toRows)
def box22007_11_gram38_right : Option (Grid 12) := box22007_11_gram38_rightRows.map Grid.ofRows
theorem box22007_11_gram38_right_eq : splitChild? row22007Orientation.signs box22007_11_gram38_run0 0 0 0 7 (188318939649907) true = box22007_11_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
