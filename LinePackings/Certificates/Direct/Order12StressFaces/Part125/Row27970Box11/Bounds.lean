module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27970_11_start : Option (Grid 12) := box27970_11_startRows.map Grid.ofRows
theorem box27970_11_start_eq : (some (angleStart row27970Pattern row27970Cuts (207851678114774, 208221114021707))) = box27970_11_start := by decide +kernel

def box27970_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_start.bind (run row27970Orientation.signs 10 0x32102130321021303210213032102130a093a395))).map Grid.toRows)
def box27970_11_gram0_run0 : Option (Grid 12) := box27970_11_gram0_run0Rows.map Grid.ofRows
theorem box27970_11_gram0_run0_eq : (box27970_11_start.bind (run row27970Orientation.signs 10 0x32102130321021303210213032102130a093a395)) = box27970_11_gram0_run0 := by decide +kernel

theorem box27970_11_gram0_run : box27970_11_start.bind (run row27970Orientation.signs 10 0x32102130321021303210213032102130a093a395) = box27970_11_gram0_run0 :=
  box27970_11_gram0_run0_eq

def box27970_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
def box27970_11_gram0_left : Option (Grid 12) := box27970_11_gram0_leftRows.map Grid.ofRows
theorem box27970_11_gram0_left_eq : splitChild? row27970Orientation.signs box27970_11_gram0_run0 0 0 3 11 (-116858542213403) false = box27970_11_gram0_left := by decide +kernel

def box27970_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
def box27970_11_gram0_right : Option (Grid 12) := box27970_11_gram0_rightRows.map Grid.ofRows
theorem box27970_11_gram0_right_eq : splitChild? row27970Orientation.signs box27970_11_gram0_run0 0 0 3 11 (-116858542213403) true = box27970_11_gram0_right := by decide +kernel

theorem box27970_11_gram1_run : box27970_11_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram0_left

def box27970_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram0_left 0 0 1 11 (80925531998499) false).map Grid.toRows)
def box27970_11_gram1_left : Option (Grid 12) := box27970_11_gram1_leftRows.map Grid.ofRows
theorem box27970_11_gram1_left_eq : splitChild? row27970Orientation.signs box27970_11_gram0_left 0 0 1 11 (80925531998499) false = box27970_11_gram1_left := by decide +kernel

def box27970_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram0_left 0 0 1 11 (80925531998499) true).map Grid.toRows)
def box27970_11_gram1_right : Option (Grid 12) := box27970_11_gram1_rightRows.map Grid.ofRows
theorem box27970_11_gram1_right_eq : splitChild? row27970Orientation.signs box27970_11_gram0_left 0 0 1 11 (80925531998499) true = box27970_11_gram1_right := by decide +kernel

theorem box27970_11_gram2_run : box27970_11_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram1_left

def box27970_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram1_left 0 0 3 11 (-162539828117555) false).map Grid.toRows)
def box27970_11_gram2_left : Option (Grid 12) := box27970_11_gram2_leftRows.map Grid.ofRows
theorem box27970_11_gram2_left_eq : splitChild? row27970Orientation.signs box27970_11_gram1_left 0 0 3 11 (-162539828117555) false = box27970_11_gram2_left := by decide +kernel

def box27970_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram1_left 0 0 3 11 (-162539828117555) true).map Grid.toRows)
def box27970_11_gram2_right : Option (Grid 12) := box27970_11_gram2_rightRows.map Grid.ofRows
theorem box27970_11_gram2_right_eq : splitChild? row27970Orientation.signs box27970_11_gram1_left 0 0 3 11 (-162539828117555) true = box27970_11_gram2_right := by decide +kernel

theorem box27970_11_gram12_run : box27970_11_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram2_right

def box27970_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram2_right 0 0 1 11 (53210751201798) false).map Grid.toRows)
def box27970_11_gram12_left : Option (Grid 12) := box27970_11_gram12_leftRows.map Grid.ofRows
theorem box27970_11_gram12_left_eq : splitChild? row27970Orientation.signs box27970_11_gram2_right 0 0 1 11 (53210751201798) false = box27970_11_gram12_left := by decide +kernel

def box27970_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram2_right 0 0 1 11 (53210751201798) true).map Grid.toRows)
def box27970_11_gram12_right : Option (Grid 12) := box27970_11_gram12_rightRows.map Grid.ofRows
theorem box27970_11_gram12_right_eq : splitChild? row27970Orientation.signs box27970_11_gram2_right 0 0 1 11 (53210751201798) true = box27970_11_gram12_right := by decide +kernel

def box27970_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram0_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
def box27970_11_gram52_run0 : Option (Grid 12) := box27970_11_gram52_run0Rows.map Grid.ofRows
theorem box27970_11_gram52_run0_eq : (box27970_11_gram0_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_11_gram52_run0 := by decide +kernel

theorem box27970_11_gram52_run : box27970_11_gram0_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_11_gram52_run0 :=
  box27970_11_gram52_run0_eq

def box27970_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram52_run0 0 0 1 11 (113624103092562) false).map Grid.toRows)
def box27970_11_gram52_left : Option (Grid 12) := box27970_11_gram52_leftRows.map Grid.ofRows
theorem box27970_11_gram52_left_eq : splitChild? row27970Orientation.signs box27970_11_gram52_run0 0 0 1 11 (113624103092562) false = box27970_11_gram52_left := by decide +kernel

def box27970_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram52_run0 0 0 1 11 (113624103092562) true).map Grid.toRows)
def box27970_11_gram52_right : Option (Grid 12) := box27970_11_gram52_rightRows.map Grid.ofRows
theorem box27970_11_gram52_right_eq : splitChild? row27970Orientation.signs box27970_11_gram52_run0 0 0 1 11 (113624103092562) true = box27970_11_gram52_right := by decide +kernel

theorem box27970_11_gram53_run : box27970_11_gram52_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram52_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram52_left

def box27970_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram52_left 0 0 3 11 (-71177256309251) false).map Grid.toRows)
def box27970_11_gram53_left : Option (Grid 12) := box27970_11_gram53_leftRows.map Grid.ofRows
theorem box27970_11_gram53_left_eq : splitChild? row27970Orientation.signs box27970_11_gram52_left 0 0 3 11 (-71177256309251) false = box27970_11_gram53_left := by decide +kernel

def box27970_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram52_left 0 0 3 11 (-71177256309251) true).map Grid.toRows)
def box27970_11_gram53_right : Option (Grid 12) := box27970_11_gram53_rightRows.map Grid.ofRows
theorem box27970_11_gram53_right_eq : splitChild? row27970Orientation.signs box27970_11_gram52_left 0 0 3 11 (-71177256309251) true = box27970_11_gram53_right := by decide +kernel

theorem box27970_11_gram54_run : box27970_11_gram53_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram53_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram53_left

def box27970_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram53_left 0 0 1 11 (69560036748830) false).map Grid.toRows)
def box27970_11_gram54_left : Option (Grid 12) := box27970_11_gram54_leftRows.map Grid.ofRows
theorem box27970_11_gram54_left_eq : splitChild? row27970Orientation.signs box27970_11_gram53_left 0 0 1 11 (69560036748830) false = box27970_11_gram54_left := by decide +kernel

def box27970_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram53_left 0 0 1 11 (69560036748830) true).map Grid.toRows)
def box27970_11_gram54_right : Option (Grid 12) := box27970_11_gram54_rightRows.map Grid.ofRows
theorem box27970_11_gram54_right_eq : splitChild? row27970Orientation.signs box27970_11_gram53_left 0 0 1 11 (69560036748830) true = box27970_11_gram54_right := by decide +kernel

def box27970_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram54_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
def box27970_11_gram80_run0 : Option (Grid 12) := box27970_11_gram80_run0Rows.map Grid.ofRows
theorem box27970_11_gram80_run0_eq : (box27970_11_gram54_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_11_gram80_run0 := by decide +kernel

theorem box27970_11_gram80_run : box27970_11_gram54_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_11_gram80_run0 :=
  box27970_11_gram80_run0_eq

def box27970_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram80_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
def box27970_11_gram80_left : Option (Grid 12) := box27970_11_gram80_leftRows.map Grid.ofRows
theorem box27970_11_gram80_left_eq : splitChild? row27970Orientation.signs box27970_11_gram80_run0 0 0 3 11 (-94017899261327) false = box27970_11_gram80_left := by decide +kernel

def box27970_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram80_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
def box27970_11_gram80_right : Option (Grid 12) := box27970_11_gram80_rightRows.map Grid.ofRows
theorem box27970_11_gram80_right_eq : splitChild? row27970Orientation.signs box27970_11_gram80_run0 0 0 3 11 (-94017899261327) true = box27970_11_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
