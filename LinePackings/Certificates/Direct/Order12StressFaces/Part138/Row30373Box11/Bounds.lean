module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30373_11_start : Option (Grid 12) := box30373_11_startRows.map Grid.ofRows
theorem box30373_11_start_eq : (some (angleStart row30373Pattern row30373Cuts (207851678114774, 208221114021707))) = box30373_11_start := by decide +kernel

def box30373_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_start.bind (run row30373Orientation.signs 4 0x95739273a372a072))).map Grid.toRows)
def box30373_11_gram0_run0 : Option (Grid 12) := box30373_11_gram0_run0Rows.map Grid.ofRows
theorem box30373_11_gram0_run0_eq : (box30373_11_start.bind (run row30373Orientation.signs 4 0x95739273a372a072)) = box30373_11_gram0_run0 := by decide +kernel

theorem box30373_11_gram0_run : box30373_11_start.bind (run row30373Orientation.signs 4 0x95739273a372a072) = box30373_11_gram0_run0 :=
  box30373_11_gram0_run0_eq

def box30373_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram0_run0 0 0 0 9 (126123369481310) false).map Grid.toRows)
def box30373_11_gram0_left : Option (Grid 12) := box30373_11_gram0_leftRows.map Grid.ofRows
theorem box30373_11_gram0_left_eq : splitChild? row30373Orientation.signs box30373_11_gram0_run0 0 0 0 9 (126123369481310) false = box30373_11_gram0_left := by decide +kernel

def box30373_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram0_run0 0 0 0 9 (126123369481310) true).map Grid.toRows)
def box30373_11_gram0_right : Option (Grid 12) := box30373_11_gram0_rightRows.map Grid.ofRows
theorem box30373_11_gram0_right_eq : splitChild? row30373Orientation.signs box30373_11_gram0_run0 0 0 0 9 (126123369481310) true = box30373_11_gram0_right := by decide +kernel

theorem box30373_11_gram12_run : box30373_11_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_11_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_11_gram0_right

def box30373_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram0_right 0 0 0 5 (103237246826086) false).map Grid.toRows)
def box30373_11_gram12_left : Option (Grid 12) := box30373_11_gram12_leftRows.map Grid.ofRows
theorem box30373_11_gram12_left_eq : splitChild? row30373Orientation.signs box30373_11_gram0_right 0 0 0 5 (103237246826086) false = box30373_11_gram12_left := by decide +kernel

def box30373_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram0_right 0 0 0 5 (103237246826086) true).map Grid.toRows)
def box30373_11_gram12_right : Option (Grid 12) := box30373_11_gram12_rightRows.map Grid.ofRows
theorem box30373_11_gram12_right_eq : splitChild? row30373Orientation.signs box30373_11_gram0_right 0 0 0 5 (103237246826086) true = box30373_11_gram12_right := by decide +kernel

def box30373_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram12_right.bind (run row30373Orientation.signs 1 0x7053))).map Grid.toRows)
def box30373_11_gram32_run0 : Option (Grid 12) := box30373_11_gram32_run0Rows.map Grid.ofRows
theorem box30373_11_gram32_run0_eq : (box30373_11_gram12_right.bind (run row30373Orientation.signs 1 0x7053)) = box30373_11_gram32_run0 := by decide +kernel

theorem box30373_11_gram32_run : box30373_11_gram12_right.bind (run row30373Orientation.signs 1 0x7053) = box30373_11_gram32_run0 :=
  box30373_11_gram32_run0_eq

def box30373_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram32_run0 0 0 0 9 (167172241751508) false).map Grid.toRows)
def box30373_11_gram32_left : Option (Grid 12) := box30373_11_gram32_leftRows.map Grid.ofRows
theorem box30373_11_gram32_left_eq : splitChild? row30373Orientation.signs box30373_11_gram32_run0 0 0 0 9 (167172241751508) false = box30373_11_gram32_left := by decide +kernel

def box30373_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram32_run0 0 0 0 9 (167172241751508) true).map Grid.toRows)
def box30373_11_gram32_right : Option (Grid 12) := box30373_11_gram32_rightRows.map Grid.ofRows
theorem box30373_11_gram32_right_eq : splitChild? row30373Orientation.signs box30373_11_gram32_run0 0 0 0 9 (167172241751508) true = box30373_11_gram32_right := by decide +kernel

theorem box30373_11_gram42_run : box30373_11_gram32_right.bind (run row30373Orientation.signs 0 0x0) = box30373_11_gram32_right :=
  run_from_zero row30373Orientation.signs 0 box30373_11_gram32_right

def box30373_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram32_right 0 0 0 5 (136948164337796) false).map Grid.toRows)
def box30373_11_gram42_left : Option (Grid 12) := box30373_11_gram42_leftRows.map Grid.ofRows
theorem box30373_11_gram42_left_eq : splitChild? row30373Orientation.signs box30373_11_gram32_right 0 0 0 5 (136948164337796) false = box30373_11_gram42_left := by decide +kernel

def box30373_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram32_right 0 0 0 5 (136948164337796) true).map Grid.toRows)
def box30373_11_gram42_right : Option (Grid 12) := box30373_11_gram42_rightRows.map Grid.ofRows
theorem box30373_11_gram42_right_eq : splitChild? row30373Orientation.signs box30373_11_gram32_right 0 0 0 5 (136948164337796) true = box30373_11_gram42_right := by decide +kernel

def box30373_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram42_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
def box30373_11_gram43_run0 : Option (Grid 12) := box30373_11_gram43_run0Rows.map Grid.ofRows
theorem box30373_11_gram43_run0_eq : (box30373_11_gram42_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_11_gram43_run0 := by decide +kernel

theorem box30373_11_gram43_run : box30373_11_gram42_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_11_gram43_run0 :=
  box30373_11_gram43_run0_eq

def box30373_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram43_run0 0 0 0 9 (187696677886607) false).map Grid.toRows)
def box30373_11_gram43_left : Option (Grid 12) := box30373_11_gram43_leftRows.map Grid.ofRows
theorem box30373_11_gram43_left_eq : splitChild? row30373Orientation.signs box30373_11_gram43_run0 0 0 0 9 (187696677886607) false = box30373_11_gram43_left := by decide +kernel

def box30373_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram43_run0 0 0 0 9 (187696677886607) true).map Grid.toRows)
def box30373_11_gram43_right : Option (Grid 12) := box30373_11_gram43_rightRows.map Grid.ofRows
theorem box30373_11_gram43_right_eq : splitChild? row30373Orientation.signs box30373_11_gram43_run0 0 0 0 9 (187696677886607) true = box30373_11_gram43_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
