module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27141_13_start : Option (Grid 12) := box27141_13_startRows.map Grid.ofRows
theorem box27141_13_start_eq : (some (angleStart row27141Pattern row27141Cuts (208590549928640, 208959985835573))) = box27141_13_start := by decide +kernel

def box27141_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_start.bind (run row27141Orientation.signs 9 0x76a22130321042a663a4a04398b1b0419041))).map Grid.toRows)
def box27141_13_gram0_run0 : Option (Grid 12) := box27141_13_gram0_run0Rows.map Grid.ofRows
theorem box27141_13_gram0_run0_eq : (box27141_13_start.bind (run row27141Orientation.signs 9 0x76a22130321042a663a4a04398b1b0419041)) = box27141_13_gram0_run0 := by decide +kernel

theorem box27141_13_gram0_run : box27141_13_start.bind (run row27141Orientation.signs 9 0x76a22130321042a663a4a04398b1b0419041) = box27141_13_gram0_run0 :=
  box27141_13_gram0_run0_eq

def box27141_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram0_run0 0 0 1 6 (120321873988820) false).map Grid.toRows)
def box27141_13_gram0_left : Option (Grid 12) := box27141_13_gram0_leftRows.map Grid.ofRows
theorem box27141_13_gram0_left_eq : splitChild? row27141Orientation.signs box27141_13_gram0_run0 0 0 1 6 (120321873988820) false = box27141_13_gram0_left := by decide +kernel

def box27141_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram0_run0 0 0 1 6 (120321873988820) true).map Grid.toRows)
def box27141_13_gram0_right : Option (Grid 12) := box27141_13_gram0_rightRows.map Grid.ofRows
theorem box27141_13_gram0_right_eq : splitChild? row27141Orientation.signs box27141_13_gram0_run0 0 0 1 6 (120321873988820) true = box27141_13_gram0_right := by decide +kernel

def box27141_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
def box27141_13_gram28_run0 : Option (Grid 12) := box27141_13_gram28_run0Rows.map Grid.ofRows
theorem box27141_13_gram28_run0_eq : (box27141_13_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_13_gram28_run0 := by decide +kernel

theorem box27141_13_gram28_run : box27141_13_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_13_gram28_run0 :=
  box27141_13_gram28_run0_eq

def box27141_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram28_run0 0 0 4 6 (-81527440134490) false).map Grid.toRows)
def box27141_13_gram28_left : Option (Grid 12) := box27141_13_gram28_leftRows.map Grid.ofRows
theorem box27141_13_gram28_left_eq : splitChild? row27141Orientation.signs box27141_13_gram28_run0 0 0 4 6 (-81527440134490) false = box27141_13_gram28_left := by decide +kernel

def box27141_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram28_run0 0 0 4 6 (-81527440134490) true).map Grid.toRows)
def box27141_13_gram28_right : Option (Grid 12) := box27141_13_gram28_rightRows.map Grid.ofRows
theorem box27141_13_gram28_right_eq : splitChild? row27141Orientation.signs box27141_13_gram28_run0 0 0 4 6 (-81527440134490) true = box27141_13_gram28_right := by decide +kernel

theorem box27141_13_gram30_run : box27141_13_gram28_right.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram28_right :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram28_right

def box27141_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram28_right 0 0 1 6 (164640929912196) false).map Grid.toRows)
def box27141_13_gram30_left : Option (Grid 12) := box27141_13_gram30_leftRows.map Grid.ofRows
theorem box27141_13_gram30_left_eq : splitChild? row27141Orientation.signs box27141_13_gram28_right 0 0 1 6 (164640929912196) false = box27141_13_gram30_left := by decide +kernel

def box27141_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram28_right 0 0 1 6 (164640929912196) true).map Grid.toRows)
def box27141_13_gram30_right : Option (Grid 12) := box27141_13_gram30_rightRows.map Grid.ofRows
theorem box27141_13_gram30_right_eq : splitChild? row27141Orientation.signs box27141_13_gram28_right 0 0 1 6 (164640929912196) true = box27141_13_gram30_right := by decide +kernel

def box27141_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram30_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_13_gram31_run0 : Option (Grid 12) := box27141_13_gram31_run0Rows.map Grid.ofRows
theorem box27141_13_gram31_run0_eq : (box27141_13_gram30_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_13_gram31_run0 := by decide +kernel

theorem box27141_13_gram31_run : box27141_13_gram30_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_13_gram31_run0 :=
  box27141_13_gram31_run0_eq

def box27141_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram31_run0 0 0 4 6 (-54604866118409) false).map Grid.toRows)
def box27141_13_gram31_left : Option (Grid 12) := box27141_13_gram31_leftRows.map Grid.ofRows
theorem box27141_13_gram31_left_eq : splitChild? row27141Orientation.signs box27141_13_gram31_run0 0 0 4 6 (-54604866118409) false = box27141_13_gram31_left := by decide +kernel

def box27141_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram31_run0 0 0 4 6 (-54604866118409) true).map Grid.toRows)
def box27141_13_gram31_right : Option (Grid 12) := box27141_13_gram31_rightRows.map Grid.ofRows
theorem box27141_13_gram31_right_eq : splitChild? row27141Orientation.signs box27141_13_gram31_run0 0 0 4 6 (-54604866118409) true = box27141_13_gram31_right := by decide +kernel

def box27141_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram31_left.bind (run row27141Orientation.signs 6 0xa04174a693a463a4a964a164))).map Grid.toRows)
def box27141_13_gram32_run0 : Option (Grid 12) := box27141_13_gram32_run0Rows.map Grid.ofRows
theorem box27141_13_gram32_run0_eq : (box27141_13_gram31_left.bind (run row27141Orientation.signs 6 0xa04174a693a463a4a964a164)) = box27141_13_gram32_run0 := by decide +kernel

theorem box27141_13_gram32_run : box27141_13_gram31_left.bind (run row27141Orientation.signs 6 0xa04174a693a463a4a964a164) = box27141_13_gram32_run0 :=
  box27141_13_gram32_run0_eq

def box27141_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram32_run0 0 0 1 6 (142481401950508) false).map Grid.toRows)
def box27141_13_gram32_left : Option (Grid 12) := box27141_13_gram32_leftRows.map Grid.ofRows
theorem box27141_13_gram32_left_eq : splitChild? row27141Orientation.signs box27141_13_gram32_run0 0 0 1 6 (142481401950508) false = box27141_13_gram32_left := by decide +kernel

def box27141_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram32_run0 0 0 1 6 (142481401950508) true).map Grid.toRows)
def box27141_13_gram32_right : Option (Grid 12) := box27141_13_gram32_rightRows.map Grid.ofRows
theorem box27141_13_gram32_right_eq : splitChild? row27141Orientation.signs box27141_13_gram32_run0 0 0 1 6 (142481401950508) true = box27141_13_gram32_right := by decide +kernel

theorem box27141_13_gram33_run : box27141_13_gram32_left.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram32_left :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram32_left

def box27141_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram32_left 0 0 4 6 (-68066153126450) false).map Grid.toRows)
def box27141_13_gram33_left : Option (Grid 12) := box27141_13_gram33_leftRows.map Grid.ofRows
theorem box27141_13_gram33_left_eq : splitChild? row27141Orientation.signs box27141_13_gram32_left 0 0 4 6 (-68066153126450) false = box27141_13_gram33_left := by decide +kernel

def box27141_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram32_left 0 0 4 6 (-68066153126450) true).map Grid.toRows)
def box27141_13_gram33_right : Option (Grid 12) := box27141_13_gram33_rightRows.map Grid.ofRows
theorem box27141_13_gram33_right_eq : splitChild? row27141Orientation.signs box27141_13_gram32_left 0 0 4 6 (-68066153126450) true = box27141_13_gram33_right := by decide +kernel

theorem box27141_13_gram57_run : box27141_13_gram31_right.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram31_right :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram31_right

def box27141_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram31_right 0 0 1 6 (142481401950508) false).map Grid.toRows)
def box27141_13_gram57_left : Option (Grid 12) := box27141_13_gram57_leftRows.map Grid.ofRows
theorem box27141_13_gram57_left_eq : splitChild? row27141Orientation.signs box27141_13_gram31_right 0 0 1 6 (142481401950508) false = box27141_13_gram57_left := by decide +kernel

def box27141_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram31_right 0 0 1 6 (142481401950508) true).map Grid.toRows)
def box27141_13_gram57_right : Option (Grid 12) := box27141_13_gram57_rightRows.map Grid.ofRows
theorem box27141_13_gram57_right_eq : splitChild? row27141Orientation.signs box27141_13_gram31_right 0 0 1 6 (142481401950508) true = box27141_13_gram57_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
