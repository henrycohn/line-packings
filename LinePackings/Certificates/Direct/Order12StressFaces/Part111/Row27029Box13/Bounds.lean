module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27029_13_start : Option (Grid 12) := box27029_13_startRows.map Grid.ofRows
theorem box27029_13_start_eq : (some (angleStart row27029Pattern row27029Cuts (208590549928640, 208959985835573))) = box27029_13_start := by decide +kernel

def box27029_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_start.bind (run row27029Orientation.signs 10 0x54104210321050212150a3b5b352b152b0528271))).map Grid.toRows)
def box27029_13_gram0_run0 : Option (Grid 12) := box27029_13_gram0_run0Rows.map Grid.ofRows
theorem box27029_13_gram0_run0_eq : (box27029_13_start.bind (run row27029Orientation.signs 10 0x54104210321050212150a3b5b352b152b0528271)) = box27029_13_gram0_run0 := by decide +kernel

theorem box27029_13_gram0_run : box27029_13_start.bind (run row27029Orientation.signs 10 0x54104210321050212150a3b5b352b152b0528271) = box27029_13_gram0_run0 :=
  box27029_13_gram0_run0_eq

def box27029_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram0_run0 0 0 1 11 (126654381989656) false).map Grid.toRows)
def box27029_13_gram0_left : Option (Grid 12) := box27029_13_gram0_leftRows.map Grid.ofRows
theorem box27029_13_gram0_left_eq : splitChild? row27029Orientation.signs box27029_13_gram0_run0 0 0 1 11 (126654381989656) false = box27029_13_gram0_left := by decide +kernel

def box27029_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram0_run0 0 0 1 11 (126654381989656) true).map Grid.toRows)
def box27029_13_gram0_right : Option (Grid 12) := box27029_13_gram0_rightRows.map Grid.ofRows
theorem box27029_13_gram0_right_eq : splitChild? row27029Orientation.signs box27029_13_gram0_run0 0 0 1 11 (126654381989656) true = box27029_13_gram0_right := by decide +kernel

def box27029_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_13_gram1_run0 : Option (Grid 12) := box27029_13_gram1_run0Rows.map Grid.ofRows
theorem box27029_13_gram1_run0_eq : (box27029_13_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_13_gram1_run0 := by decide +kernel

theorem box27029_13_gram1_run : box27029_13_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_13_gram1_run0 :=
  box27029_13_gram1_run0_eq

def box27029_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram1_run0 0 0 3 11 (-96455493595635) false).map Grid.toRows)
def box27029_13_gram1_left : Option (Grid 12) := box27029_13_gram1_leftRows.map Grid.ofRows
theorem box27029_13_gram1_left_eq : splitChild? row27029Orientation.signs box27029_13_gram1_run0 0 0 3 11 (-96455493595635) false = box27029_13_gram1_left := by decide +kernel

def box27029_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram1_run0 0 0 3 11 (-96455493595635) true).map Grid.toRows)
def box27029_13_gram1_right : Option (Grid 12) := box27029_13_gram1_rightRows.map Grid.ofRows
theorem box27029_13_gram1_right_eq : splitChild? row27029Orientation.signs box27029_13_gram1_run0 0 0 3 11 (-96455493595635) true = box27029_13_gram1_right := by decide +kernel

theorem box27029_13_gram11_run : box27029_13_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram1_right

def box27029_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram1_right 0 0 1 11 (85501580066697) false).map Grid.toRows)
def box27029_13_gram11_left : Option (Grid 12) := box27029_13_gram11_leftRows.map Grid.ofRows
theorem box27029_13_gram11_left_eq : splitChild? row27029Orientation.signs box27029_13_gram1_right 0 0 1 11 (85501580066697) false = box27029_13_gram11_left := by decide +kernel

def box27029_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram1_right 0 0 1 11 (85501580066697) true).map Grid.toRows)
def box27029_13_gram11_right : Option (Grid 12) := box27029_13_gram11_rightRows.map Grid.ofRows
theorem box27029_13_gram11_right_eq : splitChild? row27029Orientation.signs box27029_13_gram1_right 0 0 1 11 (85501580066697) true = box27029_13_gram11_right := by decide +kernel

theorem box27029_13_gram19_run : box27029_13_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram11_right

def box27029_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram11_right 0 0 3 11 (-62068892848982) false).map Grid.toRows)
def box27029_13_gram19_left : Option (Grid 12) := box27029_13_gram19_leftRows.map Grid.ofRows
theorem box27029_13_gram19_left_eq : splitChild? row27029Orientation.signs box27029_13_gram11_right 0 0 3 11 (-62068892848982) false = box27029_13_gram19_left := by decide +kernel

def box27029_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram11_right 0 0 3 11 (-62068892848982) true).map Grid.toRows)
def box27029_13_gram19_right : Option (Grid 12) := box27029_13_gram19_rightRows.map Grid.ofRows
theorem box27029_13_gram19_right_eq : splitChild? row27029Orientation.signs box27029_13_gram11_right 0 0 3 11 (-62068892848982) true = box27029_13_gram19_right := by decide +kernel

def box27029_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
def box27029_13_gram64_run0 : Option (Grid 12) := box27029_13_gram64_run0Rows.map Grid.ofRows
theorem box27029_13_gram64_run0_eq : (box27029_13_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_13_gram64_run0 := by decide +kernel

theorem box27029_13_gram64_run : box27029_13_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_13_gram64_run0 :=
  box27029_13_gram64_run0_eq

def box27029_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram64_run0 0 0 3 11 (-74456182903014) false).map Grid.toRows)
def box27029_13_gram64_left : Option (Grid 12) := box27029_13_gram64_leftRows.map Grid.ofRows
theorem box27029_13_gram64_left_eq : splitChild? row27029Orientation.signs box27029_13_gram64_run0 0 0 3 11 (-74456182903014) false = box27029_13_gram64_left := by decide +kernel

def box27029_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram64_run0 0 0 3 11 (-74456182903014) true).map Grid.toRows)
def box27029_13_gram64_right : Option (Grid 12) := box27029_13_gram64_rightRows.map Grid.ofRows
theorem box27029_13_gram64_right_eq : splitChild? row27029Orientation.signs box27029_13_gram64_run0 0 0 3 11 (-74456182903014) true = box27029_13_gram64_right := by decide +kernel

theorem box27029_13_gram66_run : box27029_13_gram64_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram64_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram64_right

def box27029_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram64_right 0 0 1 11 (167807183912614) false).map Grid.toRows)
def box27029_13_gram66_left : Option (Grid 12) := box27029_13_gram66_leftRows.map Grid.ofRows
theorem box27029_13_gram66_left_eq : splitChild? row27029Orientation.signs box27029_13_gram64_right 0 0 1 11 (167807183912614) false = box27029_13_gram66_left := by decide +kernel

def box27029_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram64_right 0 0 1 11 (167807183912614) true).map Grid.toRows)
def box27029_13_gram66_right : Option (Grid 12) := box27029_13_gram66_rightRows.map Grid.ofRows
theorem box27029_13_gram66_right_eq : splitChild? row27029Orientation.signs box27029_13_gram64_right 0 0 1 11 (167807183912614) true = box27029_13_gram66_right := by decide +kernel

def box27029_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram66_left.bind (run row27029Orientation.signs 3 0xa17571b5b051))).map Grid.toRows)
def box27029_13_gram67_run0 : Option (Grid 12) := box27029_13_gram67_run0Rows.map Grid.ofRows
theorem box27029_13_gram67_run0_eq : (box27029_13_gram66_left.bind (run row27029Orientation.signs 3 0xa17571b5b051)) = box27029_13_gram67_run0 := by decide +kernel

theorem box27029_13_gram67_run : box27029_13_gram66_left.bind (run row27029Orientation.signs 3 0xa17571b5b051) = box27029_13_gram67_run0 :=
  box27029_13_gram67_run0_eq

def box27029_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram67_run0 0 0 3 11 (-51069237502671) false).map Grid.toRows)
def box27029_13_gram67_left : Option (Grid 12) := box27029_13_gram67_leftRows.map Grid.ofRows
theorem box27029_13_gram67_left_eq : splitChild? row27029Orientation.signs box27029_13_gram67_run0 0 0 3 11 (-51069237502671) false = box27029_13_gram67_left := by decide +kernel

def box27029_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram67_run0 0 0 3 11 (-51069237502671) true).map Grid.toRows)
def box27029_13_gram67_right : Option (Grid 12) := box27029_13_gram67_rightRows.map Grid.ofRows
theorem box27029_13_gram67_right_eq : splitChild? row27029Orientation.signs box27029_13_gram67_run0 0 0 3 11 (-51069237502671) true = box27029_13_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
