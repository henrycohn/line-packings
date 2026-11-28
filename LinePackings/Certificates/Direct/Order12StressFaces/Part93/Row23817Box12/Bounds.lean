module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box23817_12_start : Option (Grid 12) := box23817_12_startRows.map Grid.ofRows
theorem box23817_12_start_eq : (some (angleStart row23817Pattern row23817Cuts (208221114021707, 208590549928640))) = box23817_12_start := by decide +kernel

def box23817_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_start.bind (run row23817Orientation.signs 2 0xb0628531))).map Grid.toRows)
def box23817_12_gram0_run0 : Option (Grid 12) := box23817_12_gram0_run0Rows.map Grid.ofRows
theorem box23817_12_gram0_run0_eq : (box23817_12_start.bind (run row23817Orientation.signs 2 0xb0628531)) = box23817_12_gram0_run0 := by decide +kernel

theorem box23817_12_gram0_run : box23817_12_start.bind (run row23817Orientation.signs 2 0xb0628531) = box23817_12_gram0_run0 :=
  box23817_12_gram0_run0_eq

def box23817_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram0_run0 0 0 0 7 (135777929211755) false).map Grid.toRows)
def box23817_12_gram0_left : Option (Grid 12) := box23817_12_gram0_leftRows.map Grid.ofRows
theorem box23817_12_gram0_left_eq : splitChild? row23817Orientation.signs box23817_12_gram0_run0 0 0 0 7 (135777929211755) false = box23817_12_gram0_left := by decide +kernel

def box23817_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram0_run0 0 0 0 7 (135777929211755) true).map Grid.toRows)
def box23817_12_gram0_right : Option (Grid 12) := box23817_12_gram0_rightRows.map Grid.ofRows
theorem box23817_12_gram0_right_eq : splitChild? row23817Orientation.signs box23817_12_gram0_run0 0 0 0 7 (135777929211755) true = box23817_12_gram0_right := by decide +kernel

theorem box23817_12_gram10_run : box23817_12_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_12_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_12_gram0_right

def box23817_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram0_right 0 0 0 7 (172184239570197) false).map Grid.toRows)
def box23817_12_gram10_left : Option (Grid 12) := box23817_12_gram10_leftRows.map Grid.ofRows
theorem box23817_12_gram10_left_eq : splitChild? row23817Orientation.signs box23817_12_gram0_right 0 0 0 7 (172184239570197) false = box23817_12_gram10_left := by decide +kernel

def box23817_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram0_right 0 0 0 7 (172184239570197) true).map Grid.toRows)
def box23817_12_gram10_right : Option (Grid 12) := box23817_12_gram10_rightRows.map Grid.ofRows
theorem box23817_12_gram10_right_eq : splitChild? row23817Orientation.signs box23817_12_gram0_right 0 0 0 7 (172184239570197) true = box23817_12_gram10_right := by decide +kernel

theorem box23817_12_gram11_run : box23817_12_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_12_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_12_gram10_left

def box23817_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram10_left 0 0 1 2 (86989327729276) false).map Grid.toRows)
def box23817_12_gram11_left : Option (Grid 12) := box23817_12_gram11_leftRows.map Grid.ofRows
theorem box23817_12_gram11_left_eq : splitChild? row23817Orientation.signs box23817_12_gram10_left 0 0 1 2 (86989327729276) false = box23817_12_gram11_left := by decide +kernel

def box23817_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram10_left 0 0 1 2 (86989327729276) true).map Grid.toRows)
def box23817_12_gram11_right : Option (Grid 12) := box23817_12_gram11_rightRows.map Grid.ofRows
theorem box23817_12_gram11_right_eq : splitChild? row23817Orientation.signs box23817_12_gram10_left 0 0 1 2 (86989327729276) true = box23817_12_gram11_right := by decide +kernel

def box23817_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram11_left.bind (run row23817Orientation.signs 1 0x2160))).map Grid.toRows)
def box23817_12_gram12_run0 : Option (Grid 12) := box23817_12_gram12_run0Rows.map Grid.ofRows
theorem box23817_12_gram12_run0_eq : (box23817_12_gram11_left.bind (run row23817Orientation.signs 1 0x2160)) = box23817_12_gram12_run0 := by decide +kernel

theorem box23817_12_gram12_run : box23817_12_gram11_left.bind (run row23817Orientation.signs 1 0x2160) = box23817_12_gram12_run0 :=
  box23817_12_gram12_run0_eq

def box23817_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram12_run0 0 0 0 7 (153981084390976) false).map Grid.toRows)
def box23817_12_gram12_left : Option (Grid 12) := box23817_12_gram12_leftRows.map Grid.ofRows
theorem box23817_12_gram12_left_eq : splitChild? row23817Orientation.signs box23817_12_gram12_run0 0 0 0 7 (153981084390976) false = box23817_12_gram12_left := by decide +kernel

def box23817_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram12_run0 0 0 0 7 (153981084390976) true).map Grid.toRows)
def box23817_12_gram12_right : Option (Grid 12) := box23817_12_gram12_rightRows.map Grid.ofRows
theorem box23817_12_gram12_right_eq : splitChild? row23817Orientation.signs box23817_12_gram12_run0 0 0 0 7 (153981084390976) true = box23817_12_gram12_right := by decide +kernel

theorem box23817_12_gram40_run : box23817_12_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_12_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_12_gram10_right

def box23817_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram10_right 0 0 1 2 (86989327729276) false).map Grid.toRows)
def box23817_12_gram40_left : Option (Grid 12) := box23817_12_gram40_leftRows.map Grid.ofRows
theorem box23817_12_gram40_left_eq : splitChild? row23817Orientation.signs box23817_12_gram10_right 0 0 1 2 (86989327729276) false = box23817_12_gram40_left := by decide +kernel

def box23817_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram10_right 0 0 1 2 (86989327729276) true).map Grid.toRows)
def box23817_12_gram40_right : Option (Grid 12) := box23817_12_gram40_rightRows.map Grid.ofRows
theorem box23817_12_gram40_right_eq : splitChild? row23817Orientation.signs box23817_12_gram10_right 0 0 1 2 (86989327729276) true = box23817_12_gram40_right := by decide +kernel

def box23817_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram40_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160))).map Grid.toRows)
def box23817_12_gram41_run0 : Option (Grid 12) := box23817_12_gram41_run0Rows.map Grid.ofRows
theorem box23817_12_gram41_run0_eq : (box23817_12_gram40_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160)) = box23817_12_gram41_run0 := by decide +kernel

theorem box23817_12_gram41_run : box23817_12_gram40_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160) = box23817_12_gram41_run0 :=
  box23817_12_gram41_run0_eq

def box23817_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram41_run0 0 0 0 7 (190387394749418) false).map Grid.toRows)
def box23817_12_gram41_left : Option (Grid 12) := box23817_12_gram41_leftRows.map Grid.ofRows
theorem box23817_12_gram41_left_eq : splitChild? row23817Orientation.signs box23817_12_gram41_run0 0 0 0 7 (190387394749418) false = box23817_12_gram41_left := by decide +kernel

def box23817_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram41_run0 0 0 0 7 (190387394749418) true).map Grid.toRows)
def box23817_12_gram41_right : Option (Grid 12) := box23817_12_gram41_rightRows.map Grid.ofRows
theorem box23817_12_gram41_right_eq : splitChild? row23817Orientation.signs box23817_12_gram41_run0 0 0 0 7 (190387394749418) true = box23817_12_gram41_right := by decide +kernel

def box23817_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram40_right.bind (run row23817Orientation.signs 15 0x42614251a641916021303210615254612130321061522130321021303210))).map Grid.toRows)
def box23817_12_gram58_run0 : Option (Grid 12) := box23817_12_gram58_run0Rows.map Grid.ofRows
theorem box23817_12_gram58_run0_eq : (box23817_12_gram40_right.bind (run row23817Orientation.signs 15 0x42614251a641916021303210615254612130321061522130321021303210)) = box23817_12_gram58_run0 := by decide +kernel

theorem box23817_12_gram58_run : box23817_12_gram40_right.bind (run row23817Orientation.signs 15 0x42614251a641916021303210615254612130321061522130321021303210) = box23817_12_gram58_run0 :=
  box23817_12_gram58_run0_eq

def box23817_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram58_run0 0 0 0 7 (190387394749418) false).map Grid.toRows)
def box23817_12_gram58_left : Option (Grid 12) := box23817_12_gram58_leftRows.map Grid.ofRows
theorem box23817_12_gram58_left_eq : splitChild? row23817Orientation.signs box23817_12_gram58_run0 0 0 0 7 (190387394749418) false = box23817_12_gram58_left := by decide +kernel

def box23817_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram58_run0 0 0 0 7 (190387394749418) true).map Grid.toRows)
def box23817_12_gram58_right : Option (Grid 12) := box23817_12_gram58_rightRows.map Grid.ofRows
theorem box23817_12_gram58_right_eq : splitChild? row23817Orientation.signs box23817_12_gram58_run0 0 0 0 7 (190387394749418) true = box23817_12_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
