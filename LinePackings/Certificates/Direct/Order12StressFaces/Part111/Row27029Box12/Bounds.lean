module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27029_12_start : Option (Grid 12) := box27029_12_startRows.map Grid.ofRows
theorem box27029_12_start_eq : (some (angleStart row27029Pattern row27029Cuts (208221114021707, 208590549928640))) = box27029_12_start := by decide +kernel

def box27029_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_start.bind (run row27029Orientation.signs 9 0x54103210a051502121505021a3b5b3528271))).map Grid.toRows)
def box27029_12_gram0_run0 : Option (Grid 12) := box27029_12_gram0_run0Rows.map Grid.ofRows
theorem box27029_12_gram0_run0_eq : (box27029_12_start.bind (run row27029Orientation.signs 9 0x54103210a051502121505021a3b5b3528271)) = box27029_12_gram0_run0 := by decide +kernel

theorem box27029_12_gram0_run : box27029_12_start.bind (run row27029Orientation.signs 9 0x54103210a051502121505021a3b5b3528271) = box27029_12_gram0_run0 :=
  box27029_12_gram0_run0_eq

def box27029_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram0_run0 0 0 1 11 (125259490421124) false).map Grid.toRows)
def box27029_12_gram0_left : Option (Grid 12) := box27029_12_gram0_leftRows.map Grid.ofRows
theorem box27029_12_gram0_left_eq : splitChild? row27029Orientation.signs box27029_12_gram0_run0 0 0 1 11 (125259490421124) false = box27029_12_gram0_left := by decide +kernel

def box27029_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram0_run0 0 0 1 11 (125259490421124) true).map Grid.toRows)
def box27029_12_gram0_right : Option (Grid 12) := box27029_12_gram0_rightRows.map Grid.ofRows
theorem box27029_12_gram0_right_eq : splitChild? row27029Orientation.signs box27029_12_gram0_run0 0 0 1 11 (125259490421124) true = box27029_12_gram0_right := by decide +kernel

def box27029_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_12_gram1_run0 : Option (Grid 12) := box27029_12_gram1_run0Rows.map Grid.ofRows
theorem box27029_12_gram1_run0_eq : (box27029_12_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_12_gram1_run0 := by decide +kernel

theorem box27029_12_gram1_run : box27029_12_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_12_gram1_run0 :=
  box27029_12_gram1_run0_eq

def box27029_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram1_run0 0 0 3 11 (-97053141706337) false).map Grid.toRows)
def box27029_12_gram1_left : Option (Grid 12) := box27029_12_gram1_leftRows.map Grid.ofRows
theorem box27029_12_gram1_left_eq : splitChild? row27029Orientation.signs box27029_12_gram1_run0 0 0 3 11 (-97053141706337) false = box27029_12_gram1_left := by decide +kernel

def box27029_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram1_run0 0 0 3 11 (-97053141706337) true).map Grid.toRows)
def box27029_12_gram1_right : Option (Grid 12) := box27029_12_gram1_rightRows.map Grid.ofRows
theorem box27029_12_gram1_right_eq : splitChild? row27029Orientation.signs box27029_12_gram1_run0 0 0 3 11 (-97053141706337) true = box27029_12_gram1_right := by decide +kernel

theorem box27029_12_gram11_run : box27029_12_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_12_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_12_gram1_right

def box27029_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram1_right 0 0 1 11 (83593960667366) false).map Grid.toRows)
def box27029_12_gram11_left : Option (Grid 12) := box27029_12_gram11_leftRows.map Grid.ofRows
theorem box27029_12_gram11_left_eq : splitChild? row27029Orientation.signs box27029_12_gram1_right 0 0 1 11 (83593960667366) false = box27029_12_gram11_left := by decide +kernel

def box27029_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram1_right 0 0 1 11 (83593960667366) true).map Grid.toRows)
def box27029_12_gram11_right : Option (Grid 12) := box27029_12_gram11_rightRows.map Grid.ofRows
theorem box27029_12_gram11_right_eq : splitChild? row27029Orientation.signs box27029_12_gram1_right 0 0 1 11 (83593960667366) true = box27029_12_gram11_right := by decide +kernel

def box27029_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram11_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
def box27029_12_gram19_run0 : Option (Grid 12) := box27029_12_gram19_run0Rows.map Grid.ofRows
theorem box27029_12_gram19_run0_eq : (box27029_12_gram11_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_12_gram19_run0 := by decide +kernel

theorem box27029_12_gram19_run : box27029_12_gram11_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_12_gram19_run0 :=
  box27029_12_gram19_run0_eq

def box27029_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram19_run0 0 0 3 11 (-61820651595398) false).map Grid.toRows)
def box27029_12_gram19_left : Option (Grid 12) := box27029_12_gram19_leftRows.map Grid.ofRows
theorem box27029_12_gram19_left_eq : splitChild? row27029Orientation.signs box27029_12_gram19_run0 0 0 3 11 (-61820651595398) false = box27029_12_gram19_left := by decide +kernel

def box27029_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram19_run0 0 0 3 11 (-61820651595398) true).map Grid.toRows)
def box27029_12_gram19_right : Option (Grid 12) := box27029_12_gram19_rightRows.map Grid.ofRows
theorem box27029_12_gram19_right_eq : splitChild? row27029Orientation.signs box27029_12_gram19_run0 0 0 3 11 (-61820651595398) true = box27029_12_gram19_right := by decide +kernel

def box27029_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram0_right.bind (run row27029Orientation.signs 4 0x61b5b781b351b051))).map Grid.toRows)
def box27029_12_gram62_run0 : Option (Grid 12) := box27029_12_gram62_run0Rows.map Grid.ofRows
theorem box27029_12_gram62_run0_eq : (box27029_12_gram0_right.bind (run row27029Orientation.signs 4 0x61b5b781b351b051)) = box27029_12_gram62_run0 := by decide +kernel

theorem box27029_12_gram62_run : box27029_12_gram0_right.bind (run row27029Orientation.signs 4 0x61b5b781b351b051) = box27029_12_gram62_run0 :=
  box27029_12_gram62_run0_eq

def box27029_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram62_run0 0 0 3 11 (-75094767155764) false).map Grid.toRows)
def box27029_12_gram62_left : Option (Grid 12) := box27029_12_gram62_leftRows.map Grid.ofRows
theorem box27029_12_gram62_left_eq : splitChild? row27029Orientation.signs box27029_12_gram62_run0 0 0 3 11 (-75094767155764) false = box27029_12_gram62_left := by decide +kernel

def box27029_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram62_run0 0 0 3 11 (-75094767155764) true).map Grid.toRows)
def box27029_12_gram62_right : Option (Grid 12) := box27029_12_gram62_rightRows.map Grid.ofRows
theorem box27029_12_gram62_right_eq : splitChild? row27029Orientation.signs box27029_12_gram62_run0 0 0 3 11 (-75094767155764) true = box27029_12_gram62_right := by decide +kernel

theorem box27029_12_gram64_run : box27029_12_gram62_right.bind (run row27029Orientation.signs 0 0x0) = box27029_12_gram62_right :=
  run_from_zero row27029Orientation.signs 0 box27029_12_gram62_right

def box27029_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram62_right 0 0 1 11 (166925020174882) false).map Grid.toRows)
def box27029_12_gram64_left : Option (Grid 12) := box27029_12_gram64_leftRows.map Grid.ofRows
theorem box27029_12_gram64_left_eq : splitChild? row27029Orientation.signs box27029_12_gram62_right 0 0 1 11 (166925020174882) false = box27029_12_gram64_left := by decide +kernel

def box27029_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram62_right 0 0 1 11 (166925020174882) true).map Grid.toRows)
def box27029_12_gram64_right : Option (Grid 12) := box27029_12_gram64_rightRows.map Grid.ofRows
theorem box27029_12_gram64_right_eq : splitChild? row27029Orientation.signs box27029_12_gram62_right 0 0 1 11 (166925020174882) true = box27029_12_gram64_right := by decide +kernel

def box27029_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram64_left.bind (run row27029Orientation.signs 2 0xa17571b5))).map Grid.toRows)
def box27029_12_gram65_run0 : Option (Grid 12) := box27029_12_gram65_run0Rows.map Grid.ofRows
theorem box27029_12_gram65_run0_eq : (box27029_12_gram64_left.bind (run row27029Orientation.signs 2 0xa17571b5)) = box27029_12_gram65_run0 := by decide +kernel

theorem box27029_12_gram65_run : box27029_12_gram64_left.bind (run row27029Orientation.signs 2 0xa17571b5) = box27029_12_gram65_run0 :=
  box27029_12_gram65_run0_eq

def box27029_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram65_run0 0 0 3 11 (-50841464320111) false).map Grid.toRows)
def box27029_12_gram65_left : Option (Grid 12) := box27029_12_gram65_leftRows.map Grid.ofRows
theorem box27029_12_gram65_left_eq : splitChild? row27029Orientation.signs box27029_12_gram65_run0 0 0 3 11 (-50841464320111) false = box27029_12_gram65_left := by decide +kernel

def box27029_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram65_run0 0 0 3 11 (-50841464320111) true).map Grid.toRows)
def box27029_12_gram65_right : Option (Grid 12) := box27029_12_gram65_rightRows.map Grid.ofRows
theorem box27029_12_gram65_right_eq : splitChild? row27029Orientation.signs box27029_12_gram65_run0 0 0 3 11 (-50841464320111) true = box27029_12_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
