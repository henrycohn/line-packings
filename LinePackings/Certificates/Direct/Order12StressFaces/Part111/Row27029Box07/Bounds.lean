module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27029_7_start : Option (Grid 12) := box27029_7_startRows.map Grid.ofRows
theorem box27029_7_start_eq : (some (angleStart row27029Pattern row27029Cuts (206373934487043, 206743370393976))) = box27029_7_start := by decide +kernel

def box27029_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_start.bind (run row27029Orientation.signs 9 0x54103210a05150212150b352b05270528271))).map Grid.toRows)
def box27029_7_gram0_run0 : Option (Grid 12) := box27029_7_gram0_run0Rows.map Grid.ofRows
theorem box27029_7_gram0_run0_eq : (box27029_7_start.bind (run row27029Orientation.signs 9 0x54103210a05150212150b352b05270528271)) = box27029_7_gram0_run0 := by decide +kernel

theorem box27029_7_gram0_run : box27029_7_start.bind (run row27029Orientation.signs 9 0x54103210a05150212150b352b05270528271) = box27029_7_gram0_run0 :=
  box27029_7_gram0_run0_eq

def box27029_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram0_run0 0 0 1 11 (118744426852852) false).map Grid.toRows)
def box27029_7_gram0_left : Option (Grid 12) := box27029_7_gram0_leftRows.map Grid.ofRows
theorem box27029_7_gram0_left_eq : splitChild? row27029Orientation.signs box27029_7_gram0_run0 0 0 1 11 (118744426852852) false = box27029_7_gram0_left := by decide +kernel

def box27029_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram0_run0 0 0 1 11 (118744426852852) true).map Grid.toRows)
def box27029_7_gram0_right : Option (Grid 12) := box27029_7_gram0_rightRows.map Grid.ofRows
theorem box27029_7_gram0_right_eq : splitChild? row27029Orientation.signs box27029_7_gram0_run0 0 0 1 11 (118744426852852) true = box27029_7_gram0_right := by decide +kernel

def box27029_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
def box27029_7_gram34_run0 : Option (Grid 12) := box27029_7_gram34_run0Rows.map Grid.ofRows
theorem box27029_7_gram34_run0_eq : (box27029_7_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_7_gram34_run0 := by decide +kernel

theorem box27029_7_gram34_run : box27029_7_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_7_gram34_run0 :=
  box27029_7_gram34_run0_eq

def box27029_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram34_run0 0 0 3 11 (-77896610302864) false).map Grid.toRows)
def box27029_7_gram34_left : Option (Grid 12) := box27029_7_gram34_leftRows.map Grid.ofRows
theorem box27029_7_gram34_left_eq : splitChild? row27029Orientation.signs box27029_7_gram34_run0 0 0 3 11 (-77896610302864) false = box27029_7_gram34_left := by decide +kernel

def box27029_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram34_run0 0 0 3 11 (-77896610302864) true).map Grid.toRows)
def box27029_7_gram34_right : Option (Grid 12) := box27029_7_gram34_rightRows.map Grid.ofRows
theorem box27029_7_gram34_right_eq : splitChild? row27029Orientation.signs box27029_7_gram34_run0 0 0 3 11 (-77896610302864) true = box27029_7_gram34_right := by decide +kernel

theorem box27029_7_gram36_run : box27029_7_gram34_right.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram34_right :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram34_right

def box27029_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram34_right 0 0 1 11 (162743898623414) false).map Grid.toRows)
def box27029_7_gram36_left : Option (Grid 12) := box27029_7_gram36_leftRows.map Grid.ofRows
theorem box27029_7_gram36_left_eq : splitChild? row27029Orientation.signs box27029_7_gram34_right 0 0 1 11 (162743898623414) false = box27029_7_gram36_left := by decide +kernel

def box27029_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram34_right 0 0 1 11 (162743898623414) true).map Grid.toRows)
def box27029_7_gram36_right : Option (Grid 12) := box27029_7_gram36_rightRows.map Grid.ofRows
theorem box27029_7_gram36_right_eq : splitChild? row27029Orientation.signs box27029_7_gram34_right 0 0 1 11 (162743898623414) true = box27029_7_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
