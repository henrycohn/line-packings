module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
def box36653_10_start : Option (Grid 11) := box36653_10_startRows.map Grid.ofRows
theorem box36653_10_start_eq : (some (angleStart row36653Pattern row36653Cuts (198516384590305, 198946249656300))) = box36653_10_start := by decide +kernel

def box36653_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_start.bind (run row36653Orientation.signs 3 0x603254a13260))).map Grid.toRows)
def box36653_10_gram0_run0 : Option (Grid 11) := box36653_10_gram0_run0Rows.map Grid.ofRows
theorem box36653_10_gram0_run0_eq : (box36653_10_start.bind (run row36653Orientation.signs 3 0x603254a13260)) = box36653_10_gram0_run0 := by decide +kernel

theorem box36653_10_gram0_run : box36653_10_start.bind (run row36653Orientation.signs 3 0x603254a13260) = box36653_10_gram0_run0 :=
  box36653_10_gram0_run0_eq

def box36653_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram0_run0 0 0 0 5 (98743659251047) false).map Grid.toRows)
def box36653_10_gram0_left : Option (Grid 11) := box36653_10_gram0_leftRows.map Grid.ofRows
theorem box36653_10_gram0_left_eq : splitChild? row36653Orientation.signs box36653_10_gram0_run0 0 0 0 5 (98743659251047) false = box36653_10_gram0_left := by decide +kernel

def box36653_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram0_run0 0 0 0 5 (98743659251047) true).map Grid.toRows)
def box36653_10_gram0_right : Option (Grid 11) := box36653_10_gram0_rightRows.map Grid.ofRows
theorem box36653_10_gram0_right_eq : splitChild? row36653Orientation.signs box36653_10_gram0_run0 0 0 0 5 (98743659251047) true = box36653_10_gram0_right := by decide +kernel

theorem box36653_10_gram1_run : box36653_10_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram0_left

def box36653_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram0_left 0 0 0 8 (98743659251047) false).map Grid.toRows)
def box36653_10_gram1_left : Option (Grid 11) := box36653_10_gram1_leftRows.map Grid.ofRows
theorem box36653_10_gram1_left_eq : splitChild? row36653Orientation.signs box36653_10_gram0_left 0 0 0 8 (98743659251047) false = box36653_10_gram1_left := by decide +kernel

def box36653_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram0_left 0 0 0 8 (98743659251047) true).map Grid.toRows)
def box36653_10_gram1_right : Option (Grid 11) := box36653_10_gram1_rightRows.map Grid.ofRows
theorem box36653_10_gram1_right_eq : splitChild? row36653Orientation.signs box36653_10_gram0_left 0 0 0 8 (98743659251047) true = box36653_10_gram1_right := by decide +kernel

def box36653_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_10_gram154_run0 : Option (Grid 11) := box36653_10_gram154_run0Rows.map Grid.ofRows
theorem box36653_10_gram154_run0_eq : (box36653_10_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram154_run0 := by decide +kernel

theorem box36653_10_gram154_run : box36653_10_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram154_run0 :=
  box36653_10_gram154_run0_eq

def box36653_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_run0 0 0 0 8 (98743659251047) false).map Grid.toRows)
def box36653_10_gram154_left : Option (Grid 11) := box36653_10_gram154_leftRows.map Grid.ofRows
theorem box36653_10_gram154_left_eq : splitChild? row36653Orientation.signs box36653_10_gram154_run0 0 0 0 8 (98743659251047) false = box36653_10_gram154_left := by decide +kernel

def box36653_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_run0 0 0 0 8 (98743659251047) true).map Grid.toRows)
def box36653_10_gram154_right : Option (Grid 11) := box36653_10_gram154_rightRows.map Grid.ofRows
theorem box36653_10_gram154_right_eq : splitChild? row36653Orientation.signs box36653_10_gram154_run0 0 0 0 8 (98743659251047) true = box36653_10_gram154_right := by decide +kernel

theorem box36653_10_gram155_run : box36653_10_gram154_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram154_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram154_left

def box36653_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_left 0 0 5 8 (-98743659251047) false).map Grid.toRows)
def box36653_10_gram155_left : Option (Grid 11) := box36653_10_gram155_leftRows.map Grid.ofRows
theorem box36653_10_gram155_left_eq : splitChild? row36653Orientation.signs box36653_10_gram154_left 0 0 5 8 (-98743659251047) false = box36653_10_gram155_left := by decide +kernel

def box36653_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_left 0 0 5 8 (-98743659251047) true).map Grid.toRows)
def box36653_10_gram155_right : Option (Grid 11) := box36653_10_gram155_rightRows.map Grid.ofRows
theorem box36653_10_gram155_right_eq : splitChild? row36653Orientation.signs box36653_10_gram154_left 0 0 5 8 (-98743659251047) true = box36653_10_gram155_right := by decide +kernel

theorem box36653_10_gram156_run : box36653_10_gram155_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram155_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram155_left

def box36653_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram155_left 0 0 0 5 (148844954453673) false).map Grid.toRows)
def box36653_10_gram156_left : Option (Grid 11) := box36653_10_gram156_leftRows.map Grid.ofRows
theorem box36653_10_gram156_left_eq : splitChild? row36653Orientation.signs box36653_10_gram155_left 0 0 0 5 (148844954453673) false = box36653_10_gram156_left := by decide +kernel

def box36653_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram155_left 0 0 0 5 (148844954453673) true).map Grid.toRows)
def box36653_10_gram156_right : Option (Grid 11) := box36653_10_gram156_rightRows.map Grid.ofRows
theorem box36653_10_gram156_right_eq : splitChild? row36653Orientation.signs box36653_10_gram155_left 0 0 0 5 (148844954453673) true = box36653_10_gram156_right := by decide +kernel

theorem box36653_10_gram206_run : box36653_10_gram156_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram156_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram156_right

def box36653_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram156_right 0 0 0 8 (48642364048420) false).map Grid.toRows)
def box36653_10_gram206_left : Option (Grid 11) := box36653_10_gram206_leftRows.map Grid.ofRows
theorem box36653_10_gram206_left_eq : splitChild? row36653Orientation.signs box36653_10_gram156_right 0 0 0 8 (48642364048420) false = box36653_10_gram206_left := by decide +kernel

def box36653_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram156_right 0 0 0 8 (48642364048420) true).map Grid.toRows)
def box36653_10_gram206_right : Option (Grid 11) := box36653_10_gram206_rightRows.map Grid.ofRows
theorem box36653_10_gram206_right_eq : splitChild? row36653Orientation.signs box36653_10_gram156_right 0 0 0 8 (48642364048420) true = box36653_10_gram206_right := by decide +kernel

theorem box36653_10_gram295_run : box36653_10_gram155_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram155_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram155_right

def box36653_10_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram155_right 0 0 0 5 (148844954453673) false).map Grid.toRows)
def box36653_10_gram295_left : Option (Grid 11) := box36653_10_gram295_leftRows.map Grid.ofRows
theorem box36653_10_gram295_left_eq : splitChild? row36653Orientation.signs box36653_10_gram155_right 0 0 0 5 (148844954453673) false = box36653_10_gram295_left := by decide +kernel

def box36653_10_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram155_right 0 0 0 5 (148844954453673) true).map Grid.toRows)
def box36653_10_gram295_right : Option (Grid 11) := box36653_10_gram295_rightRows.map Grid.ofRows
theorem box36653_10_gram295_right_eq : splitChild? row36653Orientation.signs box36653_10_gram155_right 0 0 0 5 (148844954453673) true = box36653_10_gram295_right := by decide +kernel

theorem box36653_10_gram323_run : box36653_10_gram295_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram295_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram295_right

def box36653_10_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram295_right 0 0 0 8 (48642364048420) false).map Grid.toRows)
def box36653_10_gram323_left : Option (Grid 11) := box36653_10_gram323_leftRows.map Grid.ofRows
theorem box36653_10_gram323_left_eq : splitChild? row36653Orientation.signs box36653_10_gram295_right 0 0 0 8 (48642364048420) false = box36653_10_gram323_left := by decide +kernel

def box36653_10_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram295_right 0 0 0 8 (48642364048420) true).map Grid.toRows)
def box36653_10_gram323_right : Option (Grid 11) := box36653_10_gram323_rightRows.map Grid.ofRows
theorem box36653_10_gram323_right_eq : splitChild? row36653Orientation.signs box36653_10_gram295_right 0 0 0 8 (48642364048420) true = box36653_10_gram323_right := by decide +kernel

theorem box36653_10_gram396_run : box36653_10_gram154_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram154_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram154_right

def box36653_10_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_right 0 0 5 8 (-98743659251047) false).map Grid.toRows)
def box36653_10_gram396_left : Option (Grid 11) := box36653_10_gram396_leftRows.map Grid.ofRows
theorem box36653_10_gram396_left_eq : splitChild? row36653Orientation.signs box36653_10_gram154_right 0 0 5 8 (-98743659251047) false = box36653_10_gram396_left := by decide +kernel

def box36653_10_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram154_right 0 0 5 8 (-98743659251047) true).map Grid.toRows)
def box36653_10_gram396_right : Option (Grid 11) := box36653_10_gram396_rightRows.map Grid.ofRows
theorem box36653_10_gram396_right_eq : splitChild? row36653Orientation.signs box36653_10_gram154_right 0 0 5 8 (-98743659251047) true = box36653_10_gram396_right := by decide +kernel

theorem box36653_10_gram397_run : box36653_10_gram396_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram396_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram396_left

def box36653_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram396_left 0 0 0 5 (148844954453673) false).map Grid.toRows)
def box36653_10_gram397_left : Option (Grid 11) := box36653_10_gram397_leftRows.map Grid.ofRows
theorem box36653_10_gram397_left_eq : splitChild? row36653Orientation.signs box36653_10_gram396_left 0 0 0 5 (148844954453673) false = box36653_10_gram397_left := by decide +kernel

def box36653_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram396_left 0 0 0 5 (148844954453673) true).map Grid.toRows)
def box36653_10_gram397_right : Option (Grid 11) := box36653_10_gram397_rightRows.map Grid.ofRows
theorem box36653_10_gram397_right_eq : splitChild? row36653Orientation.signs box36653_10_gram396_left 0 0 0 5 (148844954453673) true = box36653_10_gram397_right := by decide +kernel

theorem box36653_10_gram466_run : box36653_10_gram396_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram396_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram396_right

def box36653_10_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram396_right 0 0 0 5 (148844954453673) false).map Grid.toRows)
def box36653_10_gram466_left : Option (Grid 11) := box36653_10_gram466_leftRows.map Grid.ofRows
theorem box36653_10_gram466_left_eq : splitChild? row36653Orientation.signs box36653_10_gram396_right 0 0 0 5 (148844954453673) false = box36653_10_gram466_left := by decide +kernel

def box36653_10_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram396_right 0 0 0 5 (148844954453673) true).map Grid.toRows)
def box36653_10_gram466_right : Option (Grid 11) := box36653_10_gram466_rightRows.map Grid.ofRows
theorem box36653_10_gram466_right_eq : splitChild? row36653Orientation.signs box36653_10_gram396_right 0 0 0 5 (148844954453673) true = box36653_10_gram466_right := by decide +kernel

theorem box36653_10_gram518_run : box36653_10_gram466_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram466_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram466_right

def box36653_10_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram466_right 0 0 0 8 (148844954453673) false).map Grid.toRows)
def box36653_10_gram518_left : Option (Grid 11) := box36653_10_gram518_leftRows.map Grid.ofRows
theorem box36653_10_gram518_left_eq : splitChild? row36653Orientation.signs box36653_10_gram466_right 0 0 0 8 (148844954453673) false = box36653_10_gram518_left := by decide +kernel

def box36653_10_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram466_right 0 0 0 8 (148844954453673) true).map Grid.toRows)
def box36653_10_gram518_right : Option (Grid 11) := box36653_10_gram518_rightRows.map Grid.ofRows
theorem box36653_10_gram518_right_eq : splitChild? row36653Orientation.signs box36653_10_gram466_right 0 0 0 8 (148844954453673) true = box36653_10_gram518_right := by decide +kernel

theorem box36653_10_gram519_run : box36653_10_gram518_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram518_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram518_left

def box36653_10_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram518_left 0 0 5 8 (-48642364048421) false).map Grid.toRows)
def box36653_10_gram519_left : Option (Grid 11) := box36653_10_gram519_leftRows.map Grid.ofRows
theorem box36653_10_gram519_left_eq : splitChild? row36653Orientation.signs box36653_10_gram518_left 0 0 5 8 (-48642364048421) false = box36653_10_gram519_left := by decide +kernel

def box36653_10_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram518_left 0 0 5 8 (-48642364048421) true).map Grid.toRows)
def box36653_10_gram519_right : Option (Grid 11) := box36653_10_gram519_rightRows.map Grid.ofRows
theorem box36653_10_gram519_right_eq : splitChild? row36653Orientation.signs box36653_10_gram518_left 0 0 5 8 (-48642364048421) true = box36653_10_gram519_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
