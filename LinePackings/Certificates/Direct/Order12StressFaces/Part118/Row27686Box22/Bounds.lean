module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_22_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (207851678114774, 208036396068240)))).map Grid.toRows)
def box27686_22_start : Option (Grid 12) := box27686_22_startRows.map Grid.ofRows
theorem box27686_22_start_eq : (some (angleStart row27686Pattern row27686Cuts (207851678114774, 208036396068240))) = box27686_22_start := by decide +kernel

def box27686_22_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_start.bind (run row27686Orientation.signs 3 0xb76243909140))).map Grid.toRows)
def box27686_22_gram0_run0 : Option (Grid 12) := box27686_22_gram0_run0Rows.map Grid.ofRows
theorem box27686_22_gram0_run0_eq : (box27686_22_start.bind (run row27686Orientation.signs 3 0xb76243909140)) = box27686_22_gram0_run0 := by decide +kernel

theorem box27686_22_gram0_run : box27686_22_start.bind (run row27686Orientation.signs 3 0xb76243909140) = box27686_22_gram0_run0 :=
  box27686_22_gram0_run0_eq

def box27686_22_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_run0 0 0 3 7 (18422846146003) false).map Grid.toRows)
def box27686_22_gram0_left : Option (Grid 12) := box27686_22_gram0_leftRows.map Grid.ofRows
theorem box27686_22_gram0_left_eq : splitChild? row27686Orientation.signs box27686_22_gram0_run0 0 0 3 7 (18422846146003) false = box27686_22_gram0_left := by decide +kernel

def box27686_22_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_run0 0 0 3 7 (18422846146003) true).map Grid.toRows)
def box27686_22_gram0_right : Option (Grid 12) := box27686_22_gram0_rightRows.map Grid.ofRows
theorem box27686_22_gram0_right_eq : splitChild? row27686Orientation.signs box27686_22_gram0_run0 0 0 3 7 (18422846146003) true = box27686_22_gram0_right := by decide +kernel

theorem box27686_22_gram1_run : box27686_22_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram0_left

def box27686_22_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_left 0 0 3 7 (-76383928815116) false).map Grid.toRows)
def box27686_22_gram1_left : Option (Grid 12) := box27686_22_gram1_leftRows.map Grid.ofRows
theorem box27686_22_gram1_left_eq : splitChild? row27686Orientation.signs box27686_22_gram0_left 0 0 3 7 (-76383928815116) false = box27686_22_gram1_left := by decide +kernel

def box27686_22_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_left 0 0 3 7 (-76383928815116) true).map Grid.toRows)
def box27686_22_gram1_right : Option (Grid 12) := box27686_22_gram1_rightRows.map Grid.ofRows
theorem box27686_22_gram1_right_eq : splitChild? row27686Orientation.signs box27686_22_gram0_left 0 0 3 7 (-76383928815116) true = box27686_22_gram1_right := by decide +kernel

theorem box27686_22_gram27_run : box27686_22_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1_right

def box27686_22_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1_right 0 0 1 7 (-116766183236669) false).map Grid.toRows)
def box27686_22_gram27_left : Option (Grid 12) := box27686_22_gram27_leftRows.map Grid.ofRows
theorem box27686_22_gram27_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1_right 0 0 1 7 (-116766183236669) false = box27686_22_gram27_left := by decide +kernel

def box27686_22_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1_right 0 0 1 7 (-116766183236669) true).map Grid.toRows)
def box27686_22_gram27_right : Option (Grid 12) := box27686_22_gram27_rightRows.map Grid.ofRows
theorem box27686_22_gram27_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1_right 0 0 1 7 (-116766183236669) true = box27686_22_gram27_right := by decide +kernel

def box27686_22_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram27_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_22_gram28_run0 : Option (Grid 12) := box27686_22_gram28_run0Rows.map Grid.ofRows
theorem box27686_22_gram28_run0_eq : (box27686_22_gram27_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_22_gram28_run0 := by decide +kernel

theorem box27686_22_gram28_run : box27686_22_gram27_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_22_gram28_run0 :=
  box27686_22_gram28_run0_eq

def box27686_22_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram28_run0 0 0 1 10 (116766183236669) false).map Grid.toRows)
def box27686_22_gram28_left : Option (Grid 12) := box27686_22_gram28_leftRows.map Grid.ofRows
theorem box27686_22_gram28_left_eq : splitChild? row27686Orientation.signs box27686_22_gram28_run0 0 0 1 10 (116766183236669) false = box27686_22_gram28_left := by decide +kernel

def box27686_22_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram28_run0 0 0 1 10 (116766183236669) true).map Grid.toRows)
def box27686_22_gram28_right : Option (Grid 12) := box27686_22_gram28_rightRows.map Grid.ofRows
theorem box27686_22_gram28_right_eq : splitChild? row27686Orientation.signs box27686_22_gram28_run0 0 0 1 10 (116766183236669) true = box27686_22_gram28_right := by decide +kernel

theorem box27686_22_gram112_run : box27686_22_gram28_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram28_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram28_right

def box27686_22_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram28_right 0 0 3 7 (-28980541334557) false).map Grid.toRows)
def box27686_22_gram112_left : Option (Grid 12) := box27686_22_gram112_leftRows.map Grid.ofRows
theorem box27686_22_gram112_left_eq : splitChild? row27686Orientation.signs box27686_22_gram28_right 0 0 3 7 (-28980541334557) false = box27686_22_gram112_left := by decide +kernel

def box27686_22_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram28_right 0 0 3 7 (-28980541334557) true).map Grid.toRows)
def box27686_22_gram112_right : Option (Grid 12) := box27686_22_gram112_rightRows.map Grid.ofRows
theorem box27686_22_gram112_right_eq : splitChild? row27686Orientation.signs box27686_22_gram28_right 0 0 3 7 (-28980541334557) true = box27686_22_gram112_right := by decide +kernel

theorem box27686_22_gram146_run : box27686_22_gram112_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram112_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram112_right

def box27686_22_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram112_right 0 0 1 10 (162401289652454) false).map Grid.toRows)
def box27686_22_gram146_left : Option (Grid 12) := box27686_22_gram146_leftRows.map Grid.ofRows
theorem box27686_22_gram146_left_eq : splitChild? row27686Orientation.signs box27686_22_gram112_right 0 0 1 10 (162401289652454) false = box27686_22_gram146_left := by decide +kernel

def box27686_22_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram112_right 0 0 1 10 (162401289652454) true).map Grid.toRows)
def box27686_22_gram146_right : Option (Grid 12) := box27686_22_gram146_rightRows.map Grid.ofRows
theorem box27686_22_gram146_right_eq : splitChild? row27686Orientation.signs box27686_22_gram112_right 0 0 1 10 (162401289652454) true = box27686_22_gram146_right := by decide +kernel

theorem box27686_22_gram147_run : box27686_22_gram146_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram146_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram146_left

def box27686_22_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram146_left 0 0 1 7 (-162332380550244) false).map Grid.toRows)
def box27686_22_gram147_left : Option (Grid 12) := box27686_22_gram147_leftRows.map Grid.ofRows
theorem box27686_22_gram147_left_eq : splitChild? row27686Orientation.signs box27686_22_gram146_left 0 0 1 7 (-162332380550244) false = box27686_22_gram147_left := by decide +kernel

def box27686_22_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram146_left 0 0 1 7 (-162332380550244) true).map Grid.toRows)
def box27686_22_gram147_right : Option (Grid 12) := box27686_22_gram147_rightRows.map Grid.ofRows
theorem box27686_22_gram147_right_eq : splitChild? row27686Orientation.signs box27686_22_gram146_left 0 0 1 7 (-162332380550244) true = box27686_22_gram147_right := by decide +kernel

def box27686_22_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram147_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_22_gram149_run0 : Option (Grid 12) := box27686_22_gram149_run0Rows.map Grid.ofRows
theorem box27686_22_gram149_run0_eq : (box27686_22_gram147_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram149_run0 := by decide +kernel

theorem box27686_22_gram149_run : box27686_22_gram147_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram149_run0 :=
  box27686_22_gram149_run0_eq

def box27686_22_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram149_run0 0 0 3 7 (-5278847594277) false).map Grid.toRows)
def box27686_22_gram149_left : Option (Grid 12) := box27686_22_gram149_leftRows.map Grid.ofRows
theorem box27686_22_gram149_left_eq : splitChild? row27686Orientation.signs box27686_22_gram149_run0 0 0 3 7 (-5278847594277) false = box27686_22_gram149_left := by decide +kernel

def box27686_22_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram149_run0 0 0 3 7 (-5278847594277) true).map Grid.toRows)
def box27686_22_gram149_right : Option (Grid 12) := box27686_22_gram149_rightRows.map Grid.ofRows
theorem box27686_22_gram149_right_eq : splitChild? row27686Orientation.signs box27686_22_gram149_run0 0 0 3 7 (-5278847594277) true = box27686_22_gram149_right := by decide +kernel

theorem box27686_22_gram150_run : box27686_22_gram149_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram149_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram149_left

def box27686_22_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram149_left 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram150_left : Option (Grid 12) := box27686_22_gram150_leftRows.map Grid.ofRows
theorem box27686_22_gram150_left_eq : splitChild? row27686Orientation.signs box27686_22_gram149_left 0 0 1 10 (139583736444561) false = box27686_22_gram150_left := by decide +kernel

def box27686_22_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram149_left 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram150_right : Option (Grid 12) := box27686_22_gram150_rightRows.map Grid.ofRows
theorem box27686_22_gram150_right_eq : splitChild? row27686Orientation.signs box27686_22_gram149_left 0 0 1 10 (139583736444561) true = box27686_22_gram150_right := by decide +kernel

theorem box27686_22_gram271_run : box27686_22_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram27_right

def box27686_22_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram27_right 0 0 1 10 (116766183236669) false).map Grid.toRows)
def box27686_22_gram271_left : Option (Grid 12) := box27686_22_gram271_leftRows.map Grid.ofRows
theorem box27686_22_gram271_left_eq : splitChild? row27686Orientation.signs box27686_22_gram27_right 0 0 1 10 (116766183236669) false = box27686_22_gram271_left := by decide +kernel

def box27686_22_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram27_right 0 0 1 10 (116766183236669) true).map Grid.toRows)
def box27686_22_gram271_right : Option (Grid 12) := box27686_22_gram271_rightRows.map Grid.ofRows
theorem box27686_22_gram271_right_eq : splitChild? row27686Orientation.signs box27686_22_gram27_right 0 0 1 10 (116766183236669) true = box27686_22_gram271_right := by decide +kernel

theorem box27686_22_gram272_run : box27686_22_gram271_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram271_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram271_left

def box27686_22_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram271_left 0 0 3 7 (-28980541334557) false).map Grid.toRows)
def box27686_22_gram272_left : Option (Grid 12) := box27686_22_gram272_leftRows.map Grid.ofRows
theorem box27686_22_gram272_left_eq : splitChild? row27686Orientation.signs box27686_22_gram271_left 0 0 3 7 (-28980541334557) false = box27686_22_gram272_left := by decide +kernel

def box27686_22_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram271_left 0 0 3 7 (-28980541334557) true).map Grid.toRows)
def box27686_22_gram272_right : Option (Grid 12) := box27686_22_gram272_rightRows.map Grid.ofRows
theorem box27686_22_gram272_right_eq : splitChild? row27686Orientation.signs box27686_22_gram271_left 0 0 3 7 (-28980541334557) true = box27686_22_gram272_right := by decide +kernel

theorem box27686_22_gram308_run : box27686_22_gram272_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram272_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram272_right

def box27686_22_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram272_right 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram308_left : Option (Grid 12) := box27686_22_gram308_leftRows.map Grid.ofRows
theorem box27686_22_gram308_left_eq : splitChild? row27686Orientation.signs box27686_22_gram272_right 0 0 1 7 (-71131076820884) false = box27686_22_gram308_left := by decide +kernel

def box27686_22_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram272_right 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram308_right : Option (Grid 12) := box27686_22_gram308_rightRows.map Grid.ofRows
theorem box27686_22_gram308_right_eq : splitChild? row27686Orientation.signs box27686_22_gram272_right 0 0 1 7 (-71131076820884) true = box27686_22_gram308_right := by decide +kernel

theorem box27686_22_gram309_run : box27686_22_gram308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram308_left

def box27686_22_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram308_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
def box27686_22_gram309_left : Option (Grid 12) := box27686_22_gram309_leftRows.map Grid.ofRows
theorem box27686_22_gram309_left_eq : splitChild? row27686Orientation.signs box27686_22_gram308_left 0 0 1 10 (71131076820883) false = box27686_22_gram309_left := by decide +kernel

def box27686_22_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram308_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
def box27686_22_gram309_right : Option (Grid 12) := box27686_22_gram309_rightRows.map Grid.ofRows
theorem box27686_22_gram309_right_eq : splitChild? row27686Orientation.signs box27686_22_gram308_left 0 0 1 10 (71131076820883) true = box27686_22_gram309_right := by decide +kernel

theorem box27686_22_gram325_run : box27686_22_gram309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram309_right

def box27686_22_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram309_right 0 0 3 7 (-5278847594277) false).map Grid.toRows)
def box27686_22_gram325_left : Option (Grid 12) := box27686_22_gram325_leftRows.map Grid.ofRows
theorem box27686_22_gram325_left_eq : splitChild? row27686Orientation.signs box27686_22_gram309_right 0 0 3 7 (-5278847594277) false = box27686_22_gram325_left := by decide +kernel

def box27686_22_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram309_right 0 0 3 7 (-5278847594277) true).map Grid.toRows)
def box27686_22_gram325_right : Option (Grid 12) := box27686_22_gram325_rightRows.map Grid.ofRows
theorem box27686_22_gram325_right_eq : splitChild? row27686Orientation.signs box27686_22_gram309_right 0 0 3 7 (-5278847594277) true = box27686_22_gram325_right := by decide +kernel

def box27686_22_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram308_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_22_gram366_run0 : Option (Grid 12) := box27686_22_gram366_run0Rows.map Grid.ofRows
theorem box27686_22_gram366_run0_eq : (box27686_22_gram308_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_22_gram366_run0 := by decide +kernel

theorem box27686_22_gram366_run : box27686_22_gram308_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_22_gram366_run0 :=
  box27686_22_gram366_run0_eq

def box27686_22_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram366_run0 0 0 1 10 (71131076820883) false).map Grid.toRows)
def box27686_22_gram366_left : Option (Grid 12) := box27686_22_gram366_leftRows.map Grid.ofRows
theorem box27686_22_gram366_left_eq : splitChild? row27686Orientation.signs box27686_22_gram366_run0 0 0 1 10 (71131076820883) false = box27686_22_gram366_left := by decide +kernel

def box27686_22_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram366_run0 0 0 1 10 (71131076820883) true).map Grid.toRows)
def box27686_22_gram366_right : Option (Grid 12) := box27686_22_gram366_rightRows.map Grid.ofRows
theorem box27686_22_gram366_right_eq : splitChild? row27686Orientation.signs box27686_22_gram366_run0 0 0 1 10 (71131076820883) true = box27686_22_gram366_right := by decide +kernel

theorem box27686_22_gram382_run : box27686_22_gram366_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram366_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram366_right

def box27686_22_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram366_right 0 0 3 7 (-5278847594277) false).map Grid.toRows)
def box27686_22_gram382_left : Option (Grid 12) := box27686_22_gram382_leftRows.map Grid.ofRows
theorem box27686_22_gram382_left_eq : splitChild? row27686Orientation.signs box27686_22_gram366_right 0 0 3 7 (-5278847594277) false = box27686_22_gram382_left := by decide +kernel

def box27686_22_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram366_right 0 0 3 7 (-5278847594277) true).map Grid.toRows)
def box27686_22_gram382_right : Option (Grid 12) := box27686_22_gram382_rightRows.map Grid.ofRows
theorem box27686_22_gram382_right_eq : splitChild? row27686Orientation.signs box27686_22_gram366_right 0 0 3 7 (-5278847594277) true = box27686_22_gram382_right := by decide +kernel

def box27686_22_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram382_right.bind (run row27686Orientation.signs 11 0x21733210217321303210217321303210217370322130))).map Grid.toRows)
def box27686_22_gram396_run0 : Option (Grid 12) := box27686_22_gram396_run0Rows.map Grid.ofRows
theorem box27686_22_gram396_run0_eq : (box27686_22_gram382_right.bind (run row27686Orientation.signs 11 0x21733210217321303210217321303210217370322130)) = box27686_22_gram396_run0 := by decide +kernel

theorem box27686_22_gram396_run : box27686_22_gram382_right.bind (run row27686Orientation.signs 11 0x21733210217321303210217321303210217370322130) = box27686_22_gram396_run0 :=
  box27686_22_gram396_run0_eq

def box27686_22_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram396_run0 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram396_left : Option (Grid 12) := box27686_22_gram396_leftRows.map Grid.ofRows
theorem box27686_22_gram396_left_eq : splitChild? row27686Orientation.signs box27686_22_gram396_run0 0 0 1 7 (-48313523612991) false = box27686_22_gram396_left := by decide +kernel

def box27686_22_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram396_run0 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram396_right : Option (Grid 12) := box27686_22_gram396_rightRows.map Grid.ofRows
theorem box27686_22_gram396_right_eq : splitChild? row27686Orientation.signs box27686_22_gram396_run0 0 0 1 7 (-48313523612991) true = box27686_22_gram396_right := by decide +kernel

theorem box27686_22_gram415_run : box27686_22_gram271_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram271_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram271_right

def box27686_22_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram271_right 0 0 3 7 (-28980541334557) false).map Grid.toRows)
def box27686_22_gram415_left : Option (Grid 12) := box27686_22_gram415_leftRows.map Grid.ofRows
theorem box27686_22_gram415_left_eq : splitChild? row27686Orientation.signs box27686_22_gram271_right 0 0 3 7 (-28980541334557) false = box27686_22_gram415_left := by decide +kernel

def box27686_22_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram271_right 0 0 3 7 (-28980541334557) true).map Grid.toRows)
def box27686_22_gram415_right : Option (Grid 12) := box27686_22_gram415_rightRows.map Grid.ofRows
theorem box27686_22_gram415_right_eq : splitChild? row27686Orientation.signs box27686_22_gram271_right 0 0 3 7 (-28980541334557) true = box27686_22_gram415_right := by decide +kernel

theorem box27686_22_gram453_run : box27686_22_gram415_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram415_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram415_right

def box27686_22_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram415_right 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram453_left : Option (Grid 12) := box27686_22_gram453_leftRows.map Grid.ofRows
theorem box27686_22_gram453_left_eq : splitChild? row27686Orientation.signs box27686_22_gram415_right 0 0 1 7 (-71131076820884) false = box27686_22_gram453_left := by decide +kernel

def box27686_22_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram415_right 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram453_right : Option (Grid 12) := box27686_22_gram453_rightRows.map Grid.ofRows
theorem box27686_22_gram453_right_eq : splitChild? row27686Orientation.signs box27686_22_gram415_right 0 0 1 7 (-71131076820884) true = box27686_22_gram453_right := by decide +kernel

theorem box27686_22_gram454_run : box27686_22_gram453_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram453_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram453_left

def box27686_22_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram453_left 0 0 1 10 (162401289652454) false).map Grid.toRows)
def box27686_22_gram454_left : Option (Grid 12) := box27686_22_gram454_leftRows.map Grid.ofRows
theorem box27686_22_gram454_left_eq : splitChild? row27686Orientation.signs box27686_22_gram453_left 0 0 1 10 (162401289652454) false = box27686_22_gram454_left := by decide +kernel

def box27686_22_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram453_left 0 0 1 10 (162401289652454) true).map Grid.toRows)
def box27686_22_gram454_right : Option (Grid 12) := box27686_22_gram454_rightRows.map Grid.ofRows
theorem box27686_22_gram454_right_eq : splitChild? row27686Orientation.signs box27686_22_gram453_left 0 0 1 10 (162401289652454) true = box27686_22_gram454_right := by decide +kernel

def box27686_22_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram454_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_22_gram455_run0 : Option (Grid 12) := box27686_22_gram455_run0Rows.map Grid.ofRows
theorem box27686_22_gram455_run0_eq : (box27686_22_gram454_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_22_gram455_run0 := by decide +kernel

theorem box27686_22_gram455_run : box27686_22_gram454_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_22_gram455_run0 :=
  box27686_22_gram455_run0_eq

def box27686_22_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram455_run0 0 0 3 7 (-5278847594277) false).map Grid.toRows)
def box27686_22_gram455_left : Option (Grid 12) := box27686_22_gram455_leftRows.map Grid.ofRows
theorem box27686_22_gram455_left_eq : splitChild? row27686Orientation.signs box27686_22_gram455_run0 0 0 3 7 (-5278847594277) false = box27686_22_gram455_left := by decide +kernel

def box27686_22_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram455_run0 0 0 3 7 (-5278847594277) true).map Grid.toRows)
def box27686_22_gram455_right : Option (Grid 12) := box27686_22_gram455_rightRows.map Grid.ofRows
theorem box27686_22_gram455_right_eq : splitChild? row27686Orientation.signs box27686_22_gram455_run0 0 0 3 7 (-5278847594277) true = box27686_22_gram455_right := by decide +kernel

def box27686_22_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram455_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_22_gram456_run0 : Option (Grid 12) := box27686_22_gram456_run0Rows.map Grid.ofRows
theorem box27686_22_gram456_run0_eq : (box27686_22_gram455_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_22_gram456_run0 := by decide +kernel

theorem box27686_22_gram456_run : box27686_22_gram455_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_22_gram456_run0 :=
  box27686_22_gram456_run0_eq

def box27686_22_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram456_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram456_left : Option (Grid 12) := box27686_22_gram456_leftRows.map Grid.ofRows
theorem box27686_22_gram456_left_eq : splitChild? row27686Orientation.signs box27686_22_gram456_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram456_left := by decide +kernel

def box27686_22_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram456_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram456_right : Option (Grid 12) := box27686_22_gram456_rightRows.map Grid.ofRows
theorem box27686_22_gram456_right_eq : splitChild? row27686Orientation.signs box27686_22_gram456_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram456_right := by decide +kernel

def box27686_22_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram456_left.bind (run row27686Orientation.signs 6 0x983191409541403191434371))).map Grid.toRows)
def box27686_22_gram457_run0 : Option (Grid 12) := box27686_22_gram457_run0Rows.map Grid.ofRows
theorem box27686_22_gram457_run0_eq : (box27686_22_gram456_left.bind (run row27686Orientation.signs 6 0x983191409541403191434371)) = box27686_22_gram457_run0 := by decide +kernel

theorem box27686_22_gram457_run : box27686_22_gram456_left.bind (run row27686Orientation.signs 6 0x983191409541403191434371) = box27686_22_gram457_run0 :=
  box27686_22_gram457_run0_eq

def box27686_22_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram457_left : Option (Grid 12) := box27686_22_gram457_leftRows.map Grid.ofRows
theorem box27686_22_gram457_left_eq : splitChild? row27686Orientation.signs box27686_22_gram457_run0 0 0 1 10 (139583736444561) false = box27686_22_gram457_left := by decide +kernel

def box27686_22_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram457_right : Option (Grid 12) := box27686_22_gram457_rightRows.map Grid.ofRows
theorem box27686_22_gram457_right_eq : splitChild? row27686Orientation.signs box27686_22_gram457_run0 0 0 1 10 (139583736444561) true = box27686_22_gram457_right := by decide +kernel

theorem box27686_22_gram479_run : box27686_22_gram457_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram457_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram457_right

def box27686_22_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_right 0 0 3 7 (-17129694464417) false).map Grid.toRows)
def box27686_22_gram479_left : Option (Grid 12) := box27686_22_gram479_leftRows.map Grid.ofRows
theorem box27686_22_gram479_left_eq : splitChild? row27686Orientation.signs box27686_22_gram457_right 0 0 3 7 (-17129694464417) false = box27686_22_gram479_left := by decide +kernel

def box27686_22_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_right 0 0 3 7 (-17129694464417) true).map Grid.toRows)
def box27686_22_gram479_right : Option (Grid 12) := box27686_22_gram479_rightRows.map Grid.ofRows
theorem box27686_22_gram479_right_eq : splitChild? row27686Orientation.signs box27686_22_gram457_right 0 0 3 7 (-17129694464417) true = box27686_22_gram479_right := by decide +kernel

def box27686_22_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram456_right.bind (run row27686Orientation.signs 9 0x9230a9419541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_22_gram506_run0 : Option (Grid 12) := box27686_22_gram506_run0Rows.map Grid.ofRows
theorem box27686_22_gram506_run0_eq : (box27686_22_gram456_right.bind (run row27686Orientation.signs 9 0x9230a9419541327043a7a4715471a3717031)) = box27686_22_gram506_run0 := by decide +kernel

theorem box27686_22_gram506_run : box27686_22_gram456_right.bind (run row27686Orientation.signs 9 0x9230a9419541327043a7a4715471a3717031) = box27686_22_gram506_run0 :=
  box27686_22_gram506_run0_eq

def box27686_22_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram506_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram506_left : Option (Grid 12) := box27686_22_gram506_leftRows.map Grid.ofRows
theorem box27686_22_gram506_left_eq : splitChild? row27686Orientation.signs box27686_22_gram506_run0 0 0 1 10 (139583736444561) false = box27686_22_gram506_left := by decide +kernel

def box27686_22_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram506_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram506_right : Option (Grid 12) := box27686_22_gram506_rightRows.map Grid.ofRows
theorem box27686_22_gram506_right_eq : splitChild? row27686Orientation.signs box27686_22_gram506_run0 0 0 1 10 (139583736444561) true = box27686_22_gram506_right := by decide +kernel

def box27686_22_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram506_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_22_gram507_run0 : Option (Grid 12) := box27686_22_gram507_run0Rows.map Grid.ofRows
theorem box27686_22_gram507_run0_eq : (box27686_22_gram506_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_22_gram507_run0 := by decide +kernel

theorem box27686_22_gram507_run : box27686_22_gram506_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_22_gram507_run0 :=
  box27686_22_gram507_run0_eq

def box27686_22_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram507_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
def box27686_22_gram507_left : Option (Grid 12) := box27686_22_gram507_leftRows.map Grid.ofRows
theorem box27686_22_gram507_left_eq : splitChild? row27686Orientation.signs box27686_22_gram507_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram507_left := by decide +kernel

def box27686_22_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram507_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
def box27686_22_gram507_right : Option (Grid 12) := box27686_22_gram507_rightRows.map Grid.ofRows
theorem box27686_22_gram507_right_eq : splitChild? row27686Orientation.signs box27686_22_gram507_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram507_right := by decide +kernel

theorem box27686_22_gram521_run : box27686_22_gram507_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram507_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram507_right

def box27686_22_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram507_right 0 0 1 7 (-82539853424831) false).map Grid.toRows)
def box27686_22_gram521_left : Option (Grid 12) := box27686_22_gram521_leftRows.map Grid.ofRows
theorem box27686_22_gram521_left_eq : splitChild? row27686Orientation.signs box27686_22_gram507_right 0 0 1 7 (-82539853424831) false = box27686_22_gram521_left := by decide +kernel

def box27686_22_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram507_right 0 0 1 7 (-82539853424831) true).map Grid.toRows)
def box27686_22_gram521_right : Option (Grid 12) := box27686_22_gram521_rightRows.map Grid.ofRows
theorem box27686_22_gram521_right_eq : splitChild? row27686Orientation.signs box27686_22_gram507_right 0 0 1 7 (-82539853424831) true = box27686_22_gram521_right := by decide +kernel

theorem box27686_22_gram559_run : box27686_22_gram455_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram455_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram455_right

def box27686_22_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram455_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram559_left : Option (Grid 12) := box27686_22_gram559_leftRows.map Grid.ofRows
theorem box27686_22_gram559_left_eq : splitChild? row27686Orientation.signs box27686_22_gram455_right 0 0 1 7 (-93948630028777) false = box27686_22_gram559_left := by decide +kernel

def box27686_22_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram455_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram559_right : Option (Grid 12) := box27686_22_gram559_rightRows.map Grid.ofRows
theorem box27686_22_gram559_right_eq : splitChild? row27686Orientation.signs box27686_22_gram455_right 0 0 1 7 (-93948630028777) true = box27686_22_gram559_right := by decide +kernel

def box27686_22_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram559_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_22_gram560_run0 : Option (Grid 12) := box27686_22_gram560_run0Rows.map Grid.ofRows
theorem box27686_22_gram560_run0_eq : (box27686_22_gram559_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_22_gram560_run0 := by decide +kernel

theorem box27686_22_gram560_run : box27686_22_gram559_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_22_gram560_run0 :=
  box27686_22_gram560_run0_eq

def box27686_22_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram560_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram560_left : Option (Grid 12) := box27686_22_gram560_leftRows.map Grid.ofRows
theorem box27686_22_gram560_left_eq : splitChild? row27686Orientation.signs box27686_22_gram560_run0 0 0 1 10 (139583736444561) false = box27686_22_gram560_left := by decide +kernel

def box27686_22_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram560_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram560_right : Option (Grid 12) := box27686_22_gram560_rightRows.map Grid.ofRows
theorem box27686_22_gram560_right_eq : splitChild? row27686Orientation.signs box27686_22_gram560_run0 0 0 1 10 (139583736444561) true = box27686_22_gram560_right := by decide +kernel

theorem box27686_22_gram578_run : box27686_22_gram560_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram560_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram560_right

def box27686_22_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram560_right 0 0 3 7 (6571999275863) false).map Grid.toRows)
def box27686_22_gram578_left : Option (Grid 12) := box27686_22_gram578_leftRows.map Grid.ofRows
theorem box27686_22_gram578_left_eq : splitChild? row27686Orientation.signs box27686_22_gram560_right 0 0 3 7 (6571999275863) false = box27686_22_gram578_left := by decide +kernel

def box27686_22_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram560_right 0 0 3 7 (6571999275863) true).map Grid.toRows)
def box27686_22_gram578_right : Option (Grid 12) := box27686_22_gram578_rightRows.map Grid.ofRows
theorem box27686_22_gram578_right_eq : splitChild? row27686Orientation.signs box27686_22_gram560_right 0 0 3 7 (6571999275863) true = box27686_22_gram578_right := by decide +kernel

def box27686_22_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram559_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471))).map Grid.toRows)
def box27686_22_gram609_run0 : Option (Grid 12) := box27686_22_gram609_run0Rows.map Grid.ofRows
theorem box27686_22_gram609_run0_eq : (box27686_22_gram559_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471)) = box27686_22_gram609_run0 := by decide +kernel

theorem box27686_22_gram609_run : box27686_22_gram559_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471) = box27686_22_gram609_run0 :=
  box27686_22_gram609_run0_eq

def box27686_22_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram609_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram609_left : Option (Grid 12) := box27686_22_gram609_leftRows.map Grid.ofRows
theorem box27686_22_gram609_left_eq : splitChild? row27686Orientation.signs box27686_22_gram609_run0 0 0 1 10 (139583736444561) false = box27686_22_gram609_left := by decide +kernel

def box27686_22_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram609_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram609_right : Option (Grid 12) := box27686_22_gram609_rightRows.map Grid.ofRows
theorem box27686_22_gram609_right_eq : splitChild? row27686Orientation.signs box27686_22_gram609_run0 0 0 1 10 (139583736444561) true = box27686_22_gram609_right := by decide +kernel

def box27686_22_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram609_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_22_gram610_run0 : Option (Grid 12) := box27686_22_gram610_run0Rows.map Grid.ofRows
theorem box27686_22_gram610_run0_eq : (box27686_22_gram609_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_22_gram610_run0 := by decide +kernel

theorem box27686_22_gram610_run : box27686_22_gram609_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_22_gram610_run0 :=
  box27686_22_gram610_run0_eq

def box27686_22_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram610_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
def box27686_22_gram610_left : Option (Grid 12) := box27686_22_gram610_leftRows.map Grid.ofRows
theorem box27686_22_gram610_left_eq : splitChild? row27686Orientation.signs box27686_22_gram610_run0 0 0 3 7 (6571999275863) false = box27686_22_gram610_left := by decide +kernel

def box27686_22_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram610_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
def box27686_22_gram610_right : Option (Grid 12) := box27686_22_gram610_rightRows.map Grid.ofRows
theorem box27686_22_gram610_right_eq : splitChild? row27686Orientation.signs box27686_22_gram610_run0 0 0 3 7 (6571999275863) true = box27686_22_gram610_right := by decide +kernel

def box27686_22_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram609_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_22_gram635_run0 : Option (Grid 12) := box27686_22_gram635_run0Rows.map Grid.ofRows
theorem box27686_22_gram635_run0_eq : (box27686_22_gram609_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_22_gram635_run0 := by decide +kernel

theorem box27686_22_gram635_run : box27686_22_gram609_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_22_gram635_run0 :=
  box27686_22_gram635_run0_eq

def box27686_22_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram635_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
def box27686_22_gram635_left : Option (Grid 12) := box27686_22_gram635_leftRows.map Grid.ofRows
theorem box27686_22_gram635_left_eq : splitChild? row27686Orientation.signs box27686_22_gram635_run0 0 0 3 7 (6571999275863) false = box27686_22_gram635_left := by decide +kernel

def box27686_22_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram635_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
def box27686_22_gram635_right : Option (Grid 12) := box27686_22_gram635_rightRows.map Grid.ofRows
theorem box27686_22_gram635_right_eq : splitChild? row27686Orientation.signs box27686_22_gram635_run0 0 0 3 7 (6571999275863) true = box27686_22_gram635_right := by decide +kernel

def box27686_22_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram453_right.bind (run row27686Orientation.signs 13 0x2173321021733210217332102173213032707032a173a3717031))).map Grid.toRows)
def box27686_22_gram675_run0 : Option (Grid 12) := box27686_22_gram675_run0Rows.map Grid.ofRows
theorem box27686_22_gram675_run0_eq : (box27686_22_gram453_right.bind (run row27686Orientation.signs 13 0x2173321021733210217332102173213032707032a173a3717031)) = box27686_22_gram675_run0 := by decide +kernel

theorem box27686_22_gram675_run : box27686_22_gram453_right.bind (run row27686Orientation.signs 13 0x2173321021733210217332102173213032707032a173a3717031) = box27686_22_gram675_run0 :=
  box27686_22_gram675_run0_eq

def box27686_22_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram675_run0 0 0 1 10 (146642536784533) false).map Grid.toRows)
def box27686_22_gram675_left : Option (Grid 12) := box27686_22_gram675_leftRows.map Grid.ofRows
theorem box27686_22_gram675_left_eq : splitChild? row27686Orientation.signs box27686_22_gram675_run0 0 0 1 10 (146642536784533) false = box27686_22_gram675_left := by decide +kernel

def box27686_22_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram675_run0 0 0 1 10 (146642536784533) true).map Grid.toRows)
def box27686_22_gram675_right : Option (Grid 12) := box27686_22_gram675_rightRows.map Grid.ofRows
theorem box27686_22_gram675_right_eq : splitChild? row27686Orientation.signs box27686_22_gram675_run0 0 0 1 10 (146642536784533) true = box27686_22_gram675_right := by decide +kernel

def box27686_22_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram675_left.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303210))).map Grid.toRows)
def box27686_22_gram676_run0 : Option (Grid 12) := box27686_22_gram676_run0Rows.map Grid.ofRows
theorem box27686_22_gram676_run0_eq : (box27686_22_gram675_left.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303210)) = box27686_22_gram676_run0 := by decide +kernel

theorem box27686_22_gram676_run : box27686_22_gram675_left.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303210) = box27686_22_gram676_run0 :=
  box27686_22_gram676_run0_eq

def box27686_22_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram676_run0 0 0 3 7 (-5278847594277) false).map Grid.toRows)
def box27686_22_gram676_left : Option (Grid 12) := box27686_22_gram676_leftRows.map Grid.ofRows
theorem box27686_22_gram676_left_eq : splitChild? row27686Orientation.signs box27686_22_gram676_run0 0 0 3 7 (-5278847594277) false = box27686_22_gram676_left := by decide +kernel

def box27686_22_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram676_run0 0 0 3 7 (-5278847594277) true).map Grid.toRows)
def box27686_22_gram676_right : Option (Grid 12) := box27686_22_gram676_rightRows.map Grid.ofRows
theorem box27686_22_gram676_right_eq : splitChild? row27686Orientation.signs box27686_22_gram676_run0 0 0 3 7 (-5278847594277) true = box27686_22_gram676_right := by decide +kernel

def box27686_22_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram676_right.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
def box27686_22_gram690_run0 : Option (Grid 12) := box27686_22_gram690_run0Rows.map Grid.ofRows
theorem box27686_22_gram690_run0_eq : (box27686_22_gram676_right.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_22_gram690_run0 := by decide +kernel

theorem box27686_22_gram690_run : box27686_22_gram676_right.bind (run row27686Orientation.signs 4 0x2173213032102173) = box27686_22_gram690_run0 :=
  box27686_22_gram690_run0_eq

def box27686_22_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram690_run0 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram690_left : Option (Grid 12) := box27686_22_gram690_leftRows.map Grid.ofRows
theorem box27686_22_gram690_left_eq : splitChild? row27686Orientation.signs box27686_22_gram690_run0 0 0 1 7 (-48313523612991) false = box27686_22_gram690_left := by decide +kernel

def box27686_22_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram690_run0 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram690_right : Option (Grid 12) := box27686_22_gram690_rightRows.map Grid.ofRows
theorem box27686_22_gram690_right_eq : splitChild? row27686Orientation.signs box27686_22_gram690_run0 0 0 1 7 (-48313523612991) true = box27686_22_gram690_right := by decide +kernel

def box27686_22_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram690_left.bind (run row27686Orientation.signs 11 0xa931503192309143637253714371321043a775a1a471))).map Grid.toRows)
def box27686_22_gram691_run0 : Option (Grid 12) := box27686_22_gram691_run0Rows.map Grid.ofRows
theorem box27686_22_gram691_run0_eq : (box27686_22_gram690_left.bind (run row27686Orientation.signs 11 0xa931503192309143637253714371321043a775a1a471)) = box27686_22_gram691_run0 := by decide +kernel

theorem box27686_22_gram691_run : box27686_22_gram690_left.bind (run row27686Orientation.signs 11 0xa931503192309143637253714371321043a775a1a471) = box27686_22_gram691_run0 :=
  box27686_22_gram691_run0_eq

def box27686_22_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram691_run0 0 0 1 10 (131704360010601) false).map Grid.toRows)
def box27686_22_gram691_left : Option (Grid 12) := box27686_22_gram691_leftRows.map Grid.ofRows
theorem box27686_22_gram691_left_eq : splitChild? row27686Orientation.signs box27686_22_gram691_run0 0 0 1 10 (131704360010601) false = box27686_22_gram691_left := by decide +kernel

def box27686_22_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram691_run0 0 0 1 10 (131704360010601) true).map Grid.toRows)
def box27686_22_gram691_right : Option (Grid 12) := box27686_22_gram691_rightRows.map Grid.ofRows
theorem box27686_22_gram691_right_eq : splitChild? row27686Orientation.signs box27686_22_gram691_run0 0 0 1 10 (131704360010601) true = box27686_22_gram691_right := by decide +kernel

def box27686_22_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram691_right.bind (run row27686Orientation.signs 6 0x61525371527387a175a1a471))).map Grid.toRows)
def box27686_22_gram711_run0 : Option (Grid 12) := box27686_22_gram711_run0Rows.map Grid.ofRows
theorem box27686_22_gram711_run0_eq : (box27686_22_gram691_right.bind (run row27686Orientation.signs 6 0x61525371527387a175a1a471)) = box27686_22_gram711_run0 := by decide +kernel

theorem box27686_22_gram711_run : box27686_22_gram691_right.bind (run row27686Orientation.signs 6 0x61525371527387a175a1a471) = box27686_22_gram711_run0 :=
  box27686_22_gram711_run0_eq

def box27686_22_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram711_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
def box27686_22_gram711_left : Option (Grid 12) := box27686_22_gram711_leftRows.map Grid.ofRows
theorem box27686_22_gram711_left_eq : splitChild? row27686Orientation.signs box27686_22_gram711_run0 0 0 3 7 (6571999275863) false = box27686_22_gram711_left := by decide +kernel

def box27686_22_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram711_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
def box27686_22_gram711_right : Option (Grid 12) := box27686_22_gram711_rightRows.map Grid.ofRows
theorem box27686_22_gram711_right_eq : splitChild? row27686Orientation.signs box27686_22_gram711_run0 0 0 3 7 (6571999275863) true = box27686_22_gram711_right := by decide +kernel

theorem box27686_22_gram734_run : box27686_22_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram0_right

def box27686_22_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_right 0 0 3 7 (113229621107121) false).map Grid.toRows)
def box27686_22_gram734_left : Option (Grid 12) := box27686_22_gram734_leftRows.map Grid.ofRows
theorem box27686_22_gram734_left_eq : splitChild? row27686Orientation.signs box27686_22_gram0_right 0 0 3 7 (113229621107121) false = box27686_22_gram734_left := by decide +kernel

def box27686_22_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram0_right 0 0 3 7 (113229621107121) true).map Grid.toRows)
def box27686_22_gram734_right : Option (Grid 12) := box27686_22_gram734_rightRows.map Grid.ofRows
theorem box27686_22_gram734_right_eq : splitChild? row27686Orientation.signs box27686_22_gram0_right 0 0 3 7 (113229621107121) true = box27686_22_gram734_right := by decide +kernel

theorem box27686_22_gram735_run : box27686_22_gram734_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram734_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram734_left

def box27686_22_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram734_left 0 0 1 7 (-116766183236669) false).map Grid.toRows)
def box27686_22_gram735_left : Option (Grid 12) := box27686_22_gram735_leftRows.map Grid.ofRows
theorem box27686_22_gram735_left_eq : splitChild? row27686Orientation.signs box27686_22_gram734_left 0 0 1 7 (-116766183236669) false = box27686_22_gram735_left := by decide +kernel

def box27686_22_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram734_left 0 0 1 7 (-116766183236669) true).map Grid.toRows)
def box27686_22_gram735_right : Option (Grid 12) := box27686_22_gram735_rightRows.map Grid.ofRows
theorem box27686_22_gram735_right_eq : splitChild? row27686Orientation.signs box27686_22_gram734_left 0 0 1 7 (-116766183236669) true = box27686_22_gram735_right := by decide +kernel

def box27686_22_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram735_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130917432717531))).map Grid.toRows)
def box27686_22_gram736_run0 : Option (Grid 12) := box27686_22_gram736_run0Rows.map Grid.ofRows
theorem box27686_22_gram736_run0_eq : (box27686_22_gram735_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130917432717531)) = box27686_22_gram736_run0 := by decide +kernel

theorem box27686_22_gram736_run : box27686_22_gram735_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130917432717531) = box27686_22_gram736_run0 :=
  box27686_22_gram736_run0_eq

def box27686_22_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_run0 0 0 1 10 (116766183236669) false).map Grid.toRows)
def box27686_22_gram736_left : Option (Grid 12) := box27686_22_gram736_leftRows.map Grid.ofRows
theorem box27686_22_gram736_left_eq : splitChild? row27686Orientation.signs box27686_22_gram736_run0 0 0 1 10 (116766183236669) false = box27686_22_gram736_left := by decide +kernel

def box27686_22_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_run0 0 0 1 10 (116766183236669) true).map Grid.toRows)
def box27686_22_gram736_right : Option (Grid 12) := box27686_22_gram736_rightRows.map Grid.ofRows
theorem box27686_22_gram736_right_eq : splitChild? row27686Orientation.signs box27686_22_gram736_run0 0 0 1 10 (116766183236669) true = box27686_22_gram736_right := by decide +kernel

theorem box27686_22_gram799_run : box27686_22_gram735_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram735_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram735_right

def box27686_22_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram735_right 0 0 1 10 (116766183236669) false).map Grid.toRows)
def box27686_22_gram799_left : Option (Grid 12) := box27686_22_gram799_leftRows.map Grid.ofRows
theorem box27686_22_gram799_left_eq : splitChild? row27686Orientation.signs box27686_22_gram735_right 0 0 1 10 (116766183236669) false = box27686_22_gram799_left := by decide +kernel

def box27686_22_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram735_right 0 0 1 10 (116766183236669) true).map Grid.toRows)
def box27686_22_gram799_right : Option (Grid 12) := box27686_22_gram799_rightRows.map Grid.ofRows
theorem box27686_22_gram799_right_eq : splitChild? row27686Orientation.signs box27686_22_gram735_right 0 0 1 10 (116766183236669) true = box27686_22_gram799_right := by decide +kernel

theorem box27686_22_gram800_run : box27686_22_gram799_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram799_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram799_left

def box27686_22_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram799_left 0 0 3 7 (65826233626562) false).map Grid.toRows)
def box27686_22_gram800_left : Option (Grid 12) := box27686_22_gram800_leftRows.map Grid.ofRows
theorem box27686_22_gram800_left_eq : splitChild? row27686Orientation.signs box27686_22_gram799_left 0 0 3 7 (65826233626562) false = box27686_22_gram800_left := by decide +kernel

def box27686_22_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram799_left 0 0 3 7 (65826233626562) true).map Grid.toRows)
def box27686_22_gram800_right : Option (Grid 12) := box27686_22_gram800_rightRows.map Grid.ofRows
theorem box27686_22_gram800_right_eq : splitChild? row27686Orientation.signs box27686_22_gram799_left 0 0 3 7 (65826233626562) true = box27686_22_gram800_right := by decide +kernel

theorem box27686_22_gram801_run : box27686_22_gram800_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram800_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram800_left

def box27686_22_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram800_left 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram801_left : Option (Grid 12) := box27686_22_gram801_leftRows.map Grid.ofRows
theorem box27686_22_gram801_left_eq : splitChild? row27686Orientation.signs box27686_22_gram800_left 0 0 1 7 (-71131076820884) false = box27686_22_gram801_left := by decide +kernel

def box27686_22_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram800_left 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram801_right : Option (Grid 12) := box27686_22_gram801_rightRows.map Grid.ofRows
theorem box27686_22_gram801_right_eq : splitChild? row27686Orientation.signs box27686_22_gram800_left 0 0 1 7 (-71131076820884) true = box27686_22_gram801_right := by decide +kernel

theorem box27686_22_gram871_run : box27686_22_gram801_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram801_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram801_right

def box27686_22_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram801_right 0 0 1 10 (71131076820883) false).map Grid.toRows)
def box27686_22_gram871_left : Option (Grid 12) := box27686_22_gram871_leftRows.map Grid.ofRows
theorem box27686_22_gram871_left_eq : splitChild? row27686Orientation.signs box27686_22_gram801_right 0 0 1 10 (71131076820883) false = box27686_22_gram871_left := by decide +kernel

def box27686_22_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram801_right 0 0 1 10 (71131076820883) true).map Grid.toRows)
def box27686_22_gram871_right : Option (Grid 12) := box27686_22_gram871_rightRows.map Grid.ofRows
theorem box27686_22_gram871_right_eq : splitChild? row27686Orientation.signs box27686_22_gram801_right 0 0 1 10 (71131076820883) true = box27686_22_gram871_right := by decide +kernel

theorem box27686_22_gram872_run : box27686_22_gram871_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram871_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram871_left

def box27686_22_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram871_left 0 0 3 7 (42124539886282) false).map Grid.toRows)
def box27686_22_gram872_left : Option (Grid 12) := box27686_22_gram872_leftRows.map Grid.ofRows
theorem box27686_22_gram872_left_eq : splitChild? row27686Orientation.signs box27686_22_gram871_left 0 0 3 7 (42124539886282) false = box27686_22_gram872_left := by decide +kernel

def box27686_22_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram871_left 0 0 3 7 (42124539886282) true).map Grid.toRows)
def box27686_22_gram872_right : Option (Grid 12) := box27686_22_gram872_rightRows.map Grid.ofRows
theorem box27686_22_gram872_right_eq : splitChild? row27686Orientation.signs box27686_22_gram871_left 0 0 3 7 (42124539886282) true = box27686_22_gram872_right := by decide +kernel

theorem box27686_22_gram905_run : box27686_22_gram871_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram871_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram871_right

def box27686_22_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram871_right 0 0 3 7 (42124539886282) false).map Grid.toRows)
def box27686_22_gram905_left : Option (Grid 12) := box27686_22_gram905_leftRows.map Grid.ofRows
theorem box27686_22_gram905_left_eq : splitChild? row27686Orientation.signs box27686_22_gram871_right 0 0 3 7 (42124539886282) false = box27686_22_gram905_left := by decide +kernel

def box27686_22_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram871_right 0 0 3 7 (42124539886282) true).map Grid.toRows)
def box27686_22_gram905_right : Option (Grid 12) := box27686_22_gram905_rightRows.map Grid.ofRows
theorem box27686_22_gram905_right_eq : splitChild? row27686Orientation.signs box27686_22_gram871_right 0 0 3 7 (42124539886282) true = box27686_22_gram905_right := by decide +kernel

def box27686_22_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram905_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_22_gram906_run0 : Option (Grid 12) := box27686_22_gram906_run0Rows.map Grid.ofRows
theorem box27686_22_gram906_run0_eq : (box27686_22_gram905_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_22_gram906_run0 := by decide +kernel

theorem box27686_22_gram906_run : box27686_22_gram905_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_22_gram906_run0 :=
  box27686_22_gram906_run0_eq

def box27686_22_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram906_run0 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram906_left : Option (Grid 12) := box27686_22_gram906_leftRows.map Grid.ofRows
theorem box27686_22_gram906_left_eq : splitChild? row27686Orientation.signs box27686_22_gram906_run0 0 0 1 7 (-48313523612991) false = box27686_22_gram906_left := by decide +kernel

def box27686_22_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram906_run0 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram906_right : Option (Grid 12) := box27686_22_gram906_rightRows.map Grid.ofRows
theorem box27686_22_gram906_right_eq : splitChild? row27686Orientation.signs box27686_22_gram906_run0 0 0 1 7 (-48313523612991) true = box27686_22_gram906_right := by decide +kernel

def box27686_22_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram906_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
def box27686_22_gram907_run0 : Option (Grid 12) := box27686_22_gram907_run0Rows.map Grid.ofRows
theorem box27686_22_gram907_run0_eq : (box27686_22_gram906_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_22_gram907_run0 := by decide +kernel

theorem box27686_22_gram907_run : box27686_22_gram906_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_22_gram907_run0 :=
  box27686_22_gram907_run0_eq

def box27686_22_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram907_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram907_left : Option (Grid 12) := box27686_22_gram907_leftRows.map Grid.ofRows
theorem box27686_22_gram907_left_eq : splitChild? row27686Orientation.signs box27686_22_gram907_run0 0 0 1 10 (93948630028776) false = box27686_22_gram907_left := by decide +kernel

def box27686_22_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram907_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram907_right : Option (Grid 12) := box27686_22_gram907_rightRows.map Grid.ofRows
theorem box27686_22_gram907_right_eq : splitChild? row27686Orientation.signs box27686_22_gram907_run0 0 0 1 10 (93948630028776) true = box27686_22_gram907_right := by decide +kernel

theorem box27686_22_gram939_run : box27686_22_gram905_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram905_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram905_right

def box27686_22_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram905_right 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram939_left : Option (Grid 12) := box27686_22_gram939_leftRows.map Grid.ofRows
theorem box27686_22_gram939_left_eq : splitChild? row27686Orientation.signs box27686_22_gram905_right 0 0 1 7 (-48313523612991) false = box27686_22_gram939_left := by decide +kernel

def box27686_22_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram905_right 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram939_right : Option (Grid 12) := box27686_22_gram939_rightRows.map Grid.ofRows
theorem box27686_22_gram939_right_eq : splitChild? row27686Orientation.signs box27686_22_gram905_right 0 0 1 7 (-48313523612991) true = box27686_22_gram939_right := by decide +kernel

theorem box27686_22_gram940_run : box27686_22_gram939_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram939_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram939_left

def box27686_22_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram939_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram940_left : Option (Grid 12) := box27686_22_gram940_leftRows.map Grid.ofRows
theorem box27686_22_gram940_left_eq : splitChild? row27686Orientation.signs box27686_22_gram939_left 0 0 1 10 (93948630028776) false = box27686_22_gram940_left := by decide +kernel

def box27686_22_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram939_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram940_right : Option (Grid 12) := box27686_22_gram940_rightRows.map Grid.ofRows
theorem box27686_22_gram940_right_eq : splitChild? row27686Orientation.signs box27686_22_gram939_left 0 0 1 10 (93948630028776) true = box27686_22_gram940_right := by decide +kernel

def box27686_22_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram939_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_22_gram959_run0 : Option (Grid 12) := box27686_22_gram959_run0Rows.map Grid.ofRows
theorem box27686_22_gram959_run0_eq : (box27686_22_gram939_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_22_gram959_run0 := by decide +kernel

theorem box27686_22_gram959_run : box27686_22_gram939_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_22_gram959_run0 :=
  box27686_22_gram959_run0_eq

def box27686_22_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram959_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram959_left : Option (Grid 12) := box27686_22_gram959_leftRows.map Grid.ofRows
theorem box27686_22_gram959_left_eq : splitChild? row27686Orientation.signs box27686_22_gram959_run0 0 0 1 10 (93948630028776) false = box27686_22_gram959_left := by decide +kernel

def box27686_22_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram959_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram959_right : Option (Grid 12) := box27686_22_gram959_rightRows.map Grid.ofRows
theorem box27686_22_gram959_right_eq : splitChild? row27686Orientation.signs box27686_22_gram959_run0 0 0 1 10 (93948630028776) true = box27686_22_gram959_right := by decide +kernel

theorem box27686_22_gram988_run : box27686_22_gram800_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram800_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram800_right

def box27686_22_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram800_right 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram988_left : Option (Grid 12) := box27686_22_gram988_leftRows.map Grid.ofRows
theorem box27686_22_gram988_left_eq : splitChild? row27686Orientation.signs box27686_22_gram800_right 0 0 1 7 (-71131076820884) false = box27686_22_gram988_left := by decide +kernel

def box27686_22_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram800_right 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram988_right : Option (Grid 12) := box27686_22_gram988_rightRows.map Grid.ofRows
theorem box27686_22_gram988_right_eq : splitChild? row27686Orientation.signs box27686_22_gram800_right 0 0 1 7 (-71131076820884) true = box27686_22_gram988_right := by decide +kernel

def box27686_22_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram988_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_22_gram1038_run0 : Option (Grid 12) := box27686_22_gram1038_run0Rows.map Grid.ofRows
theorem box27686_22_gram1038_run0_eq : (box27686_22_gram988_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_22_gram1038_run0 := by decide +kernel

theorem box27686_22_gram1038_run : box27686_22_gram988_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_22_gram1038_run0 :=
  box27686_22_gram1038_run0_eq

def box27686_22_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_run0 0 0 1 10 (71131076820883) false).map Grid.toRows)
def box27686_22_gram1038_left : Option (Grid 12) := box27686_22_gram1038_leftRows.map Grid.ofRows
theorem box27686_22_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_run0 0 0 1 10 (71131076820883) false = box27686_22_gram1038_left := by decide +kernel

def box27686_22_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_run0 0 0 1 10 (71131076820883) true).map Grid.toRows)
def box27686_22_gram1038_right : Option (Grid 12) := box27686_22_gram1038_rightRows.map Grid.ofRows
theorem box27686_22_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_run0 0 0 1 10 (71131076820883) true = box27686_22_gram1038_right := by decide +kernel

theorem box27686_22_gram1039_run : box27686_22_gram1038_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1038_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1038_left

def box27686_22_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_left 0 0 3 7 (89527927366841) false).map Grid.toRows)
def box27686_22_gram1039_left : Option (Grid 12) := box27686_22_gram1039_leftRows.map Grid.ofRows
theorem box27686_22_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_left 0 0 3 7 (89527927366841) false = box27686_22_gram1039_left := by decide +kernel

def box27686_22_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_left 0 0 3 7 (89527927366841) true).map Grid.toRows)
def box27686_22_gram1039_right : Option (Grid 12) := box27686_22_gram1039_rightRows.map Grid.ofRows
theorem box27686_22_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_left 0 0 3 7 (89527927366841) true = box27686_22_gram1039_right := by decide +kernel

theorem box27686_22_gram1040_run : box27686_22_gram1039_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1039_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1039_left

def box27686_22_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1039_left 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1040_left : Option (Grid 12) := box27686_22_gram1040_leftRows.map Grid.ofRows
theorem box27686_22_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1039_left 0 0 1 7 (-48313523612991) false = box27686_22_gram1040_left := by decide +kernel

def box27686_22_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1039_left 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1040_right : Option (Grid 12) := box27686_22_gram1040_rightRows.map Grid.ofRows
theorem box27686_22_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1039_left 0 0 1 7 (-48313523612991) true = box27686_22_gram1040_right := by decide +kernel

theorem box27686_22_gram1042_run : box27686_22_gram1040_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1040_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1040_right

def box27686_22_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1040_right 0 0 1 10 (48313523612990) false).map Grid.toRows)
def box27686_22_gram1042_left : Option (Grid 12) := box27686_22_gram1042_leftRows.map Grid.ofRows
theorem box27686_22_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1040_right 0 0 1 10 (48313523612990) false = box27686_22_gram1042_left := by decide +kernel

def box27686_22_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1040_right 0 0 1 10 (48313523612990) true).map Grid.toRows)
def box27686_22_gram1042_right : Option (Grid 12) := box27686_22_gram1042_rightRows.map Grid.ofRows
theorem box27686_22_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1040_right 0 0 1 10 (48313523612990) true = box27686_22_gram1042_right := by decide +kernel

theorem box27686_22_gram1071_run : box27686_22_gram1039_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1039_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1039_right

def box27686_22_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1039_right 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1071_left : Option (Grid 12) := box27686_22_gram1071_leftRows.map Grid.ofRows
theorem box27686_22_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1039_right 0 0 1 7 (-48313523612991) false = box27686_22_gram1071_left := by decide +kernel

def box27686_22_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1039_right 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1071_right : Option (Grid 12) := box27686_22_gram1071_rightRows.map Grid.ofRows
theorem box27686_22_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1039_right 0 0 1 7 (-48313523612991) true = box27686_22_gram1071_right := by decide +kernel

theorem box27686_22_gram1073_run : box27686_22_gram1071_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1071_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1071_right

def box27686_22_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1071_right 0 0 1 10 (48313523612990) false).map Grid.toRows)
def box27686_22_gram1073_left : Option (Grid 12) := box27686_22_gram1073_leftRows.map Grid.ofRows
theorem box27686_22_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1071_right 0 0 1 10 (48313523612990) false = box27686_22_gram1073_left := by decide +kernel

def box27686_22_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1071_right 0 0 1 10 (48313523612990) true).map Grid.toRows)
def box27686_22_gram1073_right : Option (Grid 12) := box27686_22_gram1073_rightRows.map Grid.ofRows
theorem box27686_22_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1071_right 0 0 1 10 (48313523612990) true = box27686_22_gram1073_right := by decide +kernel

theorem box27686_22_gram1083_run : box27686_22_gram1073_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1073_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1073_right

def box27686_22_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1073_right 0 0 3 7 (101378774236981) false).map Grid.toRows)
def box27686_22_gram1083_left : Option (Grid 12) := box27686_22_gram1083_leftRows.map Grid.ofRows
theorem box27686_22_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1073_right 0 0 3 7 (101378774236981) false = box27686_22_gram1083_left := by decide +kernel

def box27686_22_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1073_right 0 0 3 7 (101378774236981) true).map Grid.toRows)
def box27686_22_gram1083_right : Option (Grid 12) := box27686_22_gram1083_rightRows.map Grid.ofRows
theorem box27686_22_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1073_right 0 0 3 7 (101378774236981) true = box27686_22_gram1083_right := by decide +kernel

theorem box27686_22_gram1108_run : box27686_22_gram1038_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1038_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1038_right

def box27686_22_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_right 0 0 3 7 (89527927366841) false).map Grid.toRows)
def box27686_22_gram1108_left : Option (Grid 12) := box27686_22_gram1108_leftRows.map Grid.ofRows
theorem box27686_22_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_right 0 0 3 7 (89527927366841) false = box27686_22_gram1108_left := by decide +kernel

def box27686_22_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1038_right 0 0 3 7 (89527927366841) true).map Grid.toRows)
def box27686_22_gram1108_right : Option (Grid 12) := box27686_22_gram1108_rightRows.map Grid.ofRows
theorem box27686_22_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1038_right 0 0 3 7 (89527927366841) true = box27686_22_gram1108_right := by decide +kernel

theorem box27686_22_gram1109_run : box27686_22_gram1108_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1108_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1108_left

def box27686_22_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1108_left 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1109_left : Option (Grid 12) := box27686_22_gram1109_leftRows.map Grid.ofRows
theorem box27686_22_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1108_left 0 0 1 7 (-48313523612991) false = box27686_22_gram1109_left := by decide +kernel

def box27686_22_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1108_left 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1109_right : Option (Grid 12) := box27686_22_gram1109_rightRows.map Grid.ofRows
theorem box27686_22_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1108_left 0 0 1 7 (-48313523612991) true = box27686_22_gram1109_right := by decide +kernel

theorem box27686_22_gram1125_run : box27686_22_gram1109_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1109_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1109_right

def box27686_22_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1109_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram1125_left : Option (Grid 12) := box27686_22_gram1125_leftRows.map Grid.ofRows
theorem box27686_22_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1109_right 0 0 1 10 (93948630028776) false = box27686_22_gram1125_left := by decide +kernel

def box27686_22_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1109_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram1125_right : Option (Grid 12) := box27686_22_gram1125_rightRows.map Grid.ofRows
theorem box27686_22_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1109_right 0 0 1 10 (93948630028776) true = box27686_22_gram1125_right := by decide +kernel

theorem box27686_22_gram1126_run : box27686_22_gram1125_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1125_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1125_left

def box27686_22_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1125_left 0 0 3 7 (77677080496701) false).map Grid.toRows)
def box27686_22_gram1126_left : Option (Grid 12) := box27686_22_gram1126_leftRows.map Grid.ofRows
theorem box27686_22_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1125_left 0 0 3 7 (77677080496701) false = box27686_22_gram1126_left := by decide +kernel

def box27686_22_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1125_left 0 0 3 7 (77677080496701) true).map Grid.toRows)
def box27686_22_gram1126_right : Option (Grid 12) := box27686_22_gram1126_rightRows.map Grid.ofRows
theorem box27686_22_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1125_left 0 0 3 7 (77677080496701) true = box27686_22_gram1126_right := by decide +kernel

theorem box27686_22_gram1149_run : box27686_22_gram1125_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1125_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1125_right

def box27686_22_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1125_right 0 0 3 7 (77677080496701) false).map Grid.toRows)
def box27686_22_gram1149_left : Option (Grid 12) := box27686_22_gram1149_leftRows.map Grid.ofRows
theorem box27686_22_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1125_right 0 0 3 7 (77677080496701) false = box27686_22_gram1149_left := by decide +kernel

def box27686_22_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1125_right 0 0 3 7 (77677080496701) true).map Grid.toRows)
def box27686_22_gram1149_right : Option (Grid 12) := box27686_22_gram1149_rightRows.map Grid.ofRows
theorem box27686_22_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1125_right 0 0 3 7 (77677080496701) true = box27686_22_gram1149_right := by decide +kernel

theorem box27686_22_gram1182_run : box27686_22_gram1108_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1108_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1108_right

def box27686_22_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1108_right 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1182_left : Option (Grid 12) := box27686_22_gram1182_leftRows.map Grid.ofRows
theorem box27686_22_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1108_right 0 0 1 7 (-48313523612991) false = box27686_22_gram1182_left := by decide +kernel

def box27686_22_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1108_right 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1182_right : Option (Grid 12) := box27686_22_gram1182_rightRows.map Grid.ofRows
theorem box27686_22_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1108_right 0 0 1 7 (-48313523612991) true = box27686_22_gram1182_right := by decide +kernel

theorem box27686_22_gram1204_run : box27686_22_gram1182_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1182_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1182_right

def box27686_22_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1182_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram1204_left : Option (Grid 12) := box27686_22_gram1204_leftRows.map Grid.ofRows
theorem box27686_22_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1182_right 0 0 1 10 (93948630028776) false = box27686_22_gram1204_left := by decide +kernel

def box27686_22_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1182_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram1204_right : Option (Grid 12) := box27686_22_gram1204_rightRows.map Grid.ofRows
theorem box27686_22_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1182_right 0 0 1 10 (93948630028776) true = box27686_22_gram1204_right := by decide +kernel

theorem box27686_22_gram1205_run : box27686_22_gram1204_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1204_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1204_left

def box27686_22_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1204_left 0 0 3 7 (101378774236981) false).map Grid.toRows)
def box27686_22_gram1205_left : Option (Grid 12) := box27686_22_gram1205_leftRows.map Grid.ofRows
theorem box27686_22_gram1205_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1204_left 0 0 3 7 (101378774236981) false = box27686_22_gram1205_left := by decide +kernel

def box27686_22_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1204_left 0 0 3 7 (101378774236981) true).map Grid.toRows)
def box27686_22_gram1205_right : Option (Grid 12) := box27686_22_gram1205_rightRows.map Grid.ofRows
theorem box27686_22_gram1205_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1204_left 0 0 3 7 (101378774236981) true = box27686_22_gram1205_right := by decide +kernel

def box27686_22_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1205_right.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_22_gram1227_run0 : Option (Grid 12) := box27686_22_gram1227_run0Rows.map Grid.ofRows
theorem box27686_22_gram1227_run0_eq : (box27686_22_gram1205_right.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_22_gram1227_run0 := by decide +kernel

theorem box27686_22_gram1227_run : box27686_22_gram1205_right.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_22_gram1227_run0 :=
  box27686_22_gram1227_run0_eq

def box27686_22_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1227_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
def box27686_22_gram1227_left : Option (Grid 12) := box27686_22_gram1227_leftRows.map Grid.ofRows
theorem box27686_22_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1227_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1227_left := by decide +kernel

def box27686_22_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1227_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
def box27686_22_gram1227_right : Option (Grid 12) := box27686_22_gram1227_rightRows.map Grid.ofRows
theorem box27686_22_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1227_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1227_right := by decide +kernel

theorem box27686_22_gram1248_run : box27686_22_gram1204_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1204_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1204_right

def box27686_22_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1204_right 0 0 3 7 (101378774236981) false).map Grid.toRows)
def box27686_22_gram1248_left : Option (Grid 12) := box27686_22_gram1248_leftRows.map Grid.ofRows
theorem box27686_22_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1204_right 0 0 3 7 (101378774236981) false = box27686_22_gram1248_left := by decide +kernel

def box27686_22_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1204_right 0 0 3 7 (101378774236981) true).map Grid.toRows)
def box27686_22_gram1248_right : Option (Grid 12) := box27686_22_gram1248_rightRows.map Grid.ofRows
theorem box27686_22_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1204_right 0 0 3 7 (101378774236981) true = box27686_22_gram1248_right := by decide +kernel

def box27686_22_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1248_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_22_gram1249_run0 : Option (Grid 12) := box27686_22_gram1249_run0Rows.map Grid.ofRows
theorem box27686_22_gram1249_run0_eq : (box27686_22_gram1248_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_22_gram1249_run0 := by decide +kernel

theorem box27686_22_gram1249_run : box27686_22_gram1248_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_22_gram1249_run0 :=
  box27686_22_gram1249_run0_eq

def box27686_22_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1249_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
def box27686_22_gram1249_left : Option (Grid 12) := box27686_22_gram1249_leftRows.map Grid.ofRows
theorem box27686_22_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1249_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1249_left := by decide +kernel

def box27686_22_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1249_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
def box27686_22_gram1249_right : Option (Grid 12) := box27686_22_gram1249_rightRows.map Grid.ofRows
theorem box27686_22_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1249_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1249_right := by decide +kernel

theorem box27686_22_gram1301_run : box27686_22_gram799_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram799_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram799_right

def box27686_22_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram799_right 0 0 3 7 (65826233626562) false).map Grid.toRows)
def box27686_22_gram1301_left : Option (Grid 12) := box27686_22_gram1301_leftRows.map Grid.ofRows
theorem box27686_22_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_22_gram799_right 0 0 3 7 (65826233626562) false = box27686_22_gram1301_left := by decide +kernel

def box27686_22_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram799_right 0 0 3 7 (65826233626562) true).map Grid.toRows)
def box27686_22_gram1301_right : Option (Grid 12) := box27686_22_gram1301_rightRows.map Grid.ofRows
theorem box27686_22_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_22_gram799_right 0 0 3 7 (65826233626562) true = box27686_22_gram1301_right := by decide +kernel

theorem box27686_22_gram1302_run : box27686_22_gram1301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1301_left

def box27686_22_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1301_left 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram1302_left : Option (Grid 12) := box27686_22_gram1302_leftRows.map Grid.ofRows
theorem box27686_22_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1301_left 0 0 1 7 (-71131076820884) false = box27686_22_gram1302_left := by decide +kernel

def box27686_22_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1301_left 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram1302_right : Option (Grid 12) := box27686_22_gram1302_rightRows.map Grid.ofRows
theorem box27686_22_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1301_left 0 0 1 7 (-71131076820884) true = box27686_22_gram1302_right := by decide +kernel

theorem box27686_22_gram1303_run : box27686_22_gram1302_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1302_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1302_left

def box27686_22_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1302_left 0 0 1 10 (162401289652454) false).map Grid.toRows)
def box27686_22_gram1303_left : Option (Grid 12) := box27686_22_gram1303_leftRows.map Grid.ofRows
theorem box27686_22_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1302_left 0 0 1 10 (162401289652454) false = box27686_22_gram1303_left := by decide +kernel

def box27686_22_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1302_left 0 0 1 10 (162401289652454) true).map Grid.toRows)
def box27686_22_gram1303_right : Option (Grid 12) := box27686_22_gram1303_rightRows.map Grid.ofRows
theorem box27686_22_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1302_left 0 0 1 10 (162401289652454) true = box27686_22_gram1303_right := by decide +kernel

def box27686_22_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1303_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_22_gram1304_run0 : Option (Grid 12) := box27686_22_gram1304_run0Rows.map Grid.ofRows
theorem box27686_22_gram1304_run0_eq : (box27686_22_gram1303_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1304_run0 := by decide +kernel

theorem box27686_22_gram1304_run : box27686_22_gram1303_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1304_run0 :=
  box27686_22_gram1304_run0_eq

def box27686_22_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_run0 0 0 3 7 (42124539886282) false).map Grid.toRows)
def box27686_22_gram1304_left : Option (Grid 12) := box27686_22_gram1304_leftRows.map Grid.ofRows
theorem box27686_22_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_run0 0 0 3 7 (42124539886282) false = box27686_22_gram1304_left := by decide +kernel

def box27686_22_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_run0 0 0 3 7 (42124539886282) true).map Grid.toRows)
def box27686_22_gram1304_right : Option (Grid 12) := box27686_22_gram1304_rightRows.map Grid.ofRows
theorem box27686_22_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_run0 0 0 3 7 (42124539886282) true = box27686_22_gram1304_right := by decide +kernel

theorem box27686_22_gram1305_run : box27686_22_gram1304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1304_left

def box27686_22_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram1305_left : Option (Grid 12) := box27686_22_gram1305_leftRows.map Grid.ofRows
theorem box27686_22_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_left 0 0 1 7 (-93948630028777) false = box27686_22_gram1305_left := by decide +kernel

def box27686_22_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram1305_right : Option (Grid 12) := box27686_22_gram1305_rightRows.map Grid.ofRows
theorem box27686_22_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_left 0 0 1 7 (-93948630028777) true = box27686_22_gram1305_right := by decide +kernel

def box27686_22_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1305_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_22_gram1337_run0 : Option (Grid 12) := box27686_22_gram1337_run0Rows.map Grid.ofRows
theorem box27686_22_gram1337_run0_eq : (box27686_22_gram1305_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031)) = box27686_22_gram1337_run0 := by decide +kernel

theorem box27686_22_gram1337_run : box27686_22_gram1305_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031) = box27686_22_gram1337_run0 :=
  box27686_22_gram1337_run0_eq

def box27686_22_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1337_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1337_left : Option (Grid 12) := box27686_22_gram1337_leftRows.map Grid.ofRows
theorem box27686_22_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1337_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1337_left := by decide +kernel

def box27686_22_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1337_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1337_right : Option (Grid 12) := box27686_22_gram1337_rightRows.map Grid.ofRows
theorem box27686_22_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1337_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1337_right := by decide +kernel

def box27686_22_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1337_right.bind (run row27686Orientation.signs 4 0xa34187a175a1a471))).map Grid.toRows)
def box27686_22_gram1359_run0 : Option (Grid 12) := box27686_22_gram1359_run0Rows.map Grid.ofRows
theorem box27686_22_gram1359_run0_eq : (box27686_22_gram1337_right.bind (run row27686Orientation.signs 4 0xa34187a175a1a471)) = box27686_22_gram1359_run0 := by decide +kernel

theorem box27686_22_gram1359_run : box27686_22_gram1337_right.bind (run row27686Orientation.signs 4 0xa34187a175a1a471) = box27686_22_gram1359_run0 :=
  box27686_22_gram1359_run0_eq

def box27686_22_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1359_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
def box27686_22_gram1359_left : Option (Grid 12) := box27686_22_gram1359_leftRows.map Grid.ofRows
theorem box27686_22_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1359_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1359_left := by decide +kernel

def box27686_22_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1359_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
def box27686_22_gram1359_right : Option (Grid 12) := box27686_22_gram1359_rightRows.map Grid.ofRows
theorem box27686_22_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1359_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1359_right := by decide +kernel

theorem box27686_22_gram1386_run : box27686_22_gram1304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1304_right

def box27686_22_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram1386_left : Option (Grid 12) := box27686_22_gram1386_leftRows.map Grid.ofRows
theorem box27686_22_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_right 0 0 1 7 (-93948630028777) false = box27686_22_gram1386_left := by decide +kernel

def box27686_22_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1304_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram1386_right : Option (Grid 12) := box27686_22_gram1386_rightRows.map Grid.ofRows
theorem box27686_22_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1304_right 0 0 1 7 (-93948630028777) true = box27686_22_gram1386_right := by decide +kernel

def box27686_22_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1386_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_22_gram1406_run0 : Option (Grid 12) := box27686_22_gram1406_run0Rows.map Grid.ofRows
theorem box27686_22_gram1406_run0_eq : (box27686_22_gram1386_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_22_gram1406_run0 := by decide +kernel

theorem box27686_22_gram1406_run : box27686_22_gram1386_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_22_gram1406_run0 :=
  box27686_22_gram1406_run0_eq

def box27686_22_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1406_left : Option (Grid 12) := box27686_22_gram1406_leftRows.map Grid.ofRows
theorem box27686_22_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1406_left := by decide +kernel

def box27686_22_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1406_right : Option (Grid 12) := box27686_22_gram1406_rightRows.map Grid.ofRows
theorem box27686_22_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1406_right := by decide +kernel

theorem box27686_22_gram1426_run : box27686_22_gram1406_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1406_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1406_right

def box27686_22_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_right 0 0 3 7 (53975386756422) false).map Grid.toRows)
def box27686_22_gram1426_left : Option (Grid 12) := box27686_22_gram1426_leftRows.map Grid.ofRows
theorem box27686_22_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_right 0 0 3 7 (53975386756422) false = box27686_22_gram1426_left := by decide +kernel

def box27686_22_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_right 0 0 3 7 (53975386756422) true).map Grid.toRows)
def box27686_22_gram1426_right : Option (Grid 12) := box27686_22_gram1426_rightRows.map Grid.ofRows
theorem box27686_22_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_right 0 0 3 7 (53975386756422) true = box27686_22_gram1426_right := by decide +kernel

def box27686_22_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1303_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_22_gram1453_run0 : Option (Grid 12) := box27686_22_gram1453_run0Rows.map Grid.ofRows
theorem box27686_22_gram1453_run0_eq : (box27686_22_gram1303_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_22_gram1453_run0 := by decide +kernel

theorem box27686_22_gram1453_run : box27686_22_gram1303_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_22_gram1453_run0 :=
  box27686_22_gram1453_run0_eq

def box27686_22_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1453_run0 0 0 3 7 (42124539886282) false).map Grid.toRows)
def box27686_22_gram1453_left : Option (Grid 12) := box27686_22_gram1453_leftRows.map Grid.ofRows
theorem box27686_22_gram1453_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1453_run0 0 0 3 7 (42124539886282) false = box27686_22_gram1453_left := by decide +kernel

def box27686_22_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1453_run0 0 0 3 7 (42124539886282) true).map Grid.toRows)
def box27686_22_gram1453_right : Option (Grid 12) := box27686_22_gram1453_rightRows.map Grid.ofRows
theorem box27686_22_gram1453_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1453_run0 0 0 3 7 (42124539886282) true = box27686_22_gram1453_right := by decide +kernel

def box27686_22_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1453_right.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_22_gram1473_run0 : Option (Grid 12) := box27686_22_gram1473_run0Rows.map Grid.ofRows
theorem box27686_22_gram1473_run0_eq : (box27686_22_gram1453_right.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_22_gram1473_run0 := by decide +kernel

theorem box27686_22_gram1473_run : box27686_22_gram1453_right.bind (run row27686Orientation.signs 1 0x75a3) = box27686_22_gram1473_run0 :=
  box27686_22_gram1473_run0_eq

def box27686_22_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1473_run0 0 0 1 10 (185218842860347) false).map Grid.toRows)
def box27686_22_gram1473_left : Option (Grid 12) := box27686_22_gram1473_leftRows.map Grid.ofRows
theorem box27686_22_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1473_run0 0 0 1 10 (185218842860347) false = box27686_22_gram1473_left := by decide +kernel

def box27686_22_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1473_run0 0 0 1 10 (185218842860347) true).map Grid.toRows)
def box27686_22_gram1473_right : Option (Grid 12) := box27686_22_gram1473_rightRows.map Grid.ofRows
theorem box27686_22_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1473_run0 0 0 1 10 (185218842860347) true = box27686_22_gram1473_right := by decide +kernel

theorem box27686_22_gram1474_run : box27686_22_gram1473_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1473_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1473_left

def box27686_22_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1473_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram1474_left : Option (Grid 12) := box27686_22_gram1474_leftRows.map Grid.ofRows
theorem box27686_22_gram1474_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1473_left 0 0 1 7 (-93948630028777) false = box27686_22_gram1474_left := by decide +kernel

def box27686_22_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1473_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram1474_right : Option (Grid 12) := box27686_22_gram1474_rightRows.map Grid.ofRows
theorem box27686_22_gram1474_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1473_left 0 0 1 7 (-93948630028777) true = box27686_22_gram1474_right := by decide +kernel

theorem box27686_22_gram1494_run : box27686_22_gram1302_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1302_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1302_right

def box27686_22_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1302_right 0 0 1 10 (161375391995396) false).map Grid.toRows)
def box27686_22_gram1494_left : Option (Grid 12) := box27686_22_gram1494_leftRows.map Grid.ofRows
theorem box27686_22_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1302_right 0 0 1 10 (161375391995396) false = box27686_22_gram1494_left := by decide +kernel

def box27686_22_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1302_right 0 0 1 10 (161375391995396) true).map Grid.toRows)
def box27686_22_gram1494_right : Option (Grid 12) := box27686_22_gram1494_rightRows.map Grid.ofRows
theorem box27686_22_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1302_right 0 0 1 10 (161375391995396) true = box27686_22_gram1494_right := by decide +kernel

theorem box27686_22_gram1495_run : box27686_22_gram1494_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1494_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1494_left

def box27686_22_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1494_left 0 0 3 7 (42124539886282) false).map Grid.toRows)
def box27686_22_gram1495_left : Option (Grid 12) := box27686_22_gram1495_leftRows.map Grid.ofRows
theorem box27686_22_gram1495_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1494_left 0 0 3 7 (42124539886282) false = box27686_22_gram1495_left := by decide +kernel

def box27686_22_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1494_left 0 0 3 7 (42124539886282) true).map Grid.toRows)
def box27686_22_gram1495_right : Option (Grid 12) := box27686_22_gram1495_rightRows.map Grid.ofRows
theorem box27686_22_gram1495_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1494_left 0 0 3 7 (42124539886282) true = box27686_22_gram1495_right := by decide +kernel

def box27686_22_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1495_left.bind (run row27686Orientation.signs 4 0x3270703270313270))).map Grid.toRows)
def box27686_22_gram1496_run0 : Option (Grid 12) := box27686_22_gram1496_run0Rows.map Grid.ofRows
theorem box27686_22_gram1496_run0_eq : (box27686_22_gram1495_left.bind (run row27686Orientation.signs 4 0x3270703270313270)) = box27686_22_gram1496_run0 := by decide +kernel

theorem box27686_22_gram1496_run : box27686_22_gram1495_left.bind (run row27686Orientation.signs 4 0x3270703270313270) = box27686_22_gram1496_run0 :=
  box27686_22_gram1496_run0_eq

def box27686_22_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1496_run0 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1496_left : Option (Grid 12) := box27686_22_gram1496_leftRows.map Grid.ofRows
theorem box27686_22_gram1496_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1496_run0 0 0 1 7 (-48313523612991) false = box27686_22_gram1496_left := by decide +kernel

def box27686_22_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1496_run0 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1496_right : Option (Grid 12) := box27686_22_gram1496_rightRows.map Grid.ofRows
theorem box27686_22_gram1496_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1496_run0 0 0 1 7 (-48313523612991) true = box27686_22_gram1496_right := by decide +kernel

def box27686_22_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1496_left.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_22_gram1497_run0 : Option (Grid 12) := box27686_22_gram1497_run0Rows.map Grid.ofRows
theorem box27686_22_gram1497_run0_eq : (box27686_22_gram1496_left.bind (run row27686Orientation.signs 1 0xa371)) = box27686_22_gram1497_run0 := by decide +kernel

theorem box27686_22_gram1497_run : box27686_22_gram1496_left.bind (run row27686Orientation.signs 1 0xa371) = box27686_22_gram1497_run0 :=
  box27686_22_gram1497_run0_eq

def box27686_22_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1497_run0 0 0 1 10 (139070787616032) false).map Grid.toRows)
def box27686_22_gram1497_left : Option (Grid 12) := box27686_22_gram1497_leftRows.map Grid.ofRows
theorem box27686_22_gram1497_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1497_run0 0 0 1 10 (139070787616032) false = box27686_22_gram1497_left := by decide +kernel

def box27686_22_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1497_run0 0 0 1 10 (139070787616032) true).map Grid.toRows)
def box27686_22_gram1497_right : Option (Grid 12) := box27686_22_gram1497_rightRows.map Grid.ofRows
theorem box27686_22_gram1497_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1497_run0 0 0 1 10 (139070787616032) true = box27686_22_gram1497_right := by decide +kernel

def box27686_22_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1497_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_22_gram1498_run0 : Option (Grid 12) := box27686_22_gram1498_run0Rows.map Grid.ofRows
theorem box27686_22_gram1498_run0_eq : (box27686_22_gram1497_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_22_gram1498_run0 := by decide +kernel

theorem box27686_22_gram1498_run : box27686_22_gram1497_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_22_gram1498_run0 :=
  box27686_22_gram1498_run0_eq

def box27686_22_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1498_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
def box27686_22_gram1498_left : Option (Grid 12) := box27686_22_gram1498_leftRows.map Grid.ofRows
theorem box27686_22_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1498_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1498_left := by decide +kernel

def box27686_22_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1498_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
def box27686_22_gram1498_right : Option (Grid 12) := box27686_22_gram1498_rightRows.map Grid.ofRows
theorem box27686_22_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1498_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1498_right := by decide +kernel

def box27686_22_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1497_right.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217392302130321021732130321021733210217375a1a471a9312130))).map Grid.toRows)
def box27686_22_gram1521_run0 : Option (Grid 12) := box27686_22_gram1521_run0Rows.map Grid.ofRows
theorem box27686_22_gram1521_run0_eq : (box27686_22_gram1497_right.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217392302130321021732130321021733210217375a1a471a9312130)) = box27686_22_gram1521_run0 := by decide +kernel

def box27686_22_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1521_run0.bind (run row27686Orientation.signs 6 0x217321303210217321303210))).map Grid.toRows)
def box27686_22_gram1521_run32 : Option (Grid 12) := box27686_22_gram1521_run32Rows.map Grid.ofRows
theorem box27686_22_gram1521_run32_eq : (box27686_22_gram1521_run0.bind (run row27686Orientation.signs 6 0x217321303210217321303210)) = box27686_22_gram1521_run32 := by decide +kernel

theorem box27686_22_gram1521_run : box27686_22_gram1497_right.bind (run row27686Orientation.signs 38 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217392302130321021732130321021733210217375a1a471a9312130) = box27686_22_gram1521_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217392302130321021732130321021733210217375a1a471a9312130 box27686_22_gram1521_run0_eq (box27686_22_gram1521_run32_eq)

def box27686_22_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1521_run32 0 0 3 7 (30273693016142) false).map Grid.toRows)
def box27686_22_gram1521_left : Option (Grid 12) := box27686_22_gram1521_leftRows.map Grid.ofRows
theorem box27686_22_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1521_run32 0 0 3 7 (30273693016142) false = box27686_22_gram1521_left := by decide +kernel

def box27686_22_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1521_run32 0 0 3 7 (30273693016142) true).map Grid.toRows)
def box27686_22_gram1521_right : Option (Grid 12) := box27686_22_gram1521_rightRows.map Grid.ofRows
theorem box27686_22_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1521_run32 0 0 3 7 (30273693016142) true = box27686_22_gram1521_right := by decide +kernel

def box27686_22_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1496_right.bind (run row27686Orientation.signs 22 0x5273a653635232102130321052732173637253712130321075a321735371923021303210217375a1a3712130))).map Grid.toRows)
def box27686_22_gram1544_run0 : Option (Grid 12) := box27686_22_gram1544_run0Rows.map Grid.ofRows
theorem box27686_22_gram1544_run0_eq : (box27686_22_gram1496_right.bind (run row27686Orientation.signs 22 0x5273a653635232102130321052732173637253712130321075a321735371923021303210217375a1a3712130)) = box27686_22_gram1544_run0 := by decide +kernel

theorem box27686_22_gram1544_run : box27686_22_gram1496_right.bind (run row27686Orientation.signs 22 0x5273a653635232102130321052732173637253712130321075a321735371923021303210217375a1a3712130) = box27686_22_gram1544_run0 :=
  box27686_22_gram1544_run0_eq

def box27686_22_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1544_run0 0 0 1 10 (139070787616032) false).map Grid.toRows)
def box27686_22_gram1544_left : Option (Grid 12) := box27686_22_gram1544_leftRows.map Grid.ofRows
theorem box27686_22_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1544_run0 0 0 1 10 (139070787616032) false = box27686_22_gram1544_left := by decide +kernel

def box27686_22_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1544_run0 0 0 1 10 (139070787616032) true).map Grid.toRows)
def box27686_22_gram1544_right : Option (Grid 12) := box27686_22_gram1544_rightRows.map Grid.ofRows
theorem box27686_22_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1544_run0 0 0 1 10 (139070787616032) true = box27686_22_gram1544_right := by decide +kernel

theorem box27686_22_gram1579_run : box27686_22_gram1495_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1495_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1495_right

def box27686_22_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1495_right 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1579_left : Option (Grid 12) := box27686_22_gram1579_leftRows.map Grid.ofRows
theorem box27686_22_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1495_right 0 0 1 7 (-48313523612991) false = box27686_22_gram1579_left := by decide +kernel

def box27686_22_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1495_right 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1579_right : Option (Grid 12) := box27686_22_gram1579_rightRows.map Grid.ofRows
theorem box27686_22_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1495_right 0 0 1 7 (-48313523612991) true = box27686_22_gram1579_right := by decide +kernel

def box27686_22_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1579_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
def box27686_22_gram1580_run0 : Option (Grid 12) := box27686_22_gram1580_run0Rows.map Grid.ofRows
theorem box27686_22_gram1580_run0_eq : (box27686_22_gram1579_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_22_gram1580_run0 := by decide +kernel

theorem box27686_22_gram1580_run : box27686_22_gram1579_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_22_gram1580_run0 :=
  box27686_22_gram1580_run0_eq

def box27686_22_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1580_run0 0 0 1 10 (139070787616032) false).map Grid.toRows)
def box27686_22_gram1580_left : Option (Grid 12) := box27686_22_gram1580_leftRows.map Grid.ofRows
theorem box27686_22_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1580_run0 0 0 1 10 (139070787616032) false = box27686_22_gram1580_left := by decide +kernel

def box27686_22_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1580_run0 0 0 1 10 (139070787616032) true).map Grid.toRows)
def box27686_22_gram1580_right : Option (Grid 12) := box27686_22_gram1580_rightRows.map Grid.ofRows
theorem box27686_22_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1580_run0 0 0 1 10 (139070787616032) true = box27686_22_gram1580_right := by decide +kernel

def box27686_22_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1580_left.bind (run row27686Orientation.signs 3 0x43a787a1a471))).map Grid.toRows)
def box27686_22_gram1581_run0 : Option (Grid 12) := box27686_22_gram1581_run0Rows.map Grid.ofRows
theorem box27686_22_gram1581_run0_eq : (box27686_22_gram1580_left.bind (run row27686Orientation.signs 3 0x43a787a1a471)) = box27686_22_gram1581_run0 := by decide +kernel

theorem box27686_22_gram1581_run : box27686_22_gram1580_left.bind (run row27686Orientation.signs 3 0x43a787a1a471) = box27686_22_gram1581_run0 :=
  box27686_22_gram1581_run0_eq

def box27686_22_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1581_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
def box27686_22_gram1581_left : Option (Grid 12) := box27686_22_gram1581_leftRows.map Grid.ofRows
theorem box27686_22_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1581_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1581_left := by decide +kernel

def box27686_22_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1581_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
def box27686_22_gram1581_right : Option (Grid 12) := box27686_22_gram1581_rightRows.map Grid.ofRows
theorem box27686_22_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1581_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1581_right := by decide +kernel

def box27686_22_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1580_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_22_gram1610_run0 : Option (Grid 12) := box27686_22_gram1610_run0Rows.map Grid.ofRows
theorem box27686_22_gram1610_run0_eq : (box27686_22_gram1580_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram1610_run0 := by decide +kernel

theorem box27686_22_gram1610_run : box27686_22_gram1580_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram1610_run0 :=
  box27686_22_gram1610_run0_eq

def box27686_22_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1610_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
def box27686_22_gram1610_left : Option (Grid 12) := box27686_22_gram1610_leftRows.map Grid.ofRows
theorem box27686_22_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1610_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1610_left := by decide +kernel

def box27686_22_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1610_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
def box27686_22_gram1610_right : Option (Grid 12) := box27686_22_gram1610_rightRows.map Grid.ofRows
theorem box27686_22_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1610_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1610_right := by decide +kernel

def box27686_22_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1579_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_22_gram1639_run0 : Option (Grid 12) := box27686_22_gram1639_run0Rows.map Grid.ofRows
theorem box27686_22_gram1639_run0_eq : (box27686_22_gram1579_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_22_gram1639_run0 := by decide +kernel

theorem box27686_22_gram1639_run : box27686_22_gram1579_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_22_gram1639_run0 :=
  box27686_22_gram1639_run0_eq

def box27686_22_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1639_run0 0 0 1 10 (139070787616032) false).map Grid.toRows)
def box27686_22_gram1639_left : Option (Grid 12) := box27686_22_gram1639_leftRows.map Grid.ofRows
theorem box27686_22_gram1639_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1639_run0 0 0 1 10 (139070787616032) false = box27686_22_gram1639_left := by decide +kernel

def box27686_22_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1639_run0 0 0 1 10 (139070787616032) true).map Grid.toRows)
def box27686_22_gram1639_right : Option (Grid 12) := box27686_22_gram1639_rightRows.map Grid.ofRows
theorem box27686_22_gram1639_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1639_run0 0 0 1 10 (139070787616032) true = box27686_22_gram1639_right := by decide +kernel

def box27686_22_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1639_left.bind (run row27686Orientation.signs 3 0x75a1a4712130))).map Grid.toRows)
def box27686_22_gram1640_run0 : Option (Grid 12) := box27686_22_gram1640_run0Rows.map Grid.ofRows
theorem box27686_22_gram1640_run0_eq : (box27686_22_gram1639_left.bind (run row27686Orientation.signs 3 0x75a1a4712130)) = box27686_22_gram1640_run0 := by decide +kernel

theorem box27686_22_gram1640_run : box27686_22_gram1639_left.bind (run row27686Orientation.signs 3 0x75a1a4712130) = box27686_22_gram1640_run0 :=
  box27686_22_gram1640_run0_eq

def box27686_22_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1640_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
def box27686_22_gram1640_left : Option (Grid 12) := box27686_22_gram1640_leftRows.map Grid.ofRows
theorem box27686_22_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1640_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1640_left := by decide +kernel

def box27686_22_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1640_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
def box27686_22_gram1640_right : Option (Grid 12) := box27686_22_gram1640_rightRows.map Grid.ofRows
theorem box27686_22_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1640_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1640_right := by decide +kernel

theorem box27686_22_gram1711_run : box27686_22_gram1301_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1301_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1301_right

def box27686_22_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1301_right 0 0 1 7 (-71131076820884) false).map Grid.toRows)
def box27686_22_gram1711_left : Option (Grid 12) := box27686_22_gram1711_leftRows.map Grid.ofRows
theorem box27686_22_gram1711_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1301_right 0 0 1 7 (-71131076820884) false = box27686_22_gram1711_left := by decide +kernel

def box27686_22_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1301_right 0 0 1 7 (-71131076820884) true).map Grid.toRows)
def box27686_22_gram1711_right : Option (Grid 12) := box27686_22_gram1711_rightRows.map Grid.ofRows
theorem box27686_22_gram1711_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1301_right 0 0 1 7 (-71131076820884) true = box27686_22_gram1711_right := by decide +kernel

theorem box27686_22_gram1712_run : box27686_22_gram1711_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1711_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1711_left

def box27686_22_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1711_left 0 0 1 10 (162401289652454) false).map Grid.toRows)
def box27686_22_gram1712_left : Option (Grid 12) := box27686_22_gram1712_leftRows.map Grid.ofRows
theorem box27686_22_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1711_left 0 0 1 10 (162401289652454) false = box27686_22_gram1712_left := by decide +kernel

def box27686_22_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1711_left 0 0 1 10 (162401289652454) true).map Grid.toRows)
def box27686_22_gram1712_right : Option (Grid 12) := box27686_22_gram1712_rightRows.map Grid.ofRows
theorem box27686_22_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1711_left 0 0 1 10 (162401289652454) true = box27686_22_gram1712_right := by decide +kernel

def box27686_22_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1712_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_22_gram1713_run0 : Option (Grid 12) := box27686_22_gram1713_run0Rows.map Grid.ofRows
theorem box27686_22_gram1713_run0_eq : (box27686_22_gram1712_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1713_run0 := by decide +kernel

theorem box27686_22_gram1713_run : box27686_22_gram1712_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1713_run0 :=
  box27686_22_gram1713_run0_eq

def box27686_22_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1713_run0 0 0 3 7 (89527927366841) false).map Grid.toRows)
def box27686_22_gram1713_left : Option (Grid 12) := box27686_22_gram1713_leftRows.map Grid.ofRows
theorem box27686_22_gram1713_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1713_run0 0 0 3 7 (89527927366841) false = box27686_22_gram1713_left := by decide +kernel

def box27686_22_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1713_run0 0 0 3 7 (89527927366841) true).map Grid.toRows)
def box27686_22_gram1713_right : Option (Grid 12) := box27686_22_gram1713_rightRows.map Grid.ofRows
theorem box27686_22_gram1713_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1713_run0 0 0 3 7 (89527927366841) true = box27686_22_gram1713_right := by decide +kernel

theorem box27686_22_gram1714_run : box27686_22_gram1713_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1713_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1713_left

def box27686_22_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1713_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
def box27686_22_gram1714_left : Option (Grid 12) := box27686_22_gram1714_leftRows.map Grid.ofRows
theorem box27686_22_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1713_left 0 0 1 7 (-93948630028777) false = box27686_22_gram1714_left := by decide +kernel

def box27686_22_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1713_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
def box27686_22_gram1714_right : Option (Grid 12) := box27686_22_gram1714_rightRows.map Grid.ofRows
theorem box27686_22_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1713_left 0 0 1 7 (-93948630028777) true = box27686_22_gram1714_right := by decide +kernel

def box27686_22_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1714_right.bind (run row27686Orientation.signs 2 0x97317031))).map Grid.toRows)
def box27686_22_gram1718_run0 : Option (Grid 12) := box27686_22_gram1718_run0Rows.map Grid.ofRows
theorem box27686_22_gram1718_run0_eq : (box27686_22_gram1714_right.bind (run row27686Orientation.signs 2 0x97317031)) = box27686_22_gram1718_run0 := by decide +kernel

theorem box27686_22_gram1718_run : box27686_22_gram1714_right.bind (run row27686Orientation.signs 2 0x97317031) = box27686_22_gram1718_run0 :=
  box27686_22_gram1718_run0_eq

def box27686_22_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1718_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1718_left : Option (Grid 12) := box27686_22_gram1718_leftRows.map Grid.ofRows
theorem box27686_22_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1718_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1718_left := by decide +kernel

def box27686_22_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1718_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1718_right : Option (Grid 12) := box27686_22_gram1718_rightRows.map Grid.ofRows
theorem box27686_22_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1718_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1718_right := by decide +kernel

theorem box27686_22_gram1773_run : box27686_22_gram1711_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1711_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1711_right

def box27686_22_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1711_right 0 0 1 10 (162401289652454) false).map Grid.toRows)
def box27686_22_gram1773_left : Option (Grid 12) := box27686_22_gram1773_leftRows.map Grid.ofRows
theorem box27686_22_gram1773_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1711_right 0 0 1 10 (162401289652454) false = box27686_22_gram1773_left := by decide +kernel

def box27686_22_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1711_right 0 0 1 10 (162401289652454) true).map Grid.toRows)
def box27686_22_gram1773_right : Option (Grid 12) := box27686_22_gram1773_rightRows.map Grid.ofRows
theorem box27686_22_gram1773_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1711_right 0 0 1 10 (162401289652454) true = box27686_22_gram1773_right := by decide +kernel

theorem box27686_22_gram1774_run : box27686_22_gram1773_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1773_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1773_left

def box27686_22_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1773_left 0 0 3 7 (89527927366841) false).map Grid.toRows)
def box27686_22_gram1774_left : Option (Grid 12) := box27686_22_gram1774_leftRows.map Grid.ofRows
theorem box27686_22_gram1774_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1773_left 0 0 3 7 (89527927366841) false = box27686_22_gram1774_left := by decide +kernel

def box27686_22_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1773_left 0 0 3 7 (89527927366841) true).map Grid.toRows)
def box27686_22_gram1774_right : Option (Grid 12) := box27686_22_gram1774_rightRows.map Grid.ofRows
theorem box27686_22_gram1774_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1773_left 0 0 3 7 (89527927366841) true = box27686_22_gram1774_right := by decide +kernel

theorem box27686_22_gram1775_run : box27686_22_gram1774_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1774_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1774_left

def box27686_22_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1774_left 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1775_left : Option (Grid 12) := box27686_22_gram1775_leftRows.map Grid.ofRows
theorem box27686_22_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1774_left 0 0 1 7 (-48313523612991) false = box27686_22_gram1775_left := by decide +kernel

def box27686_22_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1774_left 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1775_right : Option (Grid 12) := box27686_22_gram1775_rightRows.map Grid.ofRows
theorem box27686_22_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1774_left 0 0 1 7 (-48313523612991) true = box27686_22_gram1775_right := by decide +kernel

theorem box27686_22_gram1776_run : box27686_22_gram1775_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1775_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1775_left

def box27686_22_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1775_left 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1776_left : Option (Grid 12) := box27686_22_gram1776_leftRows.map Grid.ofRows
theorem box27686_22_gram1776_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1775_left 0 0 1 10 (139583736444561) false = box27686_22_gram1776_left := by decide +kernel

def box27686_22_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1775_left 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1776_right : Option (Grid 12) := box27686_22_gram1776_rightRows.map Grid.ofRows
theorem box27686_22_gram1776_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1775_left 0 0 1 10 (139583736444561) true = box27686_22_gram1776_right := by decide +kernel

def box27686_22_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1776_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_22_gram1777_run0 : Option (Grid 12) := box27686_22_gram1777_run0Rows.map Grid.ofRows
theorem box27686_22_gram1777_run0_eq : (box27686_22_gram1776_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram1777_run0 := by decide +kernel

theorem box27686_22_gram1777_run : box27686_22_gram1776_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram1777_run0 :=
  box27686_22_gram1777_run0_eq

def box27686_22_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1777_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
def box27686_22_gram1777_left : Option (Grid 12) := box27686_22_gram1777_leftRows.map Grid.ofRows
theorem box27686_22_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1777_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1777_left := by decide +kernel

def box27686_22_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1777_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
def box27686_22_gram1777_right : Option (Grid 12) := box27686_22_gram1777_rightRows.map Grid.ofRows
theorem box27686_22_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1777_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1777_right := by decide +kernel

def box27686_22_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1776_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_22_gram1812_run0 : Option (Grid 12) := box27686_22_gram1812_run0Rows.map Grid.ofRows
theorem box27686_22_gram1812_run0_eq : (box27686_22_gram1776_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram1812_run0 := by decide +kernel

theorem box27686_22_gram1812_run : box27686_22_gram1776_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram1812_run0 :=
  box27686_22_gram1812_run0_eq

def box27686_22_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1812_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
def box27686_22_gram1812_left : Option (Grid 12) := box27686_22_gram1812_leftRows.map Grid.ofRows
theorem box27686_22_gram1812_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1812_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1812_left := by decide +kernel

def box27686_22_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1812_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
def box27686_22_gram1812_right : Option (Grid 12) := box27686_22_gram1812_rightRows.map Grid.ofRows
theorem box27686_22_gram1812_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1812_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1812_right := by decide +kernel

def box27686_22_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1775_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_22_gram1837_run0 : Option (Grid 12) := box27686_22_gram1837_run0Rows.map Grid.ofRows
theorem box27686_22_gram1837_run0_eq : (box27686_22_gram1775_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_22_gram1837_run0 := by decide +kernel

theorem box27686_22_gram1837_run : box27686_22_gram1775_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_22_gram1837_run0 :=
  box27686_22_gram1837_run0_eq

def box27686_22_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1837_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1837_left : Option (Grid 12) := box27686_22_gram1837_leftRows.map Grid.ofRows
theorem box27686_22_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1837_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1837_left := by decide +kernel

def box27686_22_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1837_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1837_right : Option (Grid 12) := box27686_22_gram1837_rightRows.map Grid.ofRows
theorem box27686_22_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1837_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1837_right := by decide +kernel

def box27686_22_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1837_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_22_gram1838_run0 : Option (Grid 12) := box27686_22_gram1838_run0Rows.map Grid.ofRows
theorem box27686_22_gram1838_run0_eq : (box27686_22_gram1837_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram1838_run0 := by decide +kernel

theorem box27686_22_gram1838_run : box27686_22_gram1837_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram1838_run0 :=
  box27686_22_gram1838_run0_eq

def box27686_22_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1838_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
def box27686_22_gram1838_left : Option (Grid 12) := box27686_22_gram1838_leftRows.map Grid.ofRows
theorem box27686_22_gram1838_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1838_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1838_left := by decide +kernel

def box27686_22_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1838_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
def box27686_22_gram1838_right : Option (Grid 12) := box27686_22_gram1838_rightRows.map Grid.ofRows
theorem box27686_22_gram1838_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1838_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1838_right := by decide +kernel

theorem box27686_22_gram1874_run : box27686_22_gram1774_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1774_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1774_right

def box27686_22_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1774_right 0 0 1 7 (-48313523612991) false).map Grid.toRows)
def box27686_22_gram1874_left : Option (Grid 12) := box27686_22_gram1874_leftRows.map Grid.ofRows
theorem box27686_22_gram1874_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1774_right 0 0 1 7 (-48313523612991) false = box27686_22_gram1874_left := by decide +kernel

def box27686_22_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1774_right 0 0 1 7 (-48313523612991) true).map Grid.toRows)
def box27686_22_gram1874_right : Option (Grid 12) := box27686_22_gram1874_rightRows.map Grid.ofRows
theorem box27686_22_gram1874_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1774_right 0 0 1 7 (-48313523612991) true = box27686_22_gram1874_right := by decide +kernel

theorem box27686_22_gram1875_run : box27686_22_gram1874_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1874_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1874_left

def box27686_22_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1874_left 0 0 1 10 (139583736444561) false).map Grid.toRows)
def box27686_22_gram1875_left : Option (Grid 12) := box27686_22_gram1875_leftRows.map Grid.ofRows
theorem box27686_22_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1874_left 0 0 1 10 (139583736444561) false = box27686_22_gram1875_left := by decide +kernel

def box27686_22_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1874_left 0 0 1 10 (139583736444561) true).map Grid.toRows)
def box27686_22_gram1875_right : Option (Grid 12) := box27686_22_gram1875_rightRows.map Grid.ofRows
theorem box27686_22_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1874_left 0 0 1 10 (139583736444561) true = box27686_22_gram1875_right := by decide +kernel

def box27686_22_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1875_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_22_gram1876_run0 : Option (Grid 12) := box27686_22_gram1876_run0Rows.map Grid.ofRows
theorem box27686_22_gram1876_run0_eq : (box27686_22_gram1875_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1876_run0 := by decide +kernel

theorem box27686_22_gram1876_run : box27686_22_gram1875_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1876_run0 :=
  box27686_22_gram1876_run0_eq

def box27686_22_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1876_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
def box27686_22_gram1876_left : Option (Grid 12) := box27686_22_gram1876_leftRows.map Grid.ofRows
theorem box27686_22_gram1876_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1876_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1876_left := by decide +kernel

def box27686_22_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1876_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
def box27686_22_gram1876_right : Option (Grid 12) := box27686_22_gram1876_rightRows.map Grid.ofRows
theorem box27686_22_gram1876_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1876_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1876_right := by decide +kernel

def box27686_22_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram734_right.bind (run row27686Orientation.signs 4 0x9230321021303271))).map Grid.toRows)
def box27686_22_gram1946_run0 : Option (Grid 12) := box27686_22_gram1946_run0Rows.map Grid.ofRows
theorem box27686_22_gram1946_run0_eq : (box27686_22_gram734_right.bind (run row27686Orientation.signs 4 0x9230321021303271)) = box27686_22_gram1946_run0 := by decide +kernel

theorem box27686_22_gram1946_run : box27686_22_gram734_right.bind (run row27686Orientation.signs 4 0x9230321021303271) = box27686_22_gram1946_run0 :=
  box27686_22_gram1946_run0_eq

def box27686_22_gram1946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_run0 0 0 1 10 (116766183236669) false).map Grid.toRows)
def box27686_22_gram1946_left : Option (Grid 12) := box27686_22_gram1946_leftRows.map Grid.ofRows
theorem box27686_22_gram1946_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_run0 0 0 1 10 (116766183236669) false = box27686_22_gram1946_left := by decide +kernel

def box27686_22_gram1946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_run0 0 0 1 10 (116766183236669) true).map Grid.toRows)
def box27686_22_gram1946_right : Option (Grid 12) := box27686_22_gram1946_rightRows.map Grid.ofRows
theorem box27686_22_gram1946_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_run0 0 0 1 10 (116766183236669) true = box27686_22_gram1946_right := by decide +kernel

theorem box27686_22_gram1947_run : box27686_22_gram1946_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1946_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1946_left

def box27686_22_gram1947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_left 0 0 1 7 (-82443631517906) false).map Grid.toRows)
def box27686_22_gram1947_left : Option (Grid 12) := box27686_22_gram1947_leftRows.map Grid.ofRows
theorem box27686_22_gram1947_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_left 0 0 1 7 (-82443631517906) false = box27686_22_gram1947_left := by decide +kernel

def box27686_22_gram1947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_left 0 0 1 7 (-82443631517906) true).map Grid.toRows)
def box27686_22_gram1947_right : Option (Grid 12) := box27686_22_gram1947_rightRows.map Grid.ofRows
theorem box27686_22_gram1947_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_left 0 0 1 7 (-82443631517906) true = box27686_22_gram1947_right := by decide +kernel

theorem box27686_22_gram1949_run : box27686_22_gram1947_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1947_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1947_right

def box27686_22_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1947_right 0 0 3 7 (160633008587680) false).map Grid.toRows)
def box27686_22_gram1949_left : Option (Grid 12) := box27686_22_gram1949_leftRows.map Grid.ofRows
theorem box27686_22_gram1949_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1947_right 0 0 3 7 (160633008587680) false = box27686_22_gram1949_left := by decide +kernel

def box27686_22_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1947_right 0 0 3 7 (160633008587680) true).map Grid.toRows)
def box27686_22_gram1949_right : Option (Grid 12) := box27686_22_gram1949_rightRows.map Grid.ofRows
theorem box27686_22_gram1949_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1947_right 0 0 3 7 (160633008587680) true = box27686_22_gram1949_right := by decide +kernel

theorem box27686_22_gram1950_run : box27686_22_gram1949_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1949_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1949_left

def box27686_22_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1949_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
def box27686_22_gram1950_left : Option (Grid 12) := box27686_22_gram1950_leftRows.map Grid.ofRows
theorem box27686_22_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1949_left 0 0 1 10 (71131076820883) false = box27686_22_gram1950_left := by decide +kernel

def box27686_22_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1949_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
def box27686_22_gram1950_right : Option (Grid 12) := box27686_22_gram1950_rightRows.map Grid.ofRows
theorem box27686_22_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1949_left 0 0 1 10 (71131076820883) true = box27686_22_gram1950_right := by decide +kernel

def box27686_22_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1950_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_22_gram1962_run0 : Option (Grid 12) := box27686_22_gram1962_run0Rows.map Grid.ofRows
theorem box27686_22_gram1962_run0_eq : (box27686_22_gram1950_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_22_gram1962_run0 := by decide +kernel

theorem box27686_22_gram1962_run : box27686_22_gram1950_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_22_gram1962_run0 :=
  box27686_22_gram1962_run0_eq

def box27686_22_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1962_run0 0 0 1 7 (-53969800961502) false).map Grid.toRows)
def box27686_22_gram1962_left : Option (Grid 12) := box27686_22_gram1962_leftRows.map Grid.ofRows
theorem box27686_22_gram1962_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1962_run0 0 0 1 7 (-53969800961502) false = box27686_22_gram1962_left := by decide +kernel

def box27686_22_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1962_run0 0 0 1 7 (-53969800961502) true).map Grid.toRows)
def box27686_22_gram1962_right : Option (Grid 12) := box27686_22_gram1962_rightRows.map Grid.ofRows
theorem box27686_22_gram1962_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1962_run0 0 0 1 7 (-53969800961502) true = box27686_22_gram1962_right := by decide +kernel

theorem box27686_22_gram1968_run : box27686_22_gram1962_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1962_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1962_right

def box27686_22_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1962_right 0 0 3 7 (136931314847400) false).map Grid.toRows)
def box27686_22_gram1968_left : Option (Grid 12) := box27686_22_gram1968_leftRows.map Grid.ofRows
theorem box27686_22_gram1968_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1962_right 0 0 3 7 (136931314847400) false = box27686_22_gram1968_left := by decide +kernel

def box27686_22_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1962_right 0 0 3 7 (136931314847400) true).map Grid.toRows)
def box27686_22_gram1968_right : Option (Grid 12) := box27686_22_gram1968_rightRows.map Grid.ofRows
theorem box27686_22_gram1968_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1962_right 0 0 3 7 (136931314847400) true = box27686_22_gram1968_right := by decide +kernel

def box27686_22_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1968_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_22_gram1969_run0 : Option (Grid 12) := box27686_22_gram1969_run0Rows.map Grid.ofRows
theorem box27686_22_gram1969_run0_eq : (box27686_22_gram1968_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram1969_run0 := by decide +kernel

theorem box27686_22_gram1969_run : box27686_22_gram1968_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram1969_run0 :=
  box27686_22_gram1969_run0_eq

def box27686_22_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1969_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
def box27686_22_gram1969_left : Option (Grid 12) := box27686_22_gram1969_leftRows.map Grid.ofRows
theorem box27686_22_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1969_run0 0 0 1 10 (93948630028776) false = box27686_22_gram1969_left := by decide +kernel

def box27686_22_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1969_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
def box27686_22_gram1969_right : Option (Grid 12) := box27686_22_gram1969_rightRows.map Grid.ofRows
theorem box27686_22_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1969_run0 0 0 1 10 (93948630028776) true = box27686_22_gram1969_right := by decide +kernel

def box27686_22_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1969_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1))).map Grid.toRows)
def box27686_22_gram1970_run0 : Option (Grid 12) := box27686_22_gram1970_run0Rows.map Grid.ofRows
theorem box27686_22_gram1970_run0_eq : (box27686_22_gram1969_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1)) = box27686_22_gram1970_run0 := by decide +kernel

theorem box27686_22_gram1970_run : box27686_22_gram1969_left.bind (run row27686Orientation.signs 6 0xa051a2878273507387a175a1) = box27686_22_gram1970_run0 :=
  box27686_22_gram1970_run0_eq

def box27686_22_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1970_run0 0 0 1 7 (-39732885683300) false).map Grid.toRows)
def box27686_22_gram1970_left : Option (Grid 12) := box27686_22_gram1970_leftRows.map Grid.ofRows
theorem box27686_22_gram1970_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1970_run0 0 0 1 7 (-39732885683300) false = box27686_22_gram1970_left := by decide +kernel

def box27686_22_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1970_run0 0 0 1 7 (-39732885683300) true).map Grid.toRows)
def box27686_22_gram1970_right : Option (Grid 12) := box27686_22_gram1970_rightRows.map Grid.ofRows
theorem box27686_22_gram1970_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1970_run0 0 0 1 7 (-39732885683300) true = box27686_22_gram1970_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
