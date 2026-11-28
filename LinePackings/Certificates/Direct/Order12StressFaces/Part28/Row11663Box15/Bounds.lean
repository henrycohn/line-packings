module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11663_15_start : Option (Grid 12) := box11663_15_startRows.map Grid.ofRows
theorem box11663_15_start_eq : (some (angleStart row11663Pattern row11663Cuts (209329421742506, 209698857649439))) = box11663_15_start := by decide +kernel

def box11663_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_start.bind (run row11663Orientation.signs 11 0xa49595a43260b5a9b4a984a9a495b063603240313260))).map Grid.toRows)
def box11663_15_gram0_run0 : Option (Grid 12) := box11663_15_gram0_run0Rows.map Grid.ofRows
theorem box11663_15_gram0_run0_eq : (box11663_15_start.bind (run row11663Orientation.signs 11 0xa49595a43260b5a9b4a984a9a495b063603240313260)) = box11663_15_gram0_run0 := by decide +kernel

theorem box11663_15_gram0_run : box11663_15_start.bind (run row11663Orientation.signs 11 0xa49595a43260b5a9b4a984a9a495b063603240313260) = box11663_15_gram0_run0 :=
  box11663_15_gram0_run0_eq

def box11663_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_run0 0 0 0 11 (75234492447175) false).map Grid.toRows)
def box11663_15_gram0_left : Option (Grid 12) := box11663_15_gram0_leftRows.map Grid.ofRows
theorem box11663_15_gram0_left_eq : splitChild? row11663Orientation.signs box11663_15_gram0_run0 0 0 0 11 (75234492447175) false = box11663_15_gram0_left := by decide +kernel

def box11663_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_run0 0 0 0 11 (75234492447175) true).map Grid.toRows)
def box11663_15_gram0_right : Option (Grid 12) := box11663_15_gram0_rightRows.map Grid.ofRows
theorem box11663_15_gram0_right_eq : splitChild? row11663Orientation.signs box11663_15_gram0_run0 0 0 0 11 (75234492447175) true = box11663_15_gram0_right := by decide +kernel

theorem box11663_15_gram36_run : box11663_15_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram0_right

def box11663_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_right 0 0 3 11 (119787614801520) false).map Grid.toRows)
def box11663_15_gram36_left : Option (Grid 12) := box11663_15_gram36_leftRows.map Grid.ofRows
theorem box11663_15_gram36_left_eq : splitChild? row11663Orientation.signs box11663_15_gram0_right 0 0 3 11 (119787614801520) false = box11663_15_gram36_left := by decide +kernel

def box11663_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_right 0 0 3 11 (119787614801520) true).map Grid.toRows)
def box11663_15_gram36_right : Option (Grid 12) := box11663_15_gram36_rightRows.map Grid.ofRows
theorem box11663_15_gram36_right_eq : splitChild? row11663Orientation.signs box11663_15_gram0_right 0 0 3 11 (119787614801520) true = box11663_15_gram36_right := by decide +kernel

theorem box11663_15_gram37_run : box11663_15_gram36_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram36_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram36_left

def box11663_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram36_left 0 0 8 11 (-115344141586572) false).map Grid.toRows)
def box11663_15_gram37_left : Option (Grid 12) := box11663_15_gram37_leftRows.map Grid.ofRows
theorem box11663_15_gram37_left_eq : splitChild? row11663Orientation.signs box11663_15_gram36_left 0 0 8 11 (-115344141586572) false = box11663_15_gram37_left := by decide +kernel

def box11663_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram36_left 0 0 8 11 (-115344141586572) true).map Grid.toRows)
def box11663_15_gram37_right : Option (Grid 12) := box11663_15_gram37_rightRows.map Grid.ofRows
theorem box11663_15_gram37_right_eq : splitChild? row11663Orientation.signs box11663_15_gram36_left 0 0 8 11 (-115344141586572) true = box11663_15_gram37_right := by decide +kernel

theorem box11663_15_gram61_run : box11663_15_gram37_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram37_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram37_right

def box11663_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram37_right 0 0 0 11 (142466675048307) false).map Grid.toRows)
def box11663_15_gram61_left : Option (Grid 12) := box11663_15_gram61_leftRows.map Grid.ofRows
theorem box11663_15_gram61_left_eq : splitChild? row11663Orientation.signs box11663_15_gram37_right 0 0 0 11 (142466675048307) false = box11663_15_gram61_left := by decide +kernel

def box11663_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram37_right 0 0 0 11 (142466675048307) true).map Grid.toRows)
def box11663_15_gram61_right : Option (Grid 12) := box11663_15_gram61_rightRows.map Grid.ofRows
theorem box11663_15_gram61_right_eq : splitChild? row11663Orientation.signs box11663_15_gram37_right 0 0 0 11 (142466675048307) true = box11663_15_gram61_right := by decide +kernel

theorem box11663_15_gram62_run : box11663_15_gram61_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram61_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram61_left

def box11663_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram61_left 0 0 3 11 (74831993377561) false).map Grid.toRows)
def box11663_15_gram62_left : Option (Grid 12) := box11663_15_gram62_leftRows.map Grid.ofRows
theorem box11663_15_gram62_left_eq : splitChild? row11663Orientation.signs box11663_15_gram61_left 0 0 3 11 (74831993377561) false = box11663_15_gram62_left := by decide +kernel

def box11663_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram61_left 0 0 3 11 (74831993377561) true).map Grid.toRows)
def box11663_15_gram62_right : Option (Grid 12) := box11663_15_gram62_rightRows.map Grid.ofRows
theorem box11663_15_gram62_right_eq : splitChild? row11663Orientation.signs box11663_15_gram61_left 0 0 3 11 (74831993377561) true = box11663_15_gram62_right := by decide +kernel

theorem box11663_15_gram92_run : box11663_15_gram62_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram62_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram62_right

def box11663_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram62_right 0 0 8 11 (-72610256770087) false).map Grid.toRows)
def box11663_15_gram92_left : Option (Grid 12) := box11663_15_gram92_leftRows.map Grid.ofRows
theorem box11663_15_gram92_left_eq : splitChild? row11663Orientation.signs box11663_15_gram62_right 0 0 8 11 (-72610256770087) false = box11663_15_gram92_left := by decide +kernel

def box11663_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram62_right 0 0 8 11 (-72610256770087) true).map Grid.toRows)
def box11663_15_gram92_right : Option (Grid 12) := box11663_15_gram92_rightRows.map Grid.ofRows
theorem box11663_15_gram92_right_eq : splitChild? row11663Orientation.signs box11663_15_gram62_right 0 0 8 11 (-72610256770087) true = box11663_15_gram92_right := by decide +kernel

def box11663_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram92_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_15_gram93_run0 : Option (Grid 12) := box11663_15_gram93_run0Rows.map Grid.ofRows
theorem box11663_15_gram93_run0_eq : (box11663_15_gram92_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_15_gram93_run0 := by decide +kernel

theorem box11663_15_gram93_run : box11663_15_gram92_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_15_gram93_run0 :=
  box11663_15_gram93_run0_eq

def box11663_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram93_run0 0 0 0 11 (108850583747741) false).map Grid.toRows)
def box11663_15_gram93_left : Option (Grid 12) := box11663_15_gram93_leftRows.map Grid.ofRows
theorem box11663_15_gram93_left_eq : splitChild? row11663Orientation.signs box11663_15_gram93_run0 0 0 0 11 (108850583747741) false = box11663_15_gram93_left := by decide +kernel

def box11663_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram93_run0 0 0 0 11 (108850583747741) true).map Grid.toRows)
def box11663_15_gram93_right : Option (Grid 12) := box11663_15_gram93_rightRows.map Grid.ofRows
theorem box11663_15_gram93_right_eq : splitChild? row11663Orientation.signs box11663_15_gram93_run0 0 0 0 11 (108850583747741) true = box11663_15_gram93_right := by decide +kernel

theorem box11663_15_gram105_run : box11663_15_gram93_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram93_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram93_right

def box11663_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram93_right 0 0 3 11 (97309804089540) false).map Grid.toRows)
def box11663_15_gram105_left : Option (Grid 12) := box11663_15_gram105_leftRows.map Grid.ofRows
theorem box11663_15_gram105_left_eq : splitChild? row11663Orientation.signs box11663_15_gram93_right 0 0 3 11 (97309804089540) false = box11663_15_gram105_left := by decide +kernel

def box11663_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram93_right 0 0 3 11 (97309804089540) true).map Grid.toRows)
def box11663_15_gram105_right : Option (Grid 12) := box11663_15_gram105_rightRows.map Grid.ofRows
theorem box11663_15_gram105_right_eq : splitChild? row11663Orientation.signs box11663_15_gram93_right 0 0 3 11 (97309804089540) true = box11663_15_gram105_right := by decide +kernel

def box11663_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram61_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
def box11663_15_gram135_run0 : Option (Grid 12) := box11663_15_gram135_run0Rows.map Grid.ofRows
theorem box11663_15_gram135_run0_eq : (box11663_15_gram61_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_15_gram135_run0 := by decide +kernel

theorem box11663_15_gram135_run : box11663_15_gram61_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_15_gram135_run0 :=
  box11663_15_gram135_run0_eq

def box11663_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_run0 0 0 3 11 (74831993377561) false).map Grid.toRows)
def box11663_15_gram135_left : Option (Grid 12) := box11663_15_gram135_leftRows.map Grid.ofRows
theorem box11663_15_gram135_left_eq : splitChild? row11663Orientation.signs box11663_15_gram135_run0 0 0 3 11 (74831993377561) false = box11663_15_gram135_left := by decide +kernel

def box11663_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_run0 0 0 3 11 (74831993377561) true).map Grid.toRows)
def box11663_15_gram135_right : Option (Grid 12) := box11663_15_gram135_rightRows.map Grid.ofRows
theorem box11663_15_gram135_right_eq : splitChild? row11663Orientation.signs box11663_15_gram135_run0 0 0 3 11 (74831993377561) true = box11663_15_gram135_right := by decide +kernel

theorem box11663_15_gram145_run : box11663_15_gram135_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram135_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram135_right

def box11663_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_right 0 0 8 11 (-72610256770087) false).map Grid.toRows)
def box11663_15_gram145_left : Option (Grid 12) := box11663_15_gram145_leftRows.map Grid.ofRows
theorem box11663_15_gram145_left_eq : splitChild? row11663Orientation.signs box11663_15_gram135_right 0 0 8 11 (-72610256770087) false = box11663_15_gram145_left := by decide +kernel

def box11663_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_right 0 0 8 11 (-72610256770087) true).map Grid.toRows)
def box11663_15_gram145_right : Option (Grid 12) := box11663_15_gram145_rightRows.map Grid.ofRows
theorem box11663_15_gram145_right_eq : splitChild? row11663Orientation.signs box11663_15_gram135_right 0 0 8 11 (-72610256770087) true = box11663_15_gram145_right := by decide +kernel

theorem box11663_15_gram146_run : box11663_15_gram145_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram145_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram145_left

def box11663_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram145_left 0 0 0 11 (176082766348873) false).map Grid.toRows)
def box11663_15_gram146_left : Option (Grid 12) := box11663_15_gram146_leftRows.map Grid.ofRows
theorem box11663_15_gram146_left_eq : splitChild? row11663Orientation.signs box11663_15_gram145_left 0 0 0 11 (176082766348873) false = box11663_15_gram146_left := by decide +kernel

def box11663_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram145_left 0 0 0 11 (176082766348873) true).map Grid.toRows)
def box11663_15_gram146_right : Option (Grid 12) := box11663_15_gram146_rightRows.map Grid.ofRows
theorem box11663_15_gram146_right_eq : splitChild? row11663Orientation.signs box11663_15_gram145_left 0 0 0 11 (176082766348873) true = box11663_15_gram146_right := by decide +kernel

theorem box11663_15_gram147_run : box11663_15_gram146_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram146_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram146_left

def box11663_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram146_left 0 0 3 11 (97309804089540) false).map Grid.toRows)
def box11663_15_gram147_left : Option (Grid 12) := box11663_15_gram147_leftRows.map Grid.ofRows
theorem box11663_15_gram147_left_eq : splitChild? row11663Orientation.signs box11663_15_gram146_left 0 0 3 11 (97309804089540) false = box11663_15_gram147_left := by decide +kernel

def box11663_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram146_left 0 0 3 11 (97309804089540) true).map Grid.toRows)
def box11663_15_gram147_right : Option (Grid 12) := box11663_15_gram147_rightRows.map Grid.ofRows
theorem box11663_15_gram147_right_eq : splitChild? row11663Orientation.signs box11663_15_gram146_left 0 0 3 11 (97309804089540) true = box11663_15_gram147_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
